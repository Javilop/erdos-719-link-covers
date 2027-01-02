#!/usr/bin/env python3
"""NC01 own exclusion for the NineCheck premises (BaseCases, RemainingEight, LowNine, HighNine) of
erdos-719-link-covers short/ShortChain.lean. Written from the Lean definitions only.

Per class J (a connected linear p-row packing on points 0..n-1) decide whether there is a family B of triples on
those points with J <= B, nu(B) <= p and tau_2(B) >= c+1 (default c = 2p).  EXCL = no such B (UNSAT), SURV = found.
Domain: triples meeting some row of J in >= 2 points (any other triple would extend J to a (p+1)-packing).
Lazy loop with three incremental Minicard solvers:
  main  : x_T for candidates; lazily receives packing clauses and cover clauses.
  pack  : finds a (p+1)-packing inside the current B (z_T -> selector; pairwise conflicts; atleast p+1).
  cover : finds <= c pairs hitting every triple of B.
"""
import sys, itertools, time
from pysat.solvers import Minicard

def g6_decode(line):
    s = line.strip()
    if s.startswith('>>graph6<<'): s = s[10:]
    data = [ord(ch) - 63 for ch in s]
    if data[0] == 63:
        raise ValueError('big graph')
    N = data[0]; bits = []
    for d in data[1:]:
        for k in range(5, -1, -1): bits.append((d >> k) & 1)
    adj = [set() for _ in range(N)]; idx = 0
    for j in range(1, N):
        for i in range(j):
            if bits[idx]: adj[i].add(j); adj[j].add(i)
            idx += 1
    return N, adj

def rows_from_bipartite(line, n):
    N, adj = g6_decode(line)
    rows = []
    for r in range(n, N):
        nb = sorted(adj[r]); assert len(nb) == 3 and all(v < n for v in nb)
        rows.append(tuple(nb))
    return rows

def check_packing_input(rows, n):
    # linear, spanning, connected
    for a, b in itertools.combinations(rows, 2):
        assert len(set(a) & set(b)) <= 1
    assert set().union(*map(set, rows)) == set(range(n))
    comp = {rows[0]}; changed = True
    while changed:
        changed = False
        for r in rows:
            if r not in comp and any(set(r) & set(s) for s in comp): comp.add(r); changed = True
    assert len(comp) == len(rows)

def solve(rows, n, c=None, maxit=10**7):
    p = len(rows); c = 2 * p if c is None else c
    rowset = set(rows)
    allT = list(itertools.combinations(range(n), 3))
    cand = [T for T in allT if T not in rowset and any(len(set(T) & set(R)) >= 2 for R in rows)]
    tri = list(rows) + cand          # indices 0..p-1 are rows
    m = len(tri); xv = {i: i - p + 1 for i in range(p, m)}   # main vars for candidates only
    pairs = list(itertools.combinations(range(n), 2)); pid = {q: k + 1 for k, q in enumerate(pairs)}
    tpairs = [[pid[(T[0], T[1])], pid[(T[0], T[2])], pid[(T[1], T[2])]] for T in tri]
    # cover solver: y_pair vars 1..P, selector s_i = P+1+i
    P = len(pairs)
    cov = Minicard()
    for i in range(m): cov.add_clause([-(P + 1 + i)] + tpairs[i])
    cov.add_atmost(list(range(1, P + 1)), c)
    # pack solver: z_i = i+1, selector u_i = m+1+i
    pk = Minicard()
    tsets = [set(T) for T in tri]
    for i in range(m):
        pk.add_clause([-(i + 1), m + 1 + i])
        for j in range(i + 1, m):
            if len(tsets[i] & tsets[j]) >= 2: pk.add_clause([-(i + 1), -(j + 1)])
    pk.add_atmost([-(i + 1) for i in range(m)], m - (p + 1))
    main = Minicard()
    stats = {'it': 0, 'packcl': 0, 'covcl': 0}
    def find_pack(B):   # B: set of tri indices present
        ok = pk.solve(assumptions=[(m + 1 + i) if i in B else -(m + 1 + i) for i in range(m)])
        if not ok: return None
        mod = pk.get_model(); return [i for i in range(m) if mod[i] > 0]
    def find_cover(B):
        ok = cov.solve(assumptions=[(P + 1 + i) if i in B else -(P + 1 + i) for i in range(m)])
        if not ok: return None
        mod = cov.get_model(); return [pairs[k] for k in range(P) if mod[k] > 0]
    if m == p:   # no candidates at all
        B = set(range(p))
        C = find_cover(B)
        return ('EXCL' if C is not None else 'SURV'), stats, (None if C else B)
    while stats['it'] < maxit:
        stats['it'] += 1
        if not main.solve():
            return 'EXCL', stats, None
        pos = {l for l in main.get_model() if l > 0}
        B = set(range(p)) | {i for i in range(p, m) if xv[i] in pos}
        Q = find_pack(B)
        if Q is not None:
            assert all(i < p or i in B for i in Q) and len(Q) >= p + 1
            assert all(len(tsets[a] & tsets[b]) <= 1 for a, b in itertools.combinations(Q, 2))
            cl = [-xv[i] for i in Q if i >= p]
            assert cl, 'rows alone pack p+1?'
            main.add_clause(cl); stats['packcl'] += 1
            continue
        # greedily extend B to a maximal family with nu <= p
        for i in range(p, m):
            if i in B: continue
            B.add(i)
            if find_pack(B) is not None: B.discard(i)
        C = find_cover(B)
        if C is None:
            return 'SURV', stats, B
        Cs = [set(q) for q in C]
        assert len(C) <= c
        assert all(any(q <= tsets[i] for q in Cs) for i in B)
        cl = [xv[i] for i in range(p, m) if not any(q <= tsets[i] for q in Cs)]
        if not cl:
            return 'EXCL', stats, None   # a c-pair cover of the whole domain: no B can fail
        main.add_clause(cl); stats['covcl'] += 1
    return 'UNRES', stats, None

def verify_surv(rows, n, B_tri, c):
    """independent brute recheck of a witness: nu <= p and no c-pair cover (plain recursion)."""
    p = len(rows)
    B = [set(T) for T in B_tri]
    def pack(k, start, used):
        if k == 0: return True
        for i in range(start, len(B)):
            if all(len(B[i] & B[j]) <= 1 for j in used):
                if pack(k - 1, i + 1, used + [i]): return True
        return False
    def cover(k, rest):
        if not rest: return True
        if k == 0: return False
        T = sorted(rest[0])
        for q in ((T[0], T[1]), (T[0], T[2]), (T[1], T[2])):
            if cover(k - 1, [S for S in rest if not set(q) <= S]): return True
        return False
    return (not pack(p + 1, 0, [])) and (not cover(c, B))

if __name__ == '__main__':
    # usage: nc.py FILE.g6 n [R K] [cdelta]   processes lines i with i % K == R; prints one line per class
    f, n = sys.argv[1], int(sys.argv[2])
    R = int(sys.argv[3]) if len(sys.argv) > 3 else 0; K = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    cd = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    for li, line in enumerate(open(f)):
        if li % K != R: continue
        rows = rows_from_bipartite(line, n); check_packing_input(rows, n)
        t0 = time.time(); c = 2 * len(rows) + cd
        v, st, B = solve(rows, n, c)
        extra = ''
        if v == 'SURV':
            tri = [T for T in itertools.chain(rows, itertools.combinations(range(n), 3))]
            allT = list(rows) + [T for T in itertools.combinations(range(n), 3) if T not in set(rows) and any(len(set(T) & set(R_)) >= 2 for R_ in rows)]
            Bt = [allT[i] for i in sorted(B)]
            extra = ' witness_ok=%s B=%s' % (verify_surv(rows, n, Bt, c), ';'.join(''.join('%x' % v_ for v_ in T) for T in Bt))
        print(li, n, v, st['it'], st['packcl'], st['covcl'], '%.3f' % (time.time() - t0), extra, flush=True)
