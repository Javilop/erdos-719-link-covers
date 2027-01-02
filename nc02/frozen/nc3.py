#!/usr/bin/env python3
"""NC02 copy of NC01 nc2.py with the priority rule (score key from short/priority/README.md at de343b9) added.
NC01 own exclusion, version 2 (minimal-failure mode). Written from the Lean definitions only (see ledger_u3qaa6.md).
Per class J (connected linear p-row packing on points 0..n-1): is there B, J <= B <= J + domain, with
  nu(B) <= p, tau_2(B) >= c+1 (c = 2p), and (mode 'min') B obeying R1 and R2 (necessary for a Failure, lemma G)?
EXCL = none (solver UNSAT), SURV = found (witness rechecked by plain recursion).
mode 'core': no R1/R2 (this is the exact core; used for controls and cross-checks)."""
import sys, itertools, time, random
sys.path.insert(0, '/home/exedev/MathDyad/subs-1228/NC02/own')
from nc import rows_from_bipartite, check_packing_input, verify_surv
from pysat.solvers import Minicard, Glucose4, Cadical153
import os
PHASE = os.environ.get('NC_PHASE', '1') == '1'
MAINS = os.environ.get('NC_MAIN', 'cd')
PACKS = os.environ.get('NC_PACK', 'cd')
WB = int(os.environ.get('NC_WB', '3'))
TM = int(os.environ.get('NC_TM', '3'))
CUTS_DENSE = int(os.environ.get('NC_CUTS_DENSE', '3'))
TL = float(os.environ.get('NC_TL', '1e9'))
IMP = int(os.environ.get('NC_IMP', '4'))      # max width of improving/disconnecting exchanges (lazy)
IMPE = int(os.environ.get('NC_IMPE', '2'))    # eager width
TIP = int(os.environ.get('NC_TIP', '0'))      # tip rule (two outside tips for ab u ac)
BADKEY = os.environ.get('NC_BADKEY', '')      # deliberately wrong orders, for controls only
from rkey import key as rkey
import numpy as np
from pysat.card import CardEnc, EncType

def link_reduce(edges, tmax):
    """R2': a matching M of the link (1 <= |M| <= tmax) and S, |S| <= |M|, covering every link edge that meets V(M)
    and is not in M.  Exhaustive over |M| <= tmax."""
    E = list(edges)
    def vc(es, k):   # vertex cover of es with <= k vertices, or None
        if not es: return frozenset()
        if k == 0: return None
        u, v = es[0]
        for w in (u, v):
            r = vc([e for e in es if w not in e], k - 1)
            if r is not None: return r | {w}
        return None
    def matchings(t, start, Mv):
        if t == 0: yield []; return
        for k in range(start, len(E)):
            u, v = E[k]
            if u in Mv or v in Mv: continue
            for rest in matchings(t - 1, k + 1, Mv | {u, v}): yield [E[k]] + rest
    for t in range(1, tmax + 1):
        found_any = False
        for M in matchings(t, 0, frozenset()):
            found_any = True
            Mv = {w for e in M for w in e}; Ms = set(M)
            need = [e for e in E if e not in Ms and (e[0] in Mv or e[1] in Mv)]
            S = vc(need, t)
            if S is not None: return (M, S)
        if not found_any: break
    return None

def solve2(rows, n, c=None, mode='min', maxit=10**6, seed=1, W=2):
    p = len(rows); c = 2 * p if c is None else c
    CUTS = n <= p + CUTS_DENSE
    rowset = set(rows)
    cand = [T for T in itertools.combinations(range(n), 3)
            if T not in rowset and any(len(set(T) & set(R)) >= 2 for R in rows)]
    tri = list(rows) + cand; m = len(tri); tsets = [frozenset(T) for T in tri]
    att = [[r for r in range(p) if len(tsets[i] & tsets[r]) >= 2] for i in range(m)]
    V = lambda i: i - p + 1          # var of candidate i (i >= p)
    main = (Glucose4() if MAINS == 'g4' else Cadical153() if MAINS == 'cd' else Minicard()); st = {'it': 0, 'pack': 0, 'link': 0, 'cov': 0, 'eager': 0}
    def addcl(lits_pos, lits_neg):   # clause OR x_i (i in pos) OR NOT x_j (j in neg), rows are constant true
        if any(i < p for i in lits_pos): return True
        cl = [V(i) for i in lits_pos] + [-V(j) for j in lits_neg if j >= p]
        if not cl: return False      # empty clause: nothing can satisfy it
        main.add_clause(cl); return True
    # eager exchanges of width w <= W: drop w rows D, add w+1 pairwise-compatible candidates attached only inside D
    # (and together attached to all of D). Each gives a (p+1)-packing, so not all w+1 can be present.
    for w in range(1, W + 1):
        for D in itertools.combinations(range(p), w):
            Ds = set(D)
            A = [i for i in range(p, m) if set(att[i]) <= Ds]
            def cliques(start, chosen, used):
                if len(chosen) == w + 1:
                    if used == Ds: yield list(chosen)
                    return
                for k in range(start, len(A)):
                    i = A[k]
                    if all(len(tsets[i] & tsets[j]) <= 1 for j in chosen):
                        yield from cliques(k + 1, chosen + [i], used | set(att[i]))
            for Q in cliques(0, [], set()):
                addcl([], Q); st['eager'] += 1
    # ---- priority rule: forbid k new triples (pairwise pair-disjoint, each touching only rows of D, together touching
    # all of D, |D| = k) whose swap for D gives a disconnected packing, or a spanning packing with strictly smaller key.
    pm = [sum(1 << v for v in T) for T in tri]; FULL = (1 << n) - 1
    def keyof(rl):
        k = rkey([tri[i] for i in rl])
        if BADKEY == 'label': return k + tuple(sorted(tri[i] for i in rl))   # ties broken by point labels: NOT invariant
        return k
    key0 = keyof(list(range(p)))
    def conn(rl):
        seen = 1; frontier = [0]; L = len(rl)
        while frontier:
            u = frontier.pop()
            for v in range(L):
                if not (seen >> v) & 1 and pm[rl[u]] & pm[rl[v]]: seen |= 1 << v; frontier.append(v)
        return seen == (1 << L) - 1
    def bad_exchange(D, N):
        rl = [r for r in range(p) if r not in D] + list(N)
        if not conn(rl): return 'disc' if mode == 'min' else None   # core mode: order only connected packings
        cov_ = 0
        for i in rl: cov_ |= pm[i]
        if cov_ != FULL and BADKEY != 'nospan': return None       # 'nospan': wrong on purpose (controls only)
        if not BADKEY:
            # first key entry (row-graph edge count) by bit operations; full key only on a tie
            e_ = sum(1 for u in range(p) for v in range(u + 1, p) if pm[rl[u]] & pm[rl[v]])
            if e_ != key0[0]: return 'imp' if e_ < key0[0] else None
        kk = keyof(rl)
        if kk < key0 or (BADKEY == 'tiestrict' and kk == key0): return 'imp'
        return None
    impseen = set()
    def exchanges(Dsize_max, pool):
        """yield (D, N): N pairwise compatible from pool, |N| = |D| = w, att(N) union == D"""
        for w in range(1, Dsize_max + 1):
            for D in itertools.combinations(range(p), w):
                Ds = set(D); A = [i for i in pool if set(att[i]) <= Ds]
                if len(A) < w: continue
                def rec(start, chosen, used):
                    if len(chosen) == w:
                        if used == Ds: yield list(chosen)
                        return
                    for k in range(start, len(A)):
                        i = A[k]
                        if all(len(tsets[i] & tsets[j]) <= 1 for j in chosen):
                            yield from rec(k + 1, chosen + [i], used | set(att[i]))
                for N in rec(0, [], set()): yield D, N
    for D, N in exchanges(IMPE, list(range(p, m))):
        why_ = bad_exchange(D, N)
        if why_:
            impseen.add(frozenset(N)); st['imp'] = st.get('imp', 0) + 1
            if not addcl([], N): return 'EXCL', st, None, 'imp-empty'
    pair_tris = {}
    for i in range(m):
        for e in itertools.combinations(tri[i], 2): pair_tris.setdefault(e, []).append(i)
    if mode == 'min':
        for i in range(m):
            for e in itertools.combinations(tri[i], 2):
                others = [j for j in pair_tris[e] if j != i]
                if not addcl(others, [i]): return 'EXCL', st, None, 'R1-empty'
                st['eager'] += 1
    if mode == 'min' and TIP:
        # tip rule: for T = abc present and centre a, the points y outside T with aby or acy present number >= 2
        for i in range(m):
            for a_ in tri[i]:
                b_, c_ = [v for v in tri[i] if v != a_]
                tips = {}
                for e in ((min(a_, b_), max(a_, b_)), (min(a_, c_), max(a_, c_))):
                    for j in pair_tris[e]:
                        if j == i: continue
                        y = next(iter(tsets[j] - set(e))); tips.setdefault(y, []).append(j)
                for y in range(n):
                    others = [j for z, js in tips.items() if z != y for j in js]
                    if not addcl(others, [i]): return 'EXCL', st, None, 'tip-empty'
    pairs = list(itertools.combinations(range(n), 2)); pid = {q: k + 1 for k, q in enumerate(pairs)}; P = len(pairs)
    cov = Minicard()
    for i in range(m): cov.add_clause([-(P + 1 + i)] + [pid[e] for e in itertools.combinations(tri[i], 2)])
    cov.add_atmost(list(range(1, P + 1)), c)
    if PACKS == 'mc':
        pk = Minicard()
    else:
        pk = Cadical153() if PACKS == 'cd' else Glucose4()
    for i in range(m):
        pk.add_clause([-(i + 1), m + 1 + i])
        for j in range(i + 1, m):
            if len(tsets[i] & tsets[j]) >= 2: pk.add_clause([-(i + 1), -(j + 1)])
    if PACKS == 'mc':
        pk.add_atmost([-(i + 1) for i in range(m)], m - (p + 1))
    else:
        enc = CardEnc.atleast(lits=[i + 1 for i in range(m)], bound=p + 1, top_id=2 * m, encoding=EncType.seqcounter)
        for cl in enc.clauses: pk.add_clause(cl)
    def find_pack(B):
        if not pk.solve(assumptions=[(m + 1 + i) if i in B else -(m + 1 + i) for i in range(m)]): return None
        mod = pk.get_model(); return [i for i in range(m) if mod[i] > 0]
    def find_cover(B):
        if not cov.solve(assumptions=[(P + 1 + i) if i in B else -(P + 1 + i) for i in range(m)]): return None
        mod = cov.get_model(); return [pairs[k] for k in range(P) if mod[k] > 0]
    covered = lambda C, i: any(a in tsets[i] and b in tsets[i] for a, b in C)
    rng = random.Random(seed); lcache = {}; seen = set()
    # shadow variables s_e (e a pair not inside a row): s_e -> some present candidate contains e
    rowpairs = {e for R in rows for e in itertools.combinations(R, 2)}
    top = [m]   # main vars 1..m-p used by candidates; next free id
    svar = {}
    for e in pairs:
        if e in rowpairs: continue
        top[0] += 1; svar[e] = top[0]
        main.add_clause([-svar[e]] + [V(j) for j in pair_tris.get(e, [])])
    cutseen = set()
    if CUTS:
        sides = ((np.arange(1 << (n - 1))[:, None] >> np.arange(n)[None, :]) & 1).astype(np.int8)
        sides[:, n - 1] = 0
        INT = np.stack([sides[:, a] == sides[:, b] for (a, b) in pairs], axis=1).astype(np.int16)
    def cut_check(B):
        """if some bipartition has <= c internal shadow pairs of B, add: internal shadow > c (valid: internal pairs cover all)."""
        sh = sorted({pid[e] - 1 for i in B for e in itertools.combinations(tri[i], 2)})
        cnt = INT[:, sh].sum(axis=1)
        mk = int(np.argmin(cnt))
        if cnt[mk] > c: return False
        mask = mk; side = lambda v: (mask >> v) & 1 if v < n - 1 else 0
        if mask in cutseen: raise RuntimeError('cut repeated')
        cutseen.add(mask)
        inner = [(a, b) for (a, b) in pairs if side(a) == side(b)]
        fixed = sum(1 for e in inner if e in rowpairs)
        lits = [svar[e] for e in inner if e not in rowpairs]
        need = c + 1 - fixed
        if need > len(lits):
            return 'EMPTY'
        if need > 0:
            enc = CardEnc.atleast(lits=lits, bound=need, top_id=top[0], encoding=EncType.seqcounter)
            top[0] = max(top[0], enc.nv)
            for cl in enc.clauses: main.add_clause(cl)
        st['cut'] = st.get('cut', 0) + 1
        return True
    if PHASE: main.set_phases([-V(i) for i in range(p, m)])
    T0 = time.time()
    while st['it'] < maxit:
        st['it'] += 1
        if time.time() - T0 > TL: return 'UNRES', st, None, 'time'
        if not main.solve(): return 'EXCL', st, None, ''
        pos = {l for l in main.get_model() if l > 0}
        B = set(range(p)) | {i for i in range(p, m) if V(i) in pos}
        if CUTS:
            r_ = cut_check(B)
            if r_ == 'EMPTY': return 'EXCL', st, None, 'cut-empty'
            if r_: continue
        # all exchanges of width <= WB present in B (each is a (p+1)-packing: rows outside D plus the w+1 new triples)
        found = 0
        Bc = [i for i in B if i >= p]
        for w in range(1, min(WB, p) + 1):
            for D in itertools.combinations(range(p), w):
                Ds = set(D); A = [i for i in Bc if set(att[i]) <= Ds]
                if len(A) < w + 1: continue
                def cl2(start, chosen, used):
                    if len(chosen) == w + 1:
                        if used == Ds: yield list(chosen)
                        return
                    for k in range(start, len(A)):
                        i = A[k]
                        if all(len(tsets[i] & tsets[j]) <= 1 for j in chosen):
                            yield from cl2(k + 1, chosen + [i], used | set(att[i]))
                for N in cl2(0, [], set()):
                    key = frozenset(N)
                    if key in seen: continue
                    seen.add(key); assert addcl([], N); found += 1
        if found:
            st['pack'] += found; continue
        if IMP > IMPE or True:
            fi = 0
            for D, N in exchanges(IMP, Bc):
                kN = frozenset(N)
                if kN in impseen: continue
                impseen.add(kN)
                if bad_exchange(D, N):
                    assert addcl([], N); fi += 1
            if fi:
                st['imp'] = st.get('imp', 0) + fi; continue
        Q = find_pack(B)
        if Q is not None:
            assert len(Q) >= p + 1 and all(i in B for i in Q)
            assert all(len(tsets[a] & tsets[b]) <= 1 for a, b in itertools.combinations(Q, 2))
            assert addcl([], Q), 'rows alone pack p+1'
            st['pack'] += 1; continue
        if mode == 'min':
            added = False
            for x in range(n):
                through = [i for i in B if x in tsets[i]]
                edges = tuple(sorted(tuple(sorted(tsets[i] - {x})) for i in through))
                if edges not in lcache: lcache[edges] = link_reduce(list(edges), min(p, TM))
                red = lcache[edges]
                if red is None: continue
                M, S = red; Ms = set(M)
                assert 1 <= len(M) <= p and len(S) <= len(M)
                assert all(len(set(a) & set(b)) == 0 for a, b in itertools.combinations(M, 2))
                Mv = {w for e in M for w in e}
                assert all(e in Ms or e[0] in S or e[1] in S for e in edges if e[0] in Mv or e[1] in Mv) and Ms <= set(edges)
                Mi = [pair_tris[tuple(sorted((x,) + e))][0] if False else
                      next(j for j in pair_tris[e] if x in tsets[j]) for e in M]
                unc = [j for j in range(p, m) if x in tsets[j] and
                       (lambda e: e not in Ms and e[0] not in S and e[1] not in S and (e[0] in Mv or e[1] in Mv))(tuple(sorted(tsets[j] - {x})))]
                if not addcl(unc, Mi): return 'EXCL', st, None, 'R2-empty'
                st['link'] += 1; added = True
            if added: continue
        C = find_cover(B)
        if C is None:
            return 'SURV', st, B, ''
        assert len(C) <= c and all(covered(C, i) for i in B)
        # enlarge: try to cover more candidates with another <= c pair cover (chunked greedy, capped)
        cur = set(B) | {i for i in range(p, m) if covered(C, i)}
        rest = [i for i in range(p, m) if i not in cur]; rng.shuffle(rest)
        stack = [rest] if rest else []; calls = 0
        while stack and calls < 24:
            ch = stack.pop(); calls += 1
            C2 = find_cover(cur | set(ch))
            if C2 is not None:
                C = C2; cur |= set(ch) | {i for i in range(p, m) if covered(C, i)}
            elif len(ch) > 1:
                h = len(ch) // 2; stack += [ch[h:], ch[:h]]
        assert len(C) <= c and all(covered(C, i) for i in B)
        unc = [i for i in range(p, m) if not covered(C, i)]
        if not addcl(unc, []): return 'EXCL', st, None, 'cover-all'
        st['cov'] += 1
    return 'UNRES', st, None, ''

if __name__ == '__main__':
    # nc2.py FILE.g6 n R K [mode] [cdelta]  -> lines i with i % K == R
    f, n = sys.argv[1], int(sys.argv[2])
    R = int(sys.argv[3]) if len(sys.argv) > 3 else 0; K = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    mode = sys.argv[5] if len(sys.argv) > 5 else 'min'; cd = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    for li, line in enumerate(open(f)):
        if li % K != R: continue
        rows = rows_from_bipartite(line, n); check_packing_input(rows, n)
        t0 = time.time(); c = 2 * len(rows) + cd
        v, st, B, why = solve2(rows, n, c, mode)
        extra = ''
        if v == 'SURV':
            rs = set(rows); allT = list(rows) + [T for T in itertools.combinations(range(n), 3)
                    if T not in rs and any(len(set(T) & set(R_)) >= 2 for R_ in rows)]
            Bt = [allT[i] for i in sorted(B)]
            extra = ' witness_ok=%s B=%s' % (verify_surv(rows, n, Bt, c), ';'.join(''.join('%x' % v_ for v_ in T) for T in Bt))
        print(li, n, v, st['it'], st['pack'], st['link'], st['cov'], st.get('imp', 0), '%.3f' % (time.time() - t0), why + extra, flush=True)
