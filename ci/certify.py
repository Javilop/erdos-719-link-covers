#!/usr/bin/env python3
"""Build a necessary CNF for each exported class. Validate all solver proofs."""

from itertools import combinations as choose
from pathlib import Path
import collections
import multiprocessing as mp
import sys
import subprocess as sp
import tempfile


def check(ok):
    if not ok:
        raise ValueError("unexpected data or incomplete elimination")


alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def splits(file):
    with open(file) as h:
        ix, n, m, ln, order = map(int, next(h).split())
        ct = []
        men = []
        en = []
        for i in range(ln):
            t, y, c = next(h).split()
            ct.append(tuple(map(alphabet.index, t)))
            if y == "1":
                en.append(i + 1)
            if c == "1":
                men.append(i + 1)
        neg = [[-1 - int(i) for i in l.split()] for l in h]
    check(len(men) == 9 and set(men).issubset(en))
    check(all(len(x) == 3 and tuple(sorted(set(x))) == x and max(x) < n for x in ct))
    check(
        len(set(ct)) == ln
        and all(2 <= len(xs) <= order and all(-ln <= v < 0 for v in xs) for xs in neg)
    )
    return ix, n, m, ln, ct, en, men, neg, order


def encode(file, index, depth):
    ix, n, m, ln, t, en, men, neg, order = splits(file)
    check(ix == index and 13 <= n <= 19 and m == 9 and order == depth)
    C = neg + [[i] for i in men]
    pair = collections.defaultdict(list)

    for h in en:
        for p in choose(t[h - 1], 2):
            pair[p].append(h)

    q = {p: ln + 1 + j for j, p in enumerate(pair)}
    lid = ln + len(q)

    nei = [{} for _ in range(n)]
    for p, V in pair.items():
        a, b = p
        v = q[p]
        nei[a][b] = v
        nei[b][a] = v
        C.append([-v] + V)
        for x in V:
            C.append([-x, v])
            C.append([-x] + [z for z in V if z != x])
    fixed = set(men)
    # If q <= 6 at a vertex then a supported neighbor has at most one non-neighbor in that link.
    for x in range(n):
        forced = set(j for h in men if x in t[h - 1] for j in t[h - 1] if x != j)
        optional = set(nei[x]) - forced
        dct = nei[x]
        for size in (4, 5, 6):
            if len(forced) > size:
                continue
            for V in choose(optional, size - len(forced)):
                W = forced | set(V)
                outside = [dct[j] for j in optional if j not in W]
                if size == 4:
                    C.append(outside)
                    continue
                for j in W:
                    A = set(W) - {j}
                    edges = dict(
                        (next(k for k in t[h - 1] if k != x and k != j), h)
                        for h in pair[tuple(sorted((x, j)))]
                    )
                    for a, b in choose(A, 2):
                        nec = [edges[y] for y in (a, b) if y in edges]
                        if fixed.intersection(nec):
                            continue
                        # Guard optional vertices defining W when the true order is less than size.
                        C.append(outside + [-dct[k] for k in V] + nec)
    # Two distinct exterior tips on each two incident pairs.
    for x in en:
        abc = t[x - 1]
        for i in abc:
            j, k = sorted(set(abc) - {i})
            A = pair[tuple(sorted((j, i)))]
            B = pair[tuple(sorted((k, i)))]
            for h in A:
                if h == x:
                    continue
                z = next(u for u in t[h - 1] if u not in abc)
                C.append([-x, -h] + [r for r in A + B if r != x and z not in t[r - 1]])
    # Two vertices cannot both become isolated on deleting two others.
    for v in range(n):
        for j, k in choose(nei[v], 2):
            A = pair[min(v, j), max(v, j)]
            B = pair[min(v, k), max(v, k)]
            ca = {a for z in A for a in t[z - 1]} - {v, j, k}
            cb = {a for z in B for a in t[z - 1]} - {v, j, k}
            for l, r in choose(ca & cb, 2):
                C.append(
                    [-nei[v][j], -nei[v][k]]
                    + [z for z in A + B if not {l, r}.intersection(t[z - 1])]
                )
    # In a link, two disjoint edges cannot have all remaining contacts
    # at one of them covered by the two ends of the other.
    for x in en:
        a = set(t[x - 1])
        for y in en:
            b = set(t[y - 1])
            if len(a & b) != 1:
                continue
            i = next(iter(a & b))
            z, r = sorted(b - a)
            O = pair[tuple(sorted((i, z)))] + pair[tuple(sorted((i, r)))]
            C.append([-x, -y] + [j for j in O if j != y and len(a.intersection(t[j - 1])) == 1])
    return lid, C


def verify(task):
    index, depth, rup = task
    file = Path(f"case-{index}-{depth}.txt")
    n, clauses = encode(file, index, depth)
    with tempfile.TemporaryDirectory(dir=".") as d:
        cnf = Path(d) / "formula.cnf"
        proof = Path(d) / "proof.lrat"
        with cnf.open("w") as out:
            print("p cnf", n, len(clauses), file=out)
            for c in clauses:
                print(*c, 0, file=out)
        del clauses
        # A first solver attempt may time out or admit a model.
        # Neither outcome constitutes a proof. Try the larger exchange set.
        args = ["cadical", "-q", "--lrat", "--no-binary"]
        if depth == 3:
            args.extend(["-c", "35000"])
        res = sp.run([*args, cnf, proof], stdout=sp.DEVNULL)
        if res.returncode in (0, 10) and depth == 3:
            return index, False
        check(res.returncode == 20)
        sp.run([rup, cnf, proof], check=True, stdout=sp.DEVNULL)
        return index, True


def main():
    directory = Path(sys.argv[1]).resolve()
    workers = int(sys.argv[2])
    check(1 <= workers <= 64)
    cases = []
    with open("ledger.txt") as log:
        for line in log:
            ix, n, stage, calls = map(int, line.split())
            check(9 <= n <= 19 and 2 <= stage <= 5 and stage != 5 or (13 <= n <= 19 and stage == 5))
            if stage == 5:
                cases.append(ix)
    check(cases == sorted(set(cases)))
    need = cases
    with open("verified.txt", "w") as out:
        for depth in (3, 4):
            if not need:
                break
            if depth == 4:
                sp.run([directory / "nine", "four", str(workers), *map(str, need)], check=True)
            tasks = [(i, depth, directory / "rup") for i in need]
            with mp.Pool(workers) as pool:
                results = pool.map(verify, tasks, chunksize=1)
            check([i for i, _ in results] == need)
            for i, ok in results:
                if ok:
                    print(i, depth, file=out)
            need = [i for i, ok in results if not ok]
            print(
                f"depth {depth} verified {len(results) - len(need)} remaining {len(need)}",
                flush=True,
            )
        check(not need)
    print(f"All {len(cases)} exported classes checked.")


if __name__ == "__main__":
    main()
