"""Check all clauses of CutGraphCheck and the margin in CUT-MARGIN.md.

Python 3.10+ standard library. Run python3 -I -B ci/cut51.py.
This is a finite calculation outside Lean. No nauty or precomputed graphs.
"""

from itertools import combinations
from math import comb
from pathlib import Path


def check(ok, *data):
    if not ok:
        raise RuntimeError(data)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def twins(rows, i, j):
    # Swapping i and j alone is a graph automorphism.
    return rows[i] & ~(1 << j) == rows[j] & ~(1 << i)


def canonical(rows):
    # Each leaf is an actual relabelling. Repeated keys can therefore
    # never merge nonisomorphic graphs. Refine ordered cells by counts
    # of neighbours in each cell. Individualise a vertex when needed.
    vertices = range(len(rows))

    def visit(cells):
        while True:
            masks = [sum(1 << v for v in group) for group in cells]
            split = []
            for group in cells:
                if len(group) == 1:
                    split.append(group)
                    continue
                bins = {}
                for v in group:
                    key = tuple((rows[v] & m).bit_count() for m in masks)
                    bins.setdefault(key, []).append(v)
                split.extend(bins[key] for key in sorted(bins))
            if len(split) == len(cells):
                break
            cells = split

        for idx, group in enumerate(cells):
            reps = []
            for v in group:
                if not any(twins(rows, v, w) for w in reps):
                    reps.append(v)
            if len(reps) > 1:
                return min(visit(cells[:idx] + [[v], [w for w in group if w != v]]
                                 + cells[idx+1:]) for v in reps)

        # Every remaining tie is between twins. Either order is equivalent.
        order = [v for group in cells for v in group]
        new = [0]*len(rows)
        for i, v in enumerate(order):
            new[v] = 1 << i
        return tuple(sum(new[w] for w in bits(rows[v])) for v in order)

    return visit([vertices])


def cuts(s, target, pairs):
    # One bit per cut, with the last point fixed. Start in the complete
    # graph. A slack of at least target can never become negative.
    same = {p: 0 for p in pairs}
    slack = [0]*target
    for A in range(1 << (s-1)):
        a = A.bit_count()
        r = comb(a, 2) + comb(s-a, 2) - 21
        check(r >= 0, "negative initial slack")
        if r >= target:
            continue
        slack[r] |= 1 << A
        for i, j in pairs:
            if not ((A >> i) ^ (A >> j)) & 1:
                same[i, j] |= 1 << A
    return same, slack


def tight(rows, same, slack):
    # Insert the current missing edges one at a time. The length of the
    # list counts how many more may be added before the final level.
    for i, row in enumerate(rows):
        for j in bits(row >> (i+1)):
            internal = same[i, i+1+j]
            check(not slack[0] & internal, "inadmissible parent", rows)
            # Only cuts internal to this pair lose one unit of slack.
            slack = [(x & ~internal) | (y & internal) for x, y in zip(slack, slack[1:])]
    return slack[0]


def extend(level, s, pairs, same, slack):
    out = set()
    for rows in level:
        forbidden = tight(rows, same, slack)
        # Interchangeable vertices give isomorphic children.
        first = [next(j for j in range(i+1) if twins(rows, i, j)) for i in range(s)]
        tried = set()
        for i, j in pairs:
            if rows[i] >> j & 1 or forbidden & same[i, j]:
                continue
            if max(rows[i].bit_count(), rows[j].bit_count()) >= s-6:
                continue
            key = tuple(sorted((first[i], first[j])))
            if key in tried:
                continue
            tried.add(key)
            child = list(rows)
            child[i] |= 1 << j
            child[j] |= 1 << i
            out.add(canonical(child))
    return out


def search(s):
    pairs = list(combinations(range(s), 2))
    target = len(pairs) - 50
    same, slack = cuts(s, target, pairs)
    ncuts = sum(mask.bit_count() for mask in slack)
    check(ncuts == {11: 462, 12: 1749}[s], "cut count", s, ncuts)
    level = {(0,)*s}
    counts, maxima, costs = [], [], []
    for missing in range(target+1):
        e = len(pairs) - missing
        counts.append(len(level))
        if not level:
            break
        check(e >= 51, "edge bound", s, next(iter(level)))
        kmax = 0
        for rows in level:
            degree = [s-1 - row.bit_count() for row in rows]
            k = degree.count(11)
            check(min(degree) >= (6 if s == 11 else 5), "degree bound", s, rows)
            check(4*e >= 194 + 2*k, "cost bound", s, rows)
            kmax = max(kmax, k)
        maxima.append(kmax)
        costs.append(4*e - 2*kmax)
        level = extend(level, s, pairs, same, slack)

    if s == 11:
        check(counts == [1, 1, 2, 5, 11, 0], "11 levels", counts)
        check(min(costs) == 204, "11 minimum", costs)
    else:
        check(counts == [1, 1, 2, 5, 11, 26, 68, 174, 481, 1389, 3622, 7634,
                         8404, 2718, 75, 2, 0], "12 levels", counts)
        check(maxima[::-1] == [0, 3, 4, 4, 4, 5, 7, 7, 7, 8, 8, 8, 9, 9, 10, 12],
              "12 maximum k", maxima)
        check(min(costs) == 202, "12 minimum", costs)
    print("s =", s, "cuts up to complement", ncuts, "levels from zero missing", counts)
    print("s =", s, "max k from 51 edges", maxima[::-1], "min cost", min(costs), flush=True)


def example():
    # Direct inspection of all bipartitions and of the six printed packings.
    missing = {tuple(sorted((i, (i+1) % 8))) for i in range(8)}
    missing |= {(1, 5), (3, 7)} | {(i, 8) for i in range(0, 8, 2)}
    Q = set(combinations(range(12), 2)) - missing
    degrees = [sum(v in e for e in Q) for v in range(12)]
    check(degrees == [8]*8 + [7] + [11]*3, "example degrees")
    check(4*len(Q) - 2*degrees.count(11) == 202, "example cost")
    check(min(sum(((A >> i) & 1) == ((A >> j) & 1) for i, j in Q)
              for A in range(1 << 12)) == 21, "example cut")

    wanted = {t for t in combinations(range(12), 3) if t[1] < 9
              and set(combinations(t, 2)) <= Q}
    check(len(wanted) == 82 and sum(t[2] < 9 for t in wanted) == 16, "triangle counts")
    doc = (Path(__file__).resolve().parents[1] / "CUT-MARGIN.md").read_text(encoding="utf-8")
    lines = doc.split("```text\n")[-1].split("\n```")[0].splitlines()
    check(len(lines) == 6, "packing count")
    for line in lines:
        used = set()
        for word in line.split():
            t = tuple(int(c, 12) for c in word)
            pairs = set(combinations(t, 2))
            check(t in wanted and not pairs & used, "bad packing entry", word)
            wanted.remove(t)
            used.update(pairs)
    check(not wanted, "missing triangles", wanted)
    print("Example passed all 4096 cuts and six packings of 82 triangles.")


if __name__ == "__main__":
    example()
    search(11)
    search(12)
    print("PASS. All three graph conclusions hold. Minimum of 4e - 2k is 202.")
