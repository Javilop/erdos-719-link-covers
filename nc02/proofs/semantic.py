"""Independent check of the unsatisfiable premises for a prescribed row pattern.

No search code, solver, exported variable maps or implementation of the priority
test is imported. A DIMACS clause is accepted only with a mathematical reason.
"""
from collections import Counter
from itertools import combinations as choose
from pathlib import Path
import sys


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def matrix(rows):
    return [[int(i != j and bool(x & y)) for j, y in enumerate(rows)]
            for i, x in enumerate(rows)]


def score(a):
    # Successive components suffice for strict lexicographic comparison.
    t = [3 + sum(line) for line in a]
    yield sum(sum(line) for line in a) // 2
    yield -sum(x*x for x in t)
    s = [sum(x*y for x, y in zip(line, t)) for line in a]
    yield -sum(x*y for x, y in zip(t, s))
    yield -sum(x*x for x in s)
    g = [[i for i, x in enumerate(line) if x] for line in a]
    b = a
    for d in range(2, 7):
        b = [[sum(col[k] for k in nb) for col in zip(*b)] for nb in g]
        if d >= 3:
            yield -sum(row[j] for j, row in enumerate(b))


def disconnected(a):
    unseen = set(range(1, len(a)))
    todo = [0]
    while todo:
        i = todo.pop()
        new = {j for j in unseen if a[i][j]}
        unseen -= new
        todo.extend(new)
    return bool(unseen)


def exchanges(rows):
    old = tuple(score(matrix(rows)))
    ground = frozenset().union(*rows)
    def banned(new):
        if not new or any(len(u & v) > 1 for u, v in choose(new, 2)):
            return False
        rest = [u for u in rows if not any(len(u & v) > 1 for v in new)]
        p = rest + list(new)
        if len(p) != len(rows):
            return len(p) > len(rows)
        if frozenset().union(*p) != ground:
            return disconnected(matrix(p))
        a = matrix(p)
        for x, y in zip(score(a), old):
            if x != y:
                return x < y or disconnected(a)
        return disconnected(a)
    return banned


def names(rows):
    banned = exchanges(rows)
    points = sorted(frozenset().union(*rows))
    require(points == list(range(len(points))), 'ground')
    require(all(len(r)==3 for r in rows) and
            all(len(x & y) <= 1 for x,y in choose(rows,2)), 'packing')
    require(not disconnected(matrix(rows)), 'connected')
    # Every triple touches a row. A singleton strict improvement is impossible.
    opts = [frozenset(x) for x in choose(points,3)]
    opts = [x for x in opts if any(len(x & r) >= 2 for r in rows)
            and (x in rows or not banned([x]))]
    opts.sort(key=lambda t:sum(2**i for i in t))
    ids = {x:i+1 for i,x in enumerate(opts)}
    pairs = {}
    for x,i in ids.items():
        for p in choose(sorted(x),2):
            pairs.setdefault(frozenset(p),set()).add(i)
    active = {p:len(opts)+i+1 for i,p in enumerate(pairs)}
    return banned, points, ids, pairs, active


def simple_checks(rows, points, ids, pairs, active):
    order = {j:x for x,j in ids.items()}

    def or_cl(*xs):
        return frozenset(xs)

    for x in rows:
        yield or_cl(ids[x])
    for p,s in pairs.items():
        v = active[p]
        yield or_cl(-v,*s)
        for i in s:
            yield or_cl(-i,v)
            # A used pair has at least two tips.
            yield or_cl(-i,*(s-{i}))

    for v in points:
        N = {j:active[p] for p in active if v in p for j in p if j!=v}
        fixed = {j for x in rows if v in x for j in x if j!=v}
        # Small supports: at least five neighbours. At five or six every
        # vertex has at most one non-neighbour among the other vertices.
        for size in (4,5,6):
            if size < len(fixed):
                continue
            for extra in choose(N.keys()-fixed,size-len(fixed)):
                W = fixed | set(extra)
                outside = [z for j,z in N.items() if j not in W]
                if size==4:
                    yield or_cl(*outside)
                else:
                    guard = outside + [-N[j] for j in extra]
                    for j in W:
                        for k,l in choose(W-{j},2):
                            yield or_cl(*guard,*(ids[t] for u in (k,l)
                                        if (t:=frozenset((v,j,u))) in ids))
        # Two active vertices j, k isolated after deleting a,b.
        # Minimum degree two forces ja,kb. The other contacts meet {a,b}.
        for j,k in choose(N,2):
            inc = pairs[frozenset((v,j))] | pairs[frozenset((v,k))]
            for a,b in choose(N.keys()-{j,k},2):
                yield or_cl(-N[j],-N[k],
                        *(i for i in inc if a not in order[i] and b not in order[i]))

    for x,i in ids.items():
        for v in x:
            edges = [pairs[frozenset((v,k))] for k in x-{v}]
            total = edges[0] | edges[1]
            for j in total-{i}:
                # The two incident pairs have at least two distinct external tips.
                tip, = order[j]-x
                yield or_cl(-i,-j,*(k for k in total-{i} if tip not in order[k]))
            for y,j in ids.items():
                if x & y == {v}:
                    # Matching x-v, y-v. The vertices of y-v cannot cover
                    # every remaining contact. Require a contact at x-v.
                    yield or_cl(-i,-j,*(k for k in total-{i} if order[k]&y == {v}))


def audit(rows, cnf):
    banned,points,ids,pairs,active = names(rows)
    order = {j:x for x,j in ids.items()}
    plain = set(simple_checks(rows,points,ids,pairs,active))
    stats = Counter()
    with Path(cnf).open() as f:
        p,c,num,count=next(f).split()
        require((p,c)==('p','cnf') and int(num)==len(ids)+len(active),'header')
        for seq,line in enumerate(f,1):
            values = list(map(int,line.split()))
            require(values and values.pop()==0 and
                    all(1<=abs(i)<=int(num) for i in values),'format')
            clause = frozenset(values)
            if clause in plain:
                stats['link or definition'] += 1
            else:
                require(2<=len(clause)<=4 and all(k<0 and -k in order and order[-k] not in rows for k in clause)
                        and banned([order[-k] for k in clause]),(seq,values))
                stats[len(clause)] += 1
        require(int(count)==sum(stats.values()), 'count')
    print('All clauses justified',dict(stats))


if __name__=='__main__':
    rows=[frozenset(int(c,36) for c in r) for r in sys.argv[2:]]
    audit(rows,sys.argv[1])
