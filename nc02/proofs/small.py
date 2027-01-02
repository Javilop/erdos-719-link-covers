"""Verify the elementary small-link consequences without graph databases."""
from itertools import combinations as choose
from collections import Counter


def check():
    for q in range(2,7):
        V=tuple(range(q))
        E=[frozenset(e) for e in choose(V,2)]
        star=[sum(1<<i for i,e in enumerate(E) if x in e) for x in V]
        # An admissible matching is a list of present disjoint edges.
        # Its other incident edges outside a cover of the same size must be absent.
        reductions=set()
        for k in range(1,1+q//2):
            for m in choose(range(len(E)),k):
                ends=frozenset().union(*(E[i] for i in m))
                if len(ends)!=2*k:
                    continue
                have=sum(1<<i for i in m)
                for cover in choose(V,k):
                    miss=sum(1<<i for i,e in enumerate(E)
                             if i not in m and ends&e and e.isdisjoint(cover))
                    reductions.add((have,miss))
        counts=Counter()
        for graph in range(1<<len(E)):
            deg=min((s&graph).bit_count() for s in star)
            if deg<2:continue
            if any(graph&have==have and not graph&miss for have,miss in reductions):
                continue
            if q<5 or deg<q-2:
                raise ValueError((q,graph,deg))
            counts[graph.bit_count()] += 1
        print(q,dict(counts),flush=True)


if __name__=='__main__':
    check()
