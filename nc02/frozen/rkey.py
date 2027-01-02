"""Score of a packing (list of triples) from short/priority/README.md at de343b9 lines 13-18, written by NC02:
row graph joins rows sharing a point; A adjacency, e edges, t_i = 3 + deg i, a = A t.
key = (e, -t.t, -t.a, -a.a, -tr A^3, -tr A^4, -tr A^5, -tr A^6); smaller is better (lexicographic)."""
import numpy as np
def rowgraph(rows):
    p = len(rows); S = [set(r) for r in rows]
    A = np.zeros((p, p), dtype=np.int64)
    for i in range(p):
        for j in range(i + 1, p):
            if S[i] & S[j]: A[i, j] = A[j, i] = 1
    return A
def key(rows, depth=8):
    A = rowgraph(rows); e = int(A.sum()) // 2
    t = 3 + A.sum(axis=1); a = A @ t
    k = [e, -int(t @ t), -int(t @ a), -int(a @ a)]
    M = A @ A
    for _ in range(3, 7):
        M = M @ A; k.append(-int(np.trace(M)))
    return tuple(k[:depth])
def connected(rows):
    A = rowgraph(rows); p = len(rows); seen = {0}; st = [0]
    while st:
        u = st.pop()
        for v in range(p):
            if A[u, v] and v not in seen: seen.add(v); st.append(v)
    return len(seen) == p
