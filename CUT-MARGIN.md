# A correction to §6.2 of the verification guide

This concerns the **third conjunct** of `CutGraphCheck` in
[formal/FiniteGraph.lean](formal/FiniteGraph.lean), lines 22–32.
No statement in the manuscript or Lean files needs to change.

Write e for the number of edges of Q and k for the number of its
vertices of degree 11. The proof in [nine.tex](nine.tex), lines 422–435,
uses 4e − 2k ≥ 194. The tight case *of the graph calculation* in the
original guide was misidentified. For the graph hypotheses alone the
minimum is **202**. At e = 51 the value is 204. The minimum occurs at
e = 52 with k = 3, giving a margin of 8 over 194.

### Lower bound under the graph hypotheses

On eleven active vertices, k = 0 and e ≥ 51. On twelve vertices, the
level enumeration of §6.2 gives the following maxima, including the
complete graph. Each missing edge is an edge of the complement H, so
k counts the isolated vertices of H.

| e | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| max k | 0 | 3 | 4 | 4 | 4 | 5 | 7 | 7 | 7 | 8 | 8 | 8 | 9 | 9 | 10 | 12 |
| min 4e − 2k | 204 | 202 | 204 | 208 | 212 | 214 | 214 | 218 | 222 | 224 | 228 | 232 | 234 | 238 | 240 | 240 |

This sharper statement uses the finite enumeration. For the original
194, the argument in §9 of the paper suffices once e ≥ 51 is known.

### A graph attaining 202

Use vertices 0 through 11. Take H on 0 through 7 to be the cycle
0,1,…,7,0 with the two extra edges 15 and 37. Join vertex 8 to 0,2,4,6
and leave 9,10,11 isolated. Put Q equal to the complement of H.
Then Q has 52 edges, eight vertices of degree 8, one of degree 7 and
three of degree 11.

For a cut let t be the smaller number of vertices of {0,…,8} on one
side. There are three further vertices. The following bounds prove
the cut hypothesis directly. The second row minimizes the internal
pairs of the complete graph by putting as many of those three vertices
as needed on the smaller side to approach a balanced cut.

| t | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Internal pairs in the complete graph, at least | 39 | 34 | 31 | 30 | 30 |
| Edges of H crossing the cut, at least | 0 | 3 | 4 | 5 | 5 |
| Internal edges of Q, at least | 25 | 23 | 21 | 21 | 21 |

Indeed H on these nine vertices is triangle-free, has minimum degree
three and every four-cycle uses vertex 8. To see the last fact, in
the eight-cycle each extra edge joins opposite vertices, and the two
extra edges have no endpoints joined by a cycle edge. Thus t = 3
has at most two internal H-edges on that side. For t = 4 there are
at most three such edges unless that side is a four-cycle, in which
case its degree sum is at least 13. Subtract twice the internal count
from the degree sum to get the crossing bounds. The last row subtracts
14 from the second row and adds the third. The side {0,1,9,10,11}
gives equality at 21.

### Why the example does not extend to the full hypotheses of §9

This example certifies sharpness only for the abstract graph statement.
In fact it **cannot** occur as the pair shadow of the family L in §9
with packing number ten and the link bounds at lines 391–420.

Write a, b and c for the numbers of triples of L containing respectively
zero, one and two of the three universal vertices 9,10,11. Sum the
link sizes on vertices 0 through 8. Their lower bounds give

```text
167 = 8·19 + 15 ≤ 3a + 2b + c.
```

Among vertices 0 through 8 there are 22 edges of Q and 16 triangles.
The latter count also follows by inclusion-exclusion, 84 − 14·7 +
8·3 + 6 = 16, since H has no triangles. Thus a ≤ 16, c ≤ 3·9 = 27,
and 2(a+b) ≥ 167 − 16 − 27 = 124.

Here is a partition of the 16 + 3·22 = 82 candidate triangles with
at most one universal vertex into six packings. The symbols A and B
denote vertices 10 and 11. Each line contains triples of Q with no
pair repeated within that line, all 82 triples are distinct, and none
has two universal vertices. These tests alone verify coverage.

```text
024 039 06B 136 14A 17B 189 25B 26A 279 35A 38B 469 78A
025 06A 13A 169 18B 249 27B 35B 389 46B 47A 579 58A
026 03B 049 05A 147 16B 18A 24B 259 27A 358 369 46A 57B 789
029 036 04A 05B 13B 149 17A 246 25A 359 38A 47B 578
02A 035 04B 069 138 146 179 247 26B 36A 57A 589 78B
02B 03A 046 059 139 14B 16A 178 24A 257 269 36B 479 58B
```

Restrict each line to triples of L. Some line retains at least
⌈62/6⌉ = 11 triples, contradicting packing number ten. This excludes
this example only. No optimality claim for full links, extension of
the theorem's packing range or additional Lean theorem is intended.

The maximum counts come from the original Python study assisted by
Anthropic's Claude. OpenAI Codex assisted Javi Lopez with the correction,
the example and the packing certificate. CaDiCaL 2.1.2 found the
partition. The six lines can be checked without a solver.
