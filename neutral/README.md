# A strict cover for the irreducible case through seven

Javi Lopez · 29 December 2026 · [Calculation](strict.py) · [Expected output](counts.txt)

This is a shorter final step for [Theorem 3 of the sparse-defects paper](https://github.com/Javilop/erdos-719-sparse-defects/blob/a12b4b2b499881ce62724e5f33536bb4dc505259/paper.tex#L150-L161) (Erdős #719, [dd9k5x](https://erdosproblemaday.com/submission/dd9k5x)). It can replace lines 416–575. The earlier block and matching arguments remain essential. The original paper is unchanged.

## Statement and use

For a nonempty finite family $H$ of triples, let $p$ be the maximum size of a packing (no two rows share a pair), and let $\tau$ be the minimum number of pairs covering all triples. At an active point $x$ use the graph link $G_x$ with edges $ab$ for $xab\in H$ on their incident points. A reduction in a link consists of a matching $J$ of $j>0$ edges and at most $j$ vertices covering every edge outside $J$ incident to an endpoint of $J$.

**Strict lemma.** Suppose $p\le 7$, every active link admits no reduction, and every maximum packing is connected under nonempty intersection. Then $\tau(H)\le 2p-1$. The cover includes the packed rows.

This independently implies the ordinary bound $\tau\le 2p$ through seven. Take a counterexample with fewest triples. If a link has a reduction, pay the $j$ matching edges and join the centre to the covering vertices. This covers the $j$ corresponding rows and every triple sharing a pair with them. A packing of the uncovered family extends by those rows, so minimality finishes. If a maximum packing splits into two parts with disjoint supports, every triple shares a pair with a row by maximality and can do so in only one part since two pairs of a triple meet. Either assigned family has packing number equal to its row count, as any packing of it extends by the other original rows. Combine smaller covers. The remaining case contradicts the strict lemma.

For the implication (i) to (iii) in Theorem 3, use that ordinary bound at lines 205 and 411. Retain the [argument through irreducibility and connectedness](https://github.com/Javilop/erdos-719-sparse-defects/blob/a12b4b2b499881ce62724e5f33536bb4dc505259/paper.tex#L196-L415). The strict lemma now covers **all** of $H$ for less than $2p$, contradicting (i) even before omitting a maximum packing. The other implications are unchanged. This bypasses the level, incidence-price and shadow computations in that part of Theorem 3. Other uses of the through-nine theorem elsewhere in the paper still stand.

## Reduction to spanning packings

Here are all graph estimates needed. In a link without a reduction, deleting any nonempty set $X$ leaves fewer than $|X|$ components of order one or two. Indeed, if the isolates cannot be matched into $X$, take a minimal Hall obstruction $I$ among them. It has $|I|-1>0$ neighbours, matched by $I$ minus any one point. Those neighbours cover every other edge incident to this matching. Otherwise match the isolates into $X$ and add all edges of the two-point components. Paying $X$ gives a reduction if the matching has at least $|X|$ edges. See also [Section 3](../paper.tex#L148-L173).

Each link has minimum degree at least two (use an edge at a leaf), and no triangle component (use one edge and pay the third vertex). On four vertices minimum degree two gives a perfect matching, with remaining edges covered by two vertices of a four-cycle. Thus the link has order $q\ge 5$ and at least $q$ edges. In fact it has at least eight edges.

* For $q=5$ a degree-two vertex would leave at least two small components on deleting its neighbours. Hence minimum degree is at least three.
* For $q=6$ there is a perfect matching. Otherwise a maximum matching has two edges, since with only one edge two unmatched vertices could be matched to its distinct ends. The two exposed vertices are independent. If both touch one matched edge they can touch only the same end, to avoid augmentation. By minimum degree they must then both touch the other edge, again at a shared end. Deleting the two shared ends leaves two isolates. If the exposed vertices touch disjoint matched edges, each meets both ends of its own edge. Any edge between the two matched edges gives a perfect matching, and otherwise there are two triangle components. With a perfect matching and at most seven edges, at most four edges remain. If four remain two must meet, so at most three vertices cover the remainder, a reduction.
* For $q=7$ at most seven edges would give a disjoint union of cycles. Only a seven-cycle avoids a triangle component. Take three matching edges leaving one vertex exposed. Two of the four remaining edges meet there, again giving a reduction.
* For $q\ge 8$ use the degree bound.

Choose a maximum packing $M$ minimizing the number of intersecting row pairs, $\sum_i\binom{d_M(i)}{2}$, where $d_M(i)$ counts rows containing $i$. Suppose an active point $x$ is unused. For each edge $ab$ of $G_x$ maximality gives a unique row $abc$ of $M$. Exchanging it for $abx$ changes the sum by $1-d_M(c)$, so $c$ occurs only once. If $a$ also occurs once, all its neighbours in $G_x$ must lie in $\{b,c\}$ and it has both. Exchange on $ac$ to get that $b$ also occurs once. This isolates the row in $M$, impossible by connectedness if $p>1$. For $p=1$ the eight edges of $G_x$ cannot be supplied by one row. Thus both ends of each edge occur more than once, and distinct edges need distinct rows since the third point occurs once. This would require at least eight rows.

So $M$ spans. Its connected order gives $6\le n\le 2p+1$ active points, as each additional row adds at most two points. Hence $3\le p\le7$. Break ties by the least canonical code of [Section 2](../eight.tex) among spanning minimizers.

## Finite part

Use the [small-order search](../short/SHORT.md#why-the-same-search-applies-at-small-sizes) with the following changes. The driver checks the three source digests and each transformation. Two enumerators compare connected spanning packings up to relabelling. The counts for $p=3,4,5,6,7$ are $3,10,37,209,1513$. One elimination implementation treats all 1,772 classes.

1. Keep $M$ required throughout. Any other possible triple shares a pair with it. A pair-disjoint collection of alternatives touching fewer rows than its size enlarges the packing. At equality the exchange must give a connected packing and cannot give a spanning packing of smaller priority. The search uses exchanges of up to four rows. Incomplete detection of conflicts merely leaves more cases to check.
2. On surviving triples use the elementary link tests above (the program only needs $q$ edges on $q$ vertices). Any two pairs of a required triple must have at least two distinct outside tips between them. Otherwise the edge in the link at their common point gives a one-edge reduction. Possible link supports must contain the mandatory neighbours. On any such support further edge deletion cannot decrease the number of one- and two-point components after deleting $X$.
3. For each cut the internal pairs of the surviving shadow cover all remaining triples. In a uniformly random balanced cut each pair is internal with probability $\lfloor(n-1)/2\rfloor/(n-\mathbf1_{2\mid n})$. Require expected cost **strictly below** $2p$, or exhibit a cut with fewer than $2p$ internal pairs. Every successful greedy cover is also checked on the actual surviving triples with the strict budget, including $M$.
4. Branch on taking or omitting a triple, propagating exchange conflicts. An unfinished trial at exchange depth two or three restarts at the next depth. At depth four, even when no further conflict suggests a choice, check whether required triples contain a packing of size $p+1$ by direct recursion. If they do, this branch is impossible. Otherwise split on any undecided triple. A fully decided leaf without a proof, or any unresolved class, fails the run. There is no final visit limit.

Run from the repository root with Python 3.10+ and a C++20 compiler named `c++`.

```sh
python3 -IBS neutral/strict.py --jobs 2 --controls
```

The controls delete a class or replace one by a duplicate in each catalogue. Add `--ubsan` to check for undefined behaviour. The [workflow](../.github/workflows/neutral.yml) compares output with [counts.txt](counts.txt). This supplement is a written argument with a finite C++ calculation. The calculation has no Lean certificate. Javi Lopez directed the work. OpenAI Codex (Astra) produced this argument and implementation.
