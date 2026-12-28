# One exchange calculation for the small packing cases

This supplement to [xhqdnr](https://erdosproblemaday.com/submission/xhqdnr) replaces two checks in one route to the results of the [three](../paper.pdf) [linked](../eight.pdf) [papers](../nine.pdf). It gives a shorter independent way to handle the small packing numbers with the existing exchange search. It does not claim a new bound in the Erdős problem.

## Reading order

Write $p$ for the maximum number of triples with pairwise disjoint sets of pairs and $n$ for the size of the union. We seek a cover of the family by at most $2p$ pairs. If there is a counterexample with $p\le9$, choose one with the fewest triples. Every proper subfamily then satisfies the bound. The [Lean reduction](ShortChain.lean) works on a fixed set of 19 points, using [finite_triples](../formal/Fourteen.lean) for the transfer to arbitrary finite supports. It divides the exclusion of such minimal failures into the following disjoint ranges.

| Packing size | Support | Step |
| --- | --- | --- |
| 0–2 | $n\le 2p+1$ | Direct argument in Lean |
| 3–7 | $n\le 2p+1$ | New calculation, 1,772 classes |
| 8 | $n\le 10$ | New calculation, 385 classes |
| 8 | 11–17 | Original [eight-row check](../ci/check_eight.py), 14,458 classes |
| 9 | 9–12 | Original [low group](../NINE-REPLAY.md), 27,579 classes |
| 9 | 13–19 | Original [high group](../NINE-REPLAY.md), 160,428 classes |

For nine rows there is no packing on fewer than nine points. Eight points have 28 pairs but at most three rows through each point, allowing at most eight rows. The Lean premise for the low group includes the vacuous smaller orders.

**Why this order works.** The calculations at eight and nine only need the local minimality facts used in the exchanges. The earlier theorem through seven and the ordinary bound through eight on ten points were invoked to restrict the ranges of the searches. Here the missing ranges are checked by the new calculation itself, with no appeal to the ten-point program or the seven-row levels. In particular we do not first assume a ten-point bound to establish the ordinary nine-row bound.

Once the ordinary result through nine holds, [nine_pays_ten](../formal/Bisect.lean) gives the ten-point deletion conclusion. For $p\le9$ the ordinary cover already suffices. For $p\ge10$, two parts of size at most five give at most twenty internal pairs. Either way a cover still works after removing a maximum packing. The seven- and eight-row implications just restrict the packing size after [nine_transfer](../formal/Nine.lean). The declaration `Sauer.Links.Short.all_four` proves all four implications in this order.

The four resulting inputs are `TenCheck`, `SevenCheck`, `EightCheck` and `NineCheck`. The two additional graph checks for the four-set results are unchanged. The new route avoids rerunning `audita10.py` and the level-table replay for this purpose. It leaves intact the separate claims of those programs. In particular the low group at nine is still a required input, as are the graph bounds actually used in the original large searches.

## Why the same search applies at small sizes

A maximum packing spans the entire union if chosen with largest support, by [spanning](../formal/Support.lean) applied to a minimal failure. Every maximum packing is connected under intersection. Otherwise each triple shares a pair with a row by maximality, and the rows touched by one triple all belong to a single component since two pairs of a triple meet. The component supports are disjoint, so the assigned families admit covers by minimality and their packing numbers sum to at most $p$. Their covers would suffice. Consequently $n\le 2p+1$, starting with three points and adding at most two at a time. At $p=0$ the family is empty.

For $p\le 2$, a partition into parts of sizes at most $p$ and $p+1$ has at most $p^2\le2p$ internal pairs. Every triple contains one of them. This is `at_most_two` in the Lean file.

For $3\le p\le8$ choose a spanning maximum packing, minimizing first the number of intersecting row pairs and then the canonical code of [Section 2](../eight.tex). In the new calculation the following instructions do not depend on $p=8$.

1. Generate connected packings by adding triples in a connected order. Each new row meets an old one and repeats no pair. A leaf order of a spanning tree gives such an order in reverse. Keep one representative under simultaneous point and row relabelling. The two programs check the catalogue using different canonical labels.
2. Keep the chosen rows mandatory. Every other possible triple must touch the packing. A pair-disjoint collection of alternatives touching fewer rows than its size increases the packing. At equality it gives a new maximum. Reject it if disconnected, or if spanning and of strictly smaller priority. These are the only exchange reasons. Missing a test can leave an unresolved case but cannot certify one.
3. Enforce the local link and tip tests below, maintaining a superset of every surviving family. A discarded mandatory triple rules out that branch. Split on the presence or absence of alternatives and propagate the forbidden exchanges. The recursion at every split considers both branches unless one already contradicts a necessary condition or admits the required cover.
4. A cut with at most $2p$ internal pairs in the remaining shadow covers every remaining triple. For a uniformly random balanced cut the internal probability of a pair is $\lfloor(n-1)/2\rfloor/(n-\mathbf{1}_{2\mid n})$. Thus expected cost strictly below $2p+1$ suffices by integrality. Greedy covers are checked by actual inclusion against the surviving list.
5. The first two searches can stop after 5,000 or 40,000 calls. Each such stop leads to a fresh search at the next depth. The last depth has no call limit. A surviving case makes the program fail.

### Link checks with no numerical table

Use the elementary reductions in [Section 3](../paper.tex). In a minimal failure no matching of $t>0$ edges in a link can have all other edges incident to its endpoints covered by $t$ vertices. Otherwise pay for the $t$ matching edges and the pairs joining the centre to the covering vertices. All triples touching the corresponding $t$ rows are covered. Any packing in the residual family extends by those rows, giving the contradiction by minimality.

It follows that each link on its active vertices has minimum degree at least two. An edge at a leaf would give the forbidden matching. Each link has order at least five. On three vertices a triangle is reducible by taking one edge and covering the other two by their common vertex. On four vertices minimum degree two gives a perfect matching, and the other edges lie in a four-cycle covered by two vertices. Thus a link of order $q$ needs at least $q$ edges. In particular it needs at least five. For two pairs of a triangle the possible outside completions must together contain at least two distinct points, since otherwise two pairs cover all contacts of this one triangle.

The possible support of the actual link must include mandatory neighbours. The program also uses the small-component test of Section 3 on some subsets. If deleting a nonempty vertex set leaves at least as many components of order one or two as vertices deleted, the graph cannot contain a spanning irreducible link. Removing more edges on this same support cannot decrease that count. These arguments justify the filters in the new calculation without the stronger numerical table in Section 3 of the eight-row paper.

## Reproduction

Run from the root with Python 3.10+ and a C++20 compiler named `c++`.

```sh
python3 -IBS short/base.py --jobs 2 --controls
```

[base.py](base.py) verifies the two pinned source digests, changes the row parameter and the selected orders, and replaces the stronger link filters by the elementary ones above. It compiles into temporary directories with C++ assertions enabled. [classes.cpp](../src/classes.cpp) independently rebuilds each complete catalogue, including the orders not selected for elimination at eight. It erases a generated class for each representative in the first catalogue, detects repetition and checks exhaustion. The controls remove one class or duplicate one in each of the six catalogues. The optional `--ubsan` enables undefined-behaviour checks.

See [counts.txt](counts.txt) for the stage totals. The eight-row catalogue splits as $1+30+354+14458=14843$. The three smaller orders are exactly those omitted in the older eight-row run. The two catalogues check coverage of the inputs, while the actual eliminations use [one exchange implementation](../src/eight.cpp).

[The workflow](../.github/workflows/short.yml) builds the original Lean modules, repeats the original eighteen negative controls and checks three new axiom reports. Six further controls leave a gap in the case split. Each must fail within the proof of `ordinary`. The final kernel replay is for the new implication. No numerical search is being passed off as a Lean proof.

Javi Lopez coordinated this supplement with OpenAI Codex.
