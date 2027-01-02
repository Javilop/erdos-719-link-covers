# A faster exclusion test for NineCheck

The four inputs to [ShortChain.lean](../ShortChain.lean) concern a minimal counterexample $F$ to $\tau_2(F)\le 2\nu_2(F)$ for triples. The test below searches for **one well-chosen packing per hypothetical family**. An exclusion for a row pattern says that it cannot be this chosen packing. Other maximum packings with that pattern may exist in families satisfying the bound.

The mathematical specification comes first so that a referee can implement it independently. The [replay](#replay) reuses the previously published search and proof reader. This is a finite computer check of the hypotheses of a Lean implication.

## Order maximum packings by a small graph

Write $p=\nu_2(F)$, $n=|\bigcup F|$. Rows of a packing have disjoint sets of pairs. Two triples *touch* when they share a pair. The row graph joins intersecting rows, even if they share only one point.

Every maximum packing is connected in this graph. Indeed each triple touches a row, and all rows touched by one triple are in one component. The triples assigned to one component have packing number at most its row count since they are disjoint in pairs from the rows in the other components. If there are several components, minimality gives the bound on each proper subfamily and their covers combine. See [Failure.bridge](../../formal/ConnectedRows.lean) and [the spanning lemma](../../formal/Support.lean).

A spanning maximum exists in each of the four hypotheses. Pick one with the following minimum lexicographic score. Let $A$ be the adjacency matrix of its row graph, $e$ its edge count, $t_i=3+\deg(i)$ and $a=At$. Use

$$
(e,-t^Tt,-t^Ta,-a^Ta,-\operatorname{tr}A^3,-\operatorname{tr}A^4,
-\operatorname{tr}A^5,-\operatorname{tr}A^6).
$$

All entries are invariant under permuting the points and rows. Ties are allowed. The secondary terms help with nearly regular graphs. Only strict improvements matter. No canonical labeling is needed **inside the search**.

## Generate conflicts before asking for a family

A non-row triple is any triple outside the packing. For a non-row triple $T$, write $H(T)$ for the mask of rows touched by $T$. Drop $T$ if its mask is empty. Force the rows. For $1\le k\le4$, consider any $k$ non-rows which are disjoint in pairs. Put $H=\bigcup H(T)$ over the chosen triples.

* If $|H|<k$, forbid taking all $k$. Replacing those rows would give a larger packing.
* If $|H|=k$, replace the rows of $H$ by the new triples. Forbid the choice when this packing is disconnected, or when it still spans all $n$ points and strictly improves the score.
* A score improvement **losing points** gives no exclusion. A tie alone gives no exclusion either.

Each conflict is a single all-negative clause. While listing a fixed size $k$, skip extensions as soon as the mask has more than $k$ set bits or a smaller conflict is contained. At a search node track mandatory and possible triples. Taking a triple shortens every live conflict containing it. Deleting the triple satisfies those conflicts. A live one-element conflict removes its last option.

## Cheap tests before branching

1. A used pair needs two tips. For a triple $abc$ the possible tips outside it for $ab$ and $ac$ together must include at least two points. Otherwise $bc$ and the pair from $a$ to the sole outside tip cover every triple touching $abc$. Apply this to all three choices of centre. When a mandatory pair has only two available triples, force both.
2. At each point use the link graph on the active neighbours. It has no matching $J$ of $h>0$ edges and at most $h$ vertices meeting all other edges incident to matched endpoints. Such a reduction pays the matching pairs and the pairs from the centre to those vertices. They cover every triple touching the $h$ packed triples. By minimality the remaining triples cost at most $2(p-h)$, a contradiction.
3. For each possible link support containing the mandatory neighbours, restrict the upper graph to that support. Use the table below and the small-component test. Keep the union of supports that pass. Remove impossible triples and iterate. Checking fewer of these conditions is safe if unresolved branches are retained.
4. Any $2p$ pairs covering the **possible** triples exclude the entire branch. In particular all internal active pairs of any bipartition give a cover. With $b$ possible pairs a uniform balanced cut has expected cost $b\lfloor (n-1)/2\rfloor/(n-\mathbf{1}_{2\mid n})$. Strictly below $2p+1$ suffices by integrality. Greedy covers can also be verified directly against the possible triples.

The link bounds from [Section 2](../../nine.pdf) used for a support of size $q$ are

| $q$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | $\ge 12$ |
|---|---|---|---|---|---|---|---|---|
| Minimum degree at least | 3 | 4 | 2 | 2 | 2 | 2 | 2 | 2 |
| Edges at least | 8 | 12 | 12 | 15 | 14 | 15 | 16 | $q$ |

An edge at a leaf gives a reduction, so the minimum degree is at least two. To reproduce the finite table, enumerate simple graphs of minimum degree two up to isomorphism. Use every graph on 3 through 6 vertices and, on 7 through 11, only those below the stated edge bound. Test every matching by removing its edges and branching on both endpoints of an uncovered remaining contact. There are 51,409 graphs. The only survivors are three on five and four on six vertices, all cliques minus matchings.

After deleting nonempty $X$ from an irreducible link, fewer than $|X|$ components have size one or two, by the Hall argument in [Section 3](../../paper.pdf). A failure on the upper graph rules out that support. Removing further edges on the same vertex set cannot reduce the number of such components.

## Splitting and final checks

Split first on triples involved in many binary conflicts. Try inclusion and exclusion unless propagation forces the decision. For $k=2,3$ the replay stops after 300 and 1,200 search entries respectively, using 6,000 at the second stage for $n\ge13$. Each inconclusive stage restarts from the root. For $n\le12$ the final direct stage uses $k=4$ without a visit cap.

For $n\ge13$ the fallback starts again at the root and gives the negative clauses through depth three, then four if needed, to a SAT solver. Use a Boolean for each triple and for each active pair, equivalent to the disjunction of its triples. Include the tip conditions and the following necessary clauses.

* Require at least five neighbours. For exact support size five or six, require each neighbour to lack at most one other neighbour within that link.
* Two active vertices of a link cannot both be isolated by deleting two others.
* If $abc$ and $ade$ occur on five points, some further triple through $ad$ or $ae$ must avoid $b,c$. Otherwise the link at $a$ has the matching $bc,de$ with covering vertices $b,c$.

Only a checked derivation of the empty clause counts in this fallback. A time limit, an incomplete record, a solver model, or a call to export a case never counts as a proof.

## Local results

The direct searches reached the following counts. RUP3 and RUP4 count checked contradictions using the indicated maximum exchange size. All columns are disjoint.

| Input | Direct 2 | Direct 3 | Direct 4 | RUP3 | RUP4 | Unresolved |
|---|---:|---:|---:|---:|---:|---:|
| BaseCases | 2,091 | 36 | 30 | 0 | 0 | 0 |
| RemainingEight | 14,126 | 273 | 42 | 17 | 0 | 0 |
| LowNine | 25,729 | 948 | 902 | 0 | 0 | 0 |
| HighNine | 156,558 | 3,141 | 0 | 699 | 30 | 0 |

On a local Apple Silicon run the four direct batches used about 2,513 CPU seconds in total. The 746 SAT checks were separate and overlapped those batches. These times describe this implementation only. The original catalogue order and per-stage totals change because the score and the enumerator change.

## Replay

The incidence graph has $n$ point vertices first and $p$ triple vertices last. Run nauty 2.9.3 with `genbg -qc -Z1 -d1:3 -D$p:3 "$n" "$p" "$((3*p)):$((3*p))"`. The two sides have positive degrees, each triple has degree three, and two triples have at most one common point. Connectedness gives $n\le 2p+1$. Two triples already need at least five points. The resulting catalogue is checked by digest and by the four range sizes.

| Lean input | Range | Classes |
|---|---|---:|
| BaseCases | $3\le p\le7$ and $p=8$, $n\le10$ for the latter | 2,157 |
| RemainingEight | $p=8$, $11\le n\le17$ | 14,458 |
| LowNine | $p=9$, $9\le n\le12$ | 27,579 |
| HighNine | $p=9$, $13\le n\le19$ | 160,428 |

Use Python 3.10+, C++20, nauty 2.9.3 (`genbg` and `geng`) and CaDiCaL 2.1.2 on PATH. From the repository root, with a new ledger name, run

```bash
python3 -IBS short/priority/driver.py --controls
python3 -IBS short/priority/driver.py --ledger ledger.txt
```

For one range add `--range base`, `--range eight`, `--range low-nine` or `--range high-nine`. The [public workflow](../../.github/workflows/priority.yml) uses [three disjoint shards](check.sh). The `--audit` option only checks ledger coverage. It cannot certify the eliminations by itself.

The [driver](driver.py) uses the fixed [direct search](../../src/nine.cpp) with the new [priority](priority.inc) and a variable row count. The [encoding](../../ci/certify.py) checks the number of mandatory rows against the actual row count. [RUP checking](../../src/rup.cpp) is unchanged. The control builds disable cover tests on two examples, the complete triple family on six points and triangles of the nine-vertex complete graph minus four disjoint edges. Both packing patterns survive without the cover tests and are rejected by the ordinary code. There are also seven damaged-ledger checks.

Javi Lopez coordinated this supplement with OpenAI Codex. It checks the existing finite premises and makes no additional claim about the full Erdős problem.
