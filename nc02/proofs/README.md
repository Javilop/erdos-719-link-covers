# A checked contradiction for LowNine 21786

This is a supplement by Javi Lopez and Astra (OpenAI Codex) to the [referee's computation](../README.md). It leaves every frozen verdict unchanged. [Public replay](../../.github/workflows/nc02-contradiction.yml).

The row at zero-based index 21786 of the low9 list is

```text
12 T???????????w?e?GoCB?GE?PC?W_?CW@G_?
```

With a and b denoting 10 and 11, this means the nine triples

```text
012 034 156 078 29a 37b 459 6ab 148
```

These rows cannot be the chosen maximum spanning packing of a minimal counterexample under the [row-graph priority rule](../../short/priority/README.md). This conditional exclusion is the entire claim for this case.

## How to check it

Use Python 3.12, a C++20 compiler and CaDiCaL 2.1.3 on PATH. The workflow pins all source archives. Prepare the five lists as in [the parent directory](../README.md), then run

```sh
python3 -IBS -u nc02/proofs/replay.py "$work/lists" low9:21786
```

The [driver](replay.py) checks the list digest, decodes the incidence graph and calls the existing clause producer with its preliminary pruning disabled. The audit below needs only the given rows and the emitted integer clauses. The producer and SAT search may omit useful clauses. Dropping clauses only weakens the premises.

* [semantic.py](semantic.py) reconstructs the variables from the rows and checks every premise. It imports neither the producer nor a SAT solver.
* [small.py](small.py) checks the elementary support bounds on all graphs of order at most six with minimum degree at least two.
* [rup.cpp](../../src/rup.cpp) accepts a derivation only after checking every addition by reverse unit propagation, ending at the empty clause. It never uses the solver's verdict alone. A false row clause and an unsupported empty clause must both fail their checks.

The original run has 183 triple variables and 66 pair variables, 74,937 clauses, and 532,840 checked RUP additions. The solver's search and trace lengths can vary. The formula SHA-256 was `4192a8c87f8decadc0b93266ec0bdf7e22970c3f14eb9a8f348423c00fe972c4`.

## Clause semantics

Use the [priority rule](../../short/priority/README.md) only to exclude a packing as the chosen one. A triple touching no row would extend the packing. For the other triples, discard strict singleton improvements, order the remaining triples by increasing bit mask, and force the nine rows. If two to four non-rows are pairwise disjoint in pairs, exchange all the rows they touch for them. The 474 binary, 3,712 ternary and 27,535 quaternary negative clauses each give a larger packing, a disconnected maximum, or a spanning maximum with a strictly smaller score. A tie gives no improvement. The audit recomputes the score using integer matrix powers.

The other 43,216 clauses use active pairs, row units and elementary link consequences. Pair variables follow the triple variables, in order of first occurrence among the three lexicographic pairs of each triple. Each is equivalent to the disjunction of its triples.

In the link of a point, a matching of size k > 0 cannot admit a cover by k vertices of the other edges incident to matched endpoints. Otherwise pay for the k matched pairs and the k pairs from the centre to these covering vertices. All triples sharing a pair with a matched triple are then covered. The remaining triples have packing number at most p − k, contradicting minimality. Here p is the packing number of the full family.

1. An active vertex of degree one gives such a reduction with k = 1 by using the opposite endpoint. Thus each active pair has at least two tips. For a link edge, the union of possible exterior neighbours of its endpoints has at least two points by the same reduction.
2. On the active support the link has order at least five. At orders five and six a vertex misses at most one other vertex. The exhaustive test leaves respectively 26 and 76 labelled graphs, all cliques minus matchings. The clauses at these two orders include guards specifying the actual support.
3. Two active vertices cannot both become isolated on deleting two others. Otherwise minimum degree two forces both to be joined to both deleted vertices. Match them to different deleted vertices and use the latter as the cover.
4. For disjoint link edges ab and cd some other edge through a or b must avoid c and d. Otherwise c and d cover every other contact with the matching.

The finite computation uses only these necessary conditions. It does not depend on complete enumeration of all conflicts, on an implementation of the earlier branching search, or on treating any timed-out class as excluded.
