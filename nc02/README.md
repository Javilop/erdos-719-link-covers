# Independent replay of the finite premises

The [Erdős Problem a Day referee](https://erdosproblemaday.com/submission/u3qaa6) wrote the NC02 checker independently from the definitions and the [priority rule](../short/priority/README.md) at [de343b9](https://github.com/Javilop/erdos-719-link-covers/tree/de343b94783dc26a30e8927d79fdc376d4bdcfd8). The ten files in [frozen](frozen/) are reproduced unchanged with the referee's permission. They remain the referee's work. The repository's MIT licence applies to our wrapper, and we grant no licence on the referee's behalf. SHA-256 of the referee's original compressed archive, before extraction, is `1be95240c5c1202ed8f92765fabf4c686e39465deccfd54435711229e9f2a53d`.

Javi Lopez is providing the compute and the raw records. Astra (OpenAI Codex) prepared the [workflow](../.github/workflows/nc02.yml) and [coverage check](check.py). A green job means that a batch ran and passed its integrity checks. Only an **EXCL** line counts as an exclusion. **UNRES** and **SURV** lines must be reviewed separately. The referee will check the records and recompute a sample.

[Independent clause and proof checks for LowNine 21786](proofs/README.md) are reported separately from the referee’s raw outcomes.

## Running the jobs

Use Linux with Python 3.12 x86-64, GNU core utilities, the three [pinned wheels](requirements.txt) and nauty 2.9.3 with genbg available as nauty-genbg. Run in a clean checkout. The workflow launches job 0 with `pilot` and jobs 1–23 with `remaining`. Each runs at most four separate chunks concurrently. The five congruence moduli are 1, 1, 4, 40 and 48 for base37, base8, rem8, low9 and high9, respectively. All class numbers start at zero.

```sh
sha256sum --strict -c SHA256SUMS
work=$(mktemp -d)
cp nc02/frozen/* "$work/"
bash "$work/gencat.sh"
python3 -IBS nc02/check.py prepare "$work"
python3 -IBS nc02/check.py run "$work" 0
```

The generator discards empty files. The wrapper builds the lists from the 48 nonempty files in numeric order before calling the unmodified chunk script. The SHA-256 digests must match all 48 catalogue files and all five lists. The obsolete absolute import directory in nc3.py must be absent. The driver starts each chunk in a clean environment with the referee's default 600-second cap per class. It checks row order, support sizes, program and list hashes, verdict digests and line counts.

To check all results together, place the 94 original headers and 94 raw logs in a single directory, without changing line endings or trailing spaces. With the lists generated above run

```sh
python3 -IBS nc02/check.py verify "$work/lists" /path/to/records
```

The verifier reports all 204,622 outcomes and prints a separate list of every class still requiring a decision.
