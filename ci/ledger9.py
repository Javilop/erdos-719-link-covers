"""Check coverage in local or downloaded nine-row ledgers, without running a solver.

The commit check for downloaded files compares the archived revision.txt
labels with a separately supplied full commit ID. A ledger is an accounting
record only. Replaying a proof requires check_nine.py --group low and high.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re


# From the catalogue with SHA-256 ea374d26... fixed in check_nine.py.
# One byte per class, in catalogue order. See NINE-REPLAY.md.
SUPPORT = "70f0231f03a7a65378c439476f2cb39fce8d67e7294a2ae17b338ceb5d8308fd"


def check(ok, *info):
    if not ok:
        raise RuntimeError(info)


def inputs(args):
    if args.local:
        low, high = map(Path, args.local)
        yield low, "low", 0, 1
        yield high, "high", 0, 1
        return
    directory, commit = args.artifacts
    check(re.fullmatch("[0-9a-f]{40}", commit), "expected a full commit ID")
    for group, parts in (("data", 1), ("low", 6), ("high", 4)):
        for part in range(parts):
            base = Path(directory) / f"nine-{group}-{part}"
            label = (base / "revision.txt").read_text(encoding="ascii").strip()
            check(label == commit, "revision mismatch", base)
            if group != "data":
                yield base / f"rows-{group}-{part}.txt", group, part, parts


def verify(files):
    sizes = bytearray(188007)
    counts = Counter()
    records = [None]*len(sizes)
    for path, group, part, parts in files:
        with path.open(encoding="ascii") as rows:
            for line in rows:
                i, n, stage, calls = map(int, line.split())
                check(0 <= i < len(sizes) and not sizes[i], "index", i)
                check(i % parts == part and calls >= 0, "shard or calls", path, i)
                if group == "low":
                    check(9 <= n <= 12 and stage in (2, 3, 4), "low", i)
                else:
                    check(13 <= n <= 19 and stage in (2, 3, 13, 14), "high", i)
                sizes[i] = n
                counts[stage] += 1
                records[i] = f"{i} {n} {stage} {calls}\n".encode("ascii")
    check(all(sizes), "incomplete ledger")
    check(sha256(sizes).hexdigest() == SUPPORT, "support mismatch")
    print("All 188007 indices accounted for with the expected support sizes.")
    print("Direct:", sum(counts[d] for d in (2, 3, 4)),
          "RUP3:", counts[13], "RUP4:", counts[14])
    for group in ("low", "high"):
        digest = sha256()
        for n, line in zip(sizes, records):
            if (n <= 12) == (group == "low"):
                digest.update(line)
        print(group, "normalised SHA-256", digest.hexdigest())
    print("This checks ledger coverage only. No branch or proof has been rerun.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--local", nargs=2, metavar=("LOW", "HIGH"))
    source.add_argument("--artifacts", nargs=2, metavar=("DIR", "COMMIT"))
    verify(inputs(parser.parse_args()))
