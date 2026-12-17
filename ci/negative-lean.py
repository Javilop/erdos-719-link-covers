"""Eighteen independent changes to the restricted statements, in one Lean process.

First compile the unaltered copies as a control. Each negative copy has a
fresh declaration name and refers only to the original compiled project.
Require at least one elaboration error inside every modified proof body.
"""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

formal = Path(__file__).resolve().parents[1] / "formal"
source = (formal / "Bridge.lean").read_text()
cases = [
    ("second supplement global packing", "with_nineteen", "M.card ≤ 19", "M.card ≤ 20"),
    ("second supplement local packing", "with_local_nineteen", "Mixed r 19 11", "Mixed r 20 11"),
    ("second supplement local order", "with_local_nineteen", "Mixed r 19 11", "Mixed r 19 12"),
    ("nine-triple input", "with_nineteen", "nine : NineCheck", "nine : True"),
    ("graph input", "with_nineteen", "graph : LinkGraphCheck", "graph : True"),
    ("cut input", "with_nineteen", "cut : CutGraphCheck", "cut : True"),
    ("supplement global packing", "with_sixteen", "M.card ≤ 16", "M.card ≤ 17"),
    ("supplement local packing", "with_local_sixteen", "Mixed r 16 11", "Mixed r 17 11"),
    ("supplement local order", "with_local_sixteen", "Mixed r 16 11", "Mixed r 16 12"),
    ("eight-triple input", "with_sixteen", "eight : EightCheck", "eight : True"),
    ("order", "on_eight_extra", "n ≤ r+8", "n ≤ r+9"),
    ("rank", "on_eight_extra", "3 ≤ r", "2 ≤ r"),
    ("global packing", "with_fourteen", "M.card ≤ 14", "M.card ≤ 15"),
    ("strict inequality", "with_fourteen", "D.card ≤", "D.card <"),
    ("local packing", "with_local_condition", "Mixed r 14 11", "Mixed r 15 11"),
    ("local support", "with_local_condition", "Mixed r 14 11", "Mixed r 14 12"),
    ("ten-point input", "on_eight_extra", "ten : TenCheck", "ten : True"),
    ("seven-triple input", "with_fourteen", "seven : SevenCheck", "seven : True"),
]


def run(path, change):
    text = "import Bridge\nset_option autoImplicit false\nopen Finset Sauer.Small\nnamespace Sauer.Links\n"
    regions = []
    for i, (label, name, old, new) in enumerate(cases):
        block = source.split("theorem " + name + " ", 1)[1].split("\n\n", 1)[0]
        if block.count(old) != 1:
            raise ValueError(f"{label} changed upstream")
        body = block.replace(old, new) if change else block
        text += f"\ntheorem control_{i} " + body + "\n"
        regions.append((label, text.count("\n") - body.split(":= by\n", 1)[1].count("\n"), text.count("\n")))
    path.write_text(text + "\nend Sauer.Links\n")
    cmd = ["lake", "env", "lean", str(path.relative_to(formal))]
    result = sp.run(cmd, cwd=formal, text=True, capture_output=True)
    log = result.stdout + result.stderr
    if not change:
        if result.returncode:
            raise RuntimeError(log)
        print(f"Accepted {len(regions)} unchanged copies.", flush=True)
        return
    if (result.returncode != 1 or any(term in log.lower() for term in
            ["unknown module", "unknown identifier", "unexpected token", "unexpected end",
             "invalid field", "maximum recursion", "maximum number of heartbeats", "out of memory"])):
        raise RuntimeError(log)
    errors = [int(x) for x in re.findall(r"Negative.lean:(\d+):\d+: error", log)]
    for label, first, last in regions:
        if not any(first <= x <= last for x in errors):
            raise RuntimeError(f"No proof error for {label}.\n{log}")
        print(f"Rejected edit to {label} as expected.", flush=True)
    if any(not any(first <= x <= last for _, first, last in regions) for x in errors):
        raise RuntimeError(log)


with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Negative.lean"
    run(file, False)
    run(file, True)
