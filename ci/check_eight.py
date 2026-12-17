#!/usr/bin/env python3
"""Check the packing-eight extension and five deliberate corruptions."""
import hashlib
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
JOBS = int(os.getenv("JOBS", "4"))
CXX = shlex.split(os.getenv("CXX", "c++"))
FLAGS = shlex.split(os.getenv("CXXFLAGS", "-O3"))
if sys.platform == "darwin" and "CXXFLAGS" not in os.environ:
    sdk = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
    FLAGS += ["-isystem", str(Path(sdk) / "usr/include/c++/v1")]


def require(ok, text):
    if not ok:
        raise RuntimeError(text)


def run(w):
    require(1 <= JOBS <= 64, "invalid JOBS")

    def build(src, binary):
        subprocess.run(CXX + FLAGS + ["-std=c++20", "-pthread", "-UNDEBUG",
                                      src, "-o", w / binary], cwd=w, check=True)

    def launch(binary, arg, reject=None):
        proc = subprocess.run([w / binary, str(arg)], cwd=w, text=True,
                              capture_output=True, timeout=1800)
        if reject:
            require(proc.returncode == 1 and reject in proc.stderr,
                    f"failed negative control {binary}: {proc.stderr[:500]}")
        else:
            require(proc.returncode == 0,
                    f"{binary} failed: {proc.stdout[-700:]} {proc.stderr[:500]}")
            print(proc.stdout, end="", flush=True)
        return proc.stdout.splitlines()

    src = ROOT / "src/eight.cpp"
    build(src, "eight")
    build(ROOT / "src/classes.cpp", "classes")
    report = launch("eight", JOBS)
    require(report[-1] == "Eliminated 14458 packings on 11 through 17 points.",
            "incomplete search")
    totals = [1644, 3447, 4072, 3048, 1570, 551, 126]
    by_n = [line.split() for line in report if line.startswith("n ")]
    require(len(by_n) == 7, "unexpected number of orders")
    for n, (line, total) in enumerate(zip(by_n, totals), 11):
        require(line[:6] == ["n", str(n), "total", str(total), "by", "stage"]
                and sum(map(int, line[6:9])) == total,
                f"wrong stage totals at n={n}")

    table = w / "classes8.txt"
    require(launch("classes", table)[-1] == "Every class represented exactly once.",
            "missing independent check")
    print("classes8.txt sha256", hashlib.sha256(table.read_bytes()).hexdigest())
    lines = table.read_text(encoding="ascii").splitlines()
    require(len(lines) == 14843, "incomplete table")
    for label, change in (
        ("deleted", lines[:-1]),
        ("repeated", lines[:1] + lines[:-1]),
        ("bad-row", ["1 " + lines[0].split(" ", 1)[1]] + lines[1:]),
        ("extra", lines + lines[-1:]),
    ):
        altered = w / (label + ".txt")
        altered.write_text("\n".join(change) + "\n", encoding="ascii")
        launch("classes", altered, "replay rejected")
        print(label, "rejected")

    # Leave the preliminary searches intact. Interrupt only the final pass
    # on its first recursive node. The unresolved classes must be reported.
    code = src.read_text(encoding="utf-8")
    old = "const int budget = maximum == 2 ? 5000 : (maximum == 3 ? 40000 : 0);"
    require(code.count(old) == 1, "budget line changed")
    broken = w / "shortened.cpp"
    broken.write_text(code.replace(old, old.replace("40000 : 0", "40000 : 1")), encoding="utf-8")
    build(broken, "shortened")
    launch("shortened", JOBS, "cannot eliminate class ")
    print("Premature termination rejected. All five negative controls passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        run(Path(work))
