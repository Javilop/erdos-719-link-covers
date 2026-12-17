#!/usr/bin/env python3
"""Regenerate and check the nine-row extension, locally or in independent shards."""

import argparse
import collections
import hashlib
import os
from pathlib import Path
import shlex
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
JOBS = int(os.getenv("JOBS", "4"))
CXX = shlex.split(os.getenv("CXX", "c++"))
FLAGS = shlex.split(os.getenv("CXXFLAGS", "-O3"))
if sys.platform == "darwin" and "CXXFLAGS" not in os.environ:
    sdk = sp.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
    FLAGS.extend(["-isystem", str(Path(sdk) / "usr/include/c++/v1")])

CATALOG = "ea374d264ac39f9ac623d431749e5c02d361c091dd75bee7dd3797e59ca73546"
COUNTS = [12, 448, 5293, 21826, 43339, 49857, 37530, 19744, 7555, 2048, 355]


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def build(w, name):
    sp.run(
        [
            *CXX,
            *FLAGS,
            "-std=c++20",
            "-pthread",
            "-UNDEBUG",
            ROOT / "src" / (name + ".cpp"),
            "-o",
            w / name,
        ],
        cwd=w,
        check=True,
    )


def launch(w, name, *args):
    sp.run([w / name, *map(str, args)], cwd=w, check=True)


def rows(w):
    f = w / "classes9.txt"
    require(hashlib.sha256(f.read_bytes()).hexdigest() == CATALOG, "unexpected class list")
    result = []
    with f.open() as stream:
        for line in stream:
            mask = 0
            for b in line.split():
                mask |= int(b)
            result.append(mask.bit_count())
    require(
        len(result) == 188007 and [result.count(n) for n in range(9, 20)] == COUNTS,
        "class count mismatch",
    )
    return result


def graphs(w):
    launch(w, "graphs9", 0)
    geng = os.environ.get("GENG") or shutil.which("nauty-geng") or shutil.which("geng")
    require(geng, "nauty geng not found")
    for n, opt, bounds in [(10, "-d2", "10:14"), (11, "-d2", "11:15"), (12, "-D6", "16:16")]:
        with sp.Popen([geng, "-q", opt, str(n), bounds], stdout=sp.PIPE, cwd=w) as gen:
            sp.run([w / "graphs9", str(n)], cwd=w, stdin=gen.stdout, check=True)
            require(gen.wait() == 0, "graph generator failed")


def controls(w):
    # Three alterations of the RUP trace, one of its input, two of the catalogue.
    base = "p cnf 2 3\n1 0\n-1 2 0\n-2 0\n"
    proof = "4 2 0 1 2 0\n5 0 4 3 0\n"

    def attempt(f, t):
        (w / "test.cnf").write_text(f)
        (w / "test.lrat").write_text(t)
        return sp.run([w / "rup", "test.cnf", "test.lrat"], capture_output=True, cwd=w).returncode

    require(attempt(base, proof) == 0, "positive control failed")
    for f, t in [
        (base, proof.splitlines()[0] + "\n"),
        (base, proof.replace("0 1 2", "0 2")),
        (base, proof.replace("0 4 3", "0 5 3")),
        (base.replace("-2 0", "2 0"), proof),
    ]:
        require(attempt(f, t) == 1, "invalid trace accepted")
    raw = (w / "classes9.txt").read_bytes()
    a, b, c = raw.split(b"\n", 2)
    for s in (a + b"\n" + a + b"\n" + c, b + b"\n" + c):
        (w / "bad.txt").write_bytes(s)
        p = sp.run([w / "classes9", "bad.txt"], cwd=w, capture_output=True)
        require(p.returncode == 1 and b"replay rejected" in p.stderr, "bad catalogue accepted")
    print("Six negative controls rejected.", flush=True)


def combine(w, sizes, lo, hi, part, parts):
    want = {i for i in range(part, len(sizes), parts) if lo <= sizes[i] <= hi}
    sat = {}
    with (w / "verified.txt").open() as f:
        for line in f:
            i, depth = map(int, line.split())
            require(i not in sat and depth in (3, 4), "invalid SAT record")
            sat[i] = depth
    records = []
    with (w / "ledger.txt").open() as f:
        for line in f:
            i, n, d, calls = map(int, line.split())
            require(
                i in want and n == sizes[i] and 2 <= d <= 5 and calls >= 0,
                "wrong or repeated class",
            )
            want.remove(i)
            if d == 5:
                require(n >= 13 and i in sat, "unverified SAT result")
                d = sat.pop(i) + 10
            records.append((i, n, d, calls))
    require(not want and not sat, "incomplete ledger")
    return records


def report(records, total=False):
    a = collections.Counter()
    seen = set()
    for i, n, d, c in records:
        require(i not in seen and 0 <= i < 188007 and 9 <= n <= 19 and c >= 0, "invalid ledger")
        require(
            d in (2, 3, 4, 13, 14) and ((n >= 13) if d > 10 else d < 4 or n <= 12), "invalid stage"
        )
        seen.add(i)
        a[n, d] += 1
    print("support    D2    D3    D4   RUP3  RUP4   total")
    for n in range(9, 20):
        row = [a[n, j] for j in (2, 3, 4, 13, 14)]
        if sum(row):
            print("%7d" % n, *(f"{x:5}" for x in row), f"{sum(row):7}")
        if total:
            require(sum(row) == COUNTS[n - 9], "incorrect support totals")
    if total:
        require(len(seen) == 188007, "missing indices")
    print("All", len(seen), "classes in this run eliminated.", flush=True)


def run(w, a):
    check = a.group in ("all", "data")
    build(w, "nine")
    launch(w, "nine", "catalog", JOBS)
    sizes = rows(w)
    if check:
        for name in ("classes9", "graphs9", "rup"):
            build(w, name)
        launch(w, "classes9", "classes9.txt")
        graphs(w)
        controls(w)
        if a.group == "data":
            return
    lo, hi = {"all": (9, 19), "low": (9, 12), "high": (13, 19)}[a.group]
    launch(w, "nine", "solve", JOBS, lo, hi, a.part, a.parts)
    if hi >= 13:
        if not check:
            build(w, "rup")
        sp.run([sys.executable, "-B", ROOT / "ci" / "certify.py", w, str(JOBS)], cwd=w, check=True)
    else:
        (w / "verified.txt").write_text("")
    rec = combine(w, sizes, lo, hi, a.part, a.parts)
    report(rec, a.group == "all")
    if a.ledger:
        with a.ledger.open("w") as f:
            for record in rec:
                print(*record, file=f)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--group", choices=("all", "low", "high", "data"), default="all")
    p.add_argument("--part", type=int, default=0)
    p.add_argument("--parts", type=int, default=1)
    p.add_argument("--ledger", type=Path)
    p.add_argument("--combine", nargs="+", type=Path)
    a = p.parse_args()
    require(1 <= JOBS <= 64 and 0 <= a.part < a.parts <= 256, "invalid job count or shard")
    require(a.parts == 1 or a.group in ("low", "high"), "invalid shard")
    if a.combine:
        rec = []
        for path in a.combine:
            with path.open() as f:
                rec.extend(tuple(map(int, l.split())) for l in f)
        report(rec, True)
    else:
        with tempfile.TemporaryDirectory() as d:
            run(Path(d).resolve(), a)
