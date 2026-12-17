#!/usr/bin/env python3
"""Regenerate the packing levels and check the deposited table independently."""
import hashlib
import os
from pathlib import Path
import shlex
import sys
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
JOBS = int(os.getenv("JOBS", "4"))
CXX = shlex.split(os.getenv("CXX", "c++"))
FLAGS = shlex.split(os.getenv("CXXFLAGS", "-O3"))
if sys.platform == "darwin" and "CXXFLAGS" not in os.environ:
    sdk = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
    FLAGS += ["-isystem", str(Path(sdk) / "usr/include/c++/v1")]


def need(statement, why):
    if not statement:
        raise RuntimeError(why)


def main(w):
    need(1 <= JOBS <= 64, "invalid JOBS")
    for name in ("seven", "replay"):
        subprocess.run(CXX + FLAGS + ["-std=c++20", "-pthread", "-DNDEBUG",
                       ROOT / "src" / (name + ".cpp"), "-o", w / name], check=True)

    def launch(name, table, diagnostic=None):
        call = subprocess.run([w / name, str(JOBS), table], cwd=w, timeout=1200,
                              capture_output=True, text=True)
        if diagnostic:
            need(call.returncode == 1 and diagnostic in call.stderr,
                 f"wrong control outcome {call.returncode}: {call.stderr[:240]}")
            print(f"Rejected {table.name}. {call.stderr.strip()}", flush=True)
            return
        need(call.returncode == 0, call.stderr)
        print(call.stdout.strip(), flush=True)
        tag = "certified" if name == "seven" else "independently verified"
        need(call.stdout.strip().endswith(f"All 6457 levels {tag}."), "incomplete run")

    file = ROOT / "levels.txt"
    launch("seven", w / "generated")
    data = file.read_bytes()
    need(data == (w / "generated").read_bytes(), "regeneration mismatch")
    print("Same table. SHA256", hashlib.sha256(data).hexdigest(), flush=True)
    launch("replay", file)
    original = data.decode("ascii").splitlines()
    flat = [" ".join(x.split()[:2] + ["1"] + x.split()[3:]) for x in original]
    for name, changes, why in [
        ("one-deleted", original[:-1], "replay rejected"),
        ("one-duplicated", original + original[:1], "replay rejected"),
        ("constant-level", flat, "survivor on line"),
    ]:
        table = w / name
        table.write_text("\n".join(changes) + "\n", encoding="ascii")
        launch("replay", table, why)
    print("Three altered level tables rejected.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        main(Path(work))
