#!/usr/bin/env python3
"""The strict cover alternative for Theorem 3 of dd9k5x.

Start from the smaller-order exchange proof. In particular import neither
the incidence prices nor the independent level and shadow computations.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if sha256((ROOT / "short" / "base.py").read_bytes()).hexdigest() != (
        "f8a8f3096838093aa7b241b87e2663aa68171f7cec6162b3bf9c3f90bcb38a27"):
    raise SystemExit("inspect the small-order source before use")
sys.path.insert(0,str(ROOT/"short"))
from base import COUNTS, SMALL, catalogue, change, compile_one, require, run, search as original

AUGMENT = r"""    // Exhaustive fallback only after the exchange-based choices run out.
    // The local branch can stop on an actual packing of m+1 required rows.
    bool has_more(const vector<int>& a, int start, int left) {
        if (!left) return true;
        for (int i = start; i + left <= int(a.size()); ++i) {
            vector<int> v;
            for (int j = i + 1; j < int(a.size()); ++j)
                if (wt(t[a[j]] & t[a[i]]) < 2) v.push_back(a[j]);
            if (has_more(v, 0, left-1)) return true;
        }
        return false;
    }
"""
SPLIT = r"""                if (depth < 4) return true;
                vector<int> must;
                yes.iter([&](int i){ must.push_back(i); });
                if (has_more(must,0,m+1)) return false;
                have.iter([&](int i){
                    if (x<0 && !yes.has(i)) x=i;
                });
                if (x<0) return true;
"""


def search(m):
    require(3 <= m <= 7, "outside the stated range")
    src = original(m)
    # A branch with no remaining exchange conflict need not have settled
    # every triple. Continue splitting at the last depth if necessary.
    entry = "    bool rec(Bits have, Bits yes) {"
    end = "quick_cover(have, 120))\n                    return false;\n"
    src = change(src, [
        (entry, AUGMENT + entry, 1),
        (end + "                return true;", end + SPLIT, 1)])
    # In all cover tests use strictly fewer than 2m. Cover ALL triples.
    return change(src, [
        ('(2 * m + 1)', '(2 * m)', 1), ('cnt <= 2 * m', 'cnt < 2 * m', 1),
        ('count < 2 * m)', 'count < 2 * m - 1)', 1),
        ('best * (2 * m - count)', 'best * (2 * m - 1 - count)', 1),
        ('assert(count <= 2 * m);','assert(count < 2 * m);',1)])


def check_one(m, folder, opt):
    compile_one(folder, 'base', search(m), opt.ubsan)
    compile_one(folder, 'classes', catalogue(m), opt.ubsan)
    body = run(folder, './base', str(opt.jobs))
    tab = run(folder, './classes', 'classes8.txt')
    require(tab.endswith('Every class represented exactly once.\n'), 'catalogue')
    pairs = re.findall(r'(?m)^support (\d+): (\d+)$', tab)
    require([int(i) for i, _ in pairs] == list(range(3, 2*m+2)), 'support')
    require(sum(int(v) for _, v in pairs) == COUNTS[m], 'class count')
    result = re.findall(r'(?m)^n (\d+) total (\d+) by stage (\d+) (\d+) (\d+) calls (\d+)$', body)
    nums = [tuple(map(int, row)) for row in result]
    require([row[0] for row in nums] == list(range(3, 18)), 'orders')
    require(all(v == a+b+c for _, v, a, b, c, _ in nums), 'stages')
    require([r[1] for r in nums[:len(SMALL[m])]] == SMALL[m], 'order totals')
    require([int(v) for _, v in pairs[:len(SMALL[m])]] == SMALL[m], 'independent totals')
    require(all(r[1] == 0 for r in nums[len(SMALL[m]):]), 'extra orders')
    require(body.endswith(f'Eliminated {sum(SMALL[m])} packings in the specified support range.\n'), 'completion')
    print(m, COUNTS[m], sum(SMALL[m]), *[sum(r[j] for r in nums) for j in (2, 3, 4)], flush=True)
    if opt.controls:
        rows = (folder / 'classes8.txt').read_text().splitlines()
        require(len(rows) == COUNTS[m], 'length')
        for bad in (rows[1:], [rows[1], *rows[1:]]):
            (folder / 'altered.txt').write_text('\n'.join(bad) + '\n')
            q = sp.run(['./classes', 'altered.txt'], cwd=folder, capture_output=True)
            require(q.returncode == 1, 'accepted damaged catalogue or abnormal termination')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1, choices=range(1, 5))
    parser.add_argument('--ubsan', action='store_true')
    parser.add_argument('--controls', action='store_true')
    opt = parser.parse_args()
    print('rows generated tested stage2 stage3 stage4')
    for m in range(3, 8):
        with tempfile.TemporaryDirectory() as name:
            check_one(m, Path(name), opt)
    print('PASS 1772 cases through size seven')
    if opt.controls:
        print('PASS 10 altered catalogues rejected')


if __name__ == '__main__':
    main()
