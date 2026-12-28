#!/usr/bin/env python3
"""Regenerate the small supports with two separate class enumerators."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
COUNTS = {3: 3, 4: 10, 5: 37, 6: 209, 7: 1513, 8: 14843}
SMALL = {3: [0, 0, 0, 1, 2],
         4: [0, 0, 0, 1, 2, 3, 4],
         5: [0, 0, 0, 0, 2, 5, 11, 11, 8],
         6: [0, 0, 0, 0, 1, 5, 28, 54, 61, 41, 19],
         7: [0, 0, 0, 0, 1, 3, 37, 167, 367, 427, 315, 148, 48],
         8: [0, 0, 0, 0, 0, 1, 30, 354]}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def pinned(filename, digest):
    data = (ROOT / 'src' / filename).read_bytes()
    require(sha256(data).hexdigest() == digest, filename)
    return data.decode('utf-8')


def change(src, replacements):
    for old, new, n in replacements:
        require(src.count(old) == n, old)
        src = src.replace(old, new)
    return src


def search(m):
    """Keep the original exchanges. Weaken the link tests as in SHORT.md."""
    src = pinned('eight.cpp', '40d7bc75cce63135677ac264fe92f79656c204b5fa31a920bf90ec93643f0761')
    end = 10 if m == 8 else 17
    src = change(src, [
        ('MAX_NODES = 8,', f'MAX_NODES = {m},', 1),
        ('static constexpr int m = 8;', 'static constexpr int m = MAX_NODES;', 1),
        ('if (n < 11)', f'if (n > {end})', 1),
        ('m <= 8;', 'm <= MAX_NODES;', 1),
        ('size() == 14843', f'size() == {COUNTS[m]}', 1),
        ('connected(P, 8)', 'connected(P, MAX_NODES)', 1),
        ('i < 8;', 'i < MAX_NODES;', 1),
        ('i == 7 ?', 'i == MAX_NODES - 1 ?', 1),
        ('n = 11; n <= 17;', f'n = 3; n <= {end};', 1),
        ('total != 14458', f'total != {sum(SMALL[m])}', 1),
        ('on 11 through 17 points', 'in the specified support range', 1),
        ('q == 5 ? 16 : q <= 7 ? 24 : q == 8 ? 30 : q == 9 ? 28 : 2 * q', '2 * q', 1),
        ('q == 5 ? 3 : q == 6 ? 4 : 2', '2', 1),
        ('if (e < 16)', 'if (e < 10)', 1),
        ('v.score[i] < 8', 'v.score[i] < 5', 2)])
    start = src.index('                // Fewer than ten available triples')
    stop = src.index('                if (strong && !changed)')
    require(0 < start < stop, 'filter order')
    return src[:start] + src[stop:]


def catalogue(m):
    src = pinned('classes.cpp', 'bef55e24d069348b790b58fe84ed82fe301360675b15ee6dc991753af75d3d83')
    return change(src, [
        ('d <= 8;', f'd <= {m};', 1),
        ('all.size() == 14843', f'all.size() == {COUNTS[m]}', 1),
        ('i < 8;', f'i < {m};', 2),
        ('8 <= n && n <= 17', f'3 <= n && n <= {2*m+1}', 1),
        ('i = 8; i <= 17;', f'i = 3; i <= {2*m+1};', 1)])


def run(cwd, *cmd):
    return sp.run(cmd, check=True, cwd=cwd, text=True, stdout=sp.PIPE).stdout


def compile_one(cwd, key, content, sanitize):
    flags = ['-std=c++20', '-O3', '-pthread']
    if sanitize:
        flags += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    if sys.platform == 'darwin':
        sdk = run(cwd, 'xcrun', '--show-sdk-path').strip()
        flags += ['-isysroot', sdk, '-I' + sdk + '/usr/include/c++/v1']
    (cwd / (key + '.cpp')).write_text(content)
    run(cwd, 'c++', *flags, key + '.cpp', '-o', key)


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
    require([row[0] for row in nums] == list(range(3, 11 if m == 8 else 18)), 'orders')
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
    for m in range(3, 9):
        with tempfile.TemporaryDirectory() as name:
            check_one(m, Path(name), opt)
    print('PASS 2157 cases including 385 on at most ten points at size eight')
    if opt.controls:
        print('PASS 12 altered catalogues rejected')


if __name__ == '__main__':
    main()
