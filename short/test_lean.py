#!/usr/bin/env python3
"""Check the Lean bridge after the 65 original modules are built."""
from pathlib import Path
import re
import subprocess as sp
import tempfile


def check():
    source = Path('ShortChain.lean').read_text(encoding='utf-8')
    flags = ['lean', '-j1', '-s65536', '-DwarningAsError=true', '-E', 'hasSorry']
    good = sp.run([*flags, '-o', 'ShortChain.olean', 'ShortChain.lean'],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    expected = [f"'Sauer.Links.Short.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in ('at_most_two', 'ordinary', 'all_four')]
    if good.returncode or good.stdout.strip().splitlines() != expected:
        raise RuntimeError(good.stdout)
    print(good.stdout.strip(), flush=True)
    changes = [
        ('3 ≤ r → r ≤ 7', '4 ≤ r → r ≤ 7'),
        ('3 ≤ r → r ≤ 7', '3 ≤ r → r ≤ 6'),
        ('Exclude 8 0 10', 'Exclude 8 0 9'),
        ('Exclude 8 11 17', 'Exclude 8 12 17'),
        ('Exclude 9 0 12', 'Exclude 9 0 11'),
        ('Exclude 9 13 19', 'Exclude 9 14 19')]
    a = source[:source.index('theorem ordinary')].count('\n') + 1
    b = source[:source.index('theorem all_four')].count('\n')
    with tempfile.TemporaryDirectory(dir='.') as folder:
        path = Path(folder, 'Gap.lean')
        for src, dst in changes:
            if source.count(src) != 1:
                raise RuntimeError(src)
            path.write_text(source.replace(src, dst), encoding='utf-8')
            bad = sp.run([*flags, str(path)], text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            errors = re.findall(r'Gap\.lean:(\d+):\d+: error', bad.stdout)
            if (bad.returncode != 1 or not errors or not all(a < int(n) < b for n in errors)
                    or not any(k in bad.stdout.lower() for k in ('omega', 'type mismatch'))
                    or re.search('unknown (module|identifier)|timeout|maximum number|maximum recursion|out of memory',
                                 bad.stdout, re.I)):
                raise RuntimeError(bad.stdout)
            print('PASS rejected gap', dst, flush=True)
    sp.run(['leanchecker', '--fresh', '-v', 'ShortChain'], check=True)
    print('PASS fresh kernel replay')


if __name__ == '__main__':
    check()
