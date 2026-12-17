"""Fetch the exact Git revisions in Lake's lockfile in a fresh checkout."""
import json
from pathlib import Path
import re
import subprocess as sp
from concurrent.futures import ThreadPoolExecutor

root = Path(__file__).resolve().parents[1] / 'formal'


def fetch(package):
    name, url, rev = (package[k] for k in ('name', 'url', 'rev'))
    if not (package['type'] == 'git' and re.fullmatch(r'[\w-]+', name)
            and re.fullmatch(r'https://github.com/leanprover(?:-community)?/[\w.-]+', url)
            and re.fullmatch('[a-f0-9]{40}', rev)):
        raise ValueError(f'Unexpected package {name}')
    dest = root / '.lake/packages' / name
    dest.mkdir(parents=True)
    sp.run(['git', 'init', '-q'], cwd=dest, check=True)
    sp.run(['git', 'remote', 'add', 'origin', url], cwd=dest, check=True)
    for attempt in range(3):
        if sp.call(['git', 'fetch', '-q', '--depth=1', '--no-tags', 'origin', rev], cwd=dest) == 0:
            break
    sp.run(['git', 'checkout', '--quiet', '--detach', rev], cwd=dest, check=True)
    print(name, rev, flush=True)


with ThreadPoolExecutor(max_workers=3) as pool:
    list(pool.map(fetch, json.loads((root / 'lake-manifest.json').read_text())['packages']))
