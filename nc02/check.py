"""Catalogue preparation and independent coverage checks for the frozen NC02 runner."""

from collections import Counter
import hashlib
from pathlib import Path
import math
import os
import re
import subprocess
import sys
import time

# Total rows, congruence modulus, available (packing size, support size) pairs.
PLAN = {
    'base37': (1772, 1, [(p,n) for p in range(3,8) for n in range(3,2*p+2)]),
    'base8': (385, 1, [(8,n) for n in range(3,11)]),
    'rem8': (14458, 4, [(8,n) for n in range(11,18)]),
    'low9': (27579, 40, [(9,n) for n in range(3,13)]),
    'high9': (160428, 48, [(9,n) for n in range(13,20)]),
}
CHUNKS = [(name,r,k) for name,(_,k,_) in PLAN.items() for r in range(k)]
SOURCE = Path(__file__).resolve().parent/'frozen'


def require(x, why):
    if not x:
        raise ValueError(why)


def jobs(j):
    require(0 <= j < 24, j)
    # First two batches split the six smaller chunks.
    edges = [0,4]+list(range(6,95,4))
    return CHUNKS[edges[j]:edges[j+1]]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def manifest(name):
    data = (SOURCE/name).read_text('ascii').splitlines()
    out = {line.split()[1]:line.split()[0] for line in data}
    require(len(data)==len(out), name)
    return out


def prepare(root):
    cat = root/'cat'
    known = manifest('catalogue.sha256')
    refs = manifest('lists.sha256')
    require(len(known)==48 and len(refs)==5, 'manifest counts')
    require({p.name for p in cat.glob('*.g6')} == known.keys(), 'catalogue files')
    target = root/'lists'
    target.mkdir(exist_ok=True)
    used = []
    for name,(size,_,interval) in PLAN.items():
        rows = []
        for p,n in interval:
            f = cat / f'p{p}n{n}.g6'
            if f.name not in known:  # no graphs, removed by gencat.sh
                continue
            used.append(f.name)
            contents = f.read_bytes()
            require(sha(contents)==known[f.name], f.name)
            rows.extend(str(n).encode()+b' '+g+b'\n' for g in contents.split(b'\n') if g)
        out = b''.join(rows)
        require(len(rows)==size and sha(out)==refs['lists/'+name+'.txt'], name)
        (target/(name+'.txt')).write_bytes(out)
    require(sorted(known)==sorted(used), 'catalogue partition')
    print('PASS 48 catalogues and 5 lists, 204622 rows',flush=True)


def inspect(lists, output, task):
    name,r,k = task
    count,step,_ = PLAN[name]
    require(step==k and 0<=r<k,task)
    file = lists/f'{name}.txt'
    data = file.read_bytes()
    require(sha(data)==manifest('lists.sha256')['lists/'+file.name],file.name)
    rows = data.splitlines()
    prefix = f'chunk_{name}_{r}_{k}'
    head = (output/(prefix+'.head')).read_text('ascii').splitlines()
    lines = (output/(prefix+'.log')).read_text('ascii').splitlines()
    refs = manifest('hashes_frozen.txt')
    want = ['program']+[refs[f] for f in ('nc.py','nc3.py','rkey.py','run_chunk3.py')]
    require(len(head)==7 and head[0].split()==want, prefix+' programs')
    require(head[1].split()==['list',sha(data)], prefix+' list')
    require(len(lines)==len(range(r,count,k)) and len(rows)==count, prefix+' count')
    require(head[2].split()==['lines',str(len(lines))], prefix+' header count')
    norm = []
    left = []
    secs = 0.0
    for i,line in zip(range(r,count,k),lines):
        w = line.split()
        require(len(w) in (9,10) and w[0]==str(i) and w[1]==rows[i].split()[0].decode(),(prefix,i))
        require(all(v.isdigit() for v in w[3:8]), (prefix,i,'counters'))
        sec = float(w[8])
        require(math.isfinite(sec) and sec>=0, (prefix,i,'time'))
        secs+=sec
        require(w[2] in ('EXCL','UNRES','SURV'),(prefix,i,'verdict'))
        if w[2]!='EXCL':
            left.append((name,i,w[2],rows[i].decode()))
        w[8]=''  # same field deletion as the referee's awk code
        norm.append(' '.join(w)+'\n')
    digest = sha(''.join(norm).encode('ascii'))
    require(head[3].split()==['verdicts_sha256',digest],prefix+' verdict digest')
    require(head[4].split()==['not_excluded',str(len(left))],prefix+' residual')
    require(re.fullmatch(r'pysat \S+ python 3\.\d+\.\d+',head[5]) and head[6].startswith('nauty Nauty'),prefix+' environment')
    print(f'{prefix}: {len(lines)-len(left)}/{len(lines)} EXCL, {len(left)} other, {secs:.3f}s',flush=True)
    return left


def run(root, j):
    require(not Path('/home/exedev/MathDyad/subs-1228/NC02/own').exists(), 'unexpected import directory')
    for f in SOURCE.iterdir():
        if f.is_file():
            require((root/f.name).read_bytes()==f.read_bytes(),f.name)
    env = dict(PATH=os.environ['PATH'], LANG='C', LC_ALL='C', NC_TL='600',
               OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    processes = {}
    for task in jobs(j):
        name,r,k = task
        f = root/f'chunk_{name}_{r}_{k}.log'
        require(not f.exists(), 'new run requires an empty output directory')
        processes[task]=subprocess.Popen(['bash','chunk.sh',name,str(r),str(k)],cwd=root,env=env)
    failed = []
    last = -300
    while processes:
        if time.monotonic()-last>=240:
            print({p.stem:len(p.read_bytes().splitlines()) for p in sorted(root.glob('chunk_*.log'))},flush=True)
            last=time.monotonic()
        for task,p in list(processes.items()):
            if p.poll() is None:
                continue
            del processes[task]
            if p.returncode:
                failed.append(task)
                continue
            try:
                inspect(root/'lists',root,task)
            except Exception as e:
                print(e,flush=True)
                failed.append(task)
        if processes:
            time.sleep(3)
    require(not failed,('failed chunks',failed))


def full(lists,output):
    expected = {f'chunk_{n}_{i}_{k}.{ext}' for n,i,k in CHUNKS for ext in ('head','log')}
    require({f.name for f in output.glob('chunk_*')}==expected,'unexpected or missing files')
    left = [record for task in CHUNKS for record in inspect(lists,output,task)]
    print('Coverage: 204622 of 204622, EXCL',204622-len(left),'other',len(left),Counter(z[2] for z in left))
    for row in left:
        print('REVIEW',*row)


if __name__=='__main__':
    require([a for j in range(24) for a in jobs(j)]==CHUNKS and len(CHUNKS)==94,'plan')
    cmd,*args=sys.argv[1:]
    if cmd=='prepare' and len(args)==1:
        prepare(Path(args[0]))
    elif cmd=='run' and len(args)==2:
        run(Path(args[0]),int(args[1]))
    elif cmd=='verify' and len(args)==2:
        full(Path(args[0]),Path(args[1]))
    else:
        sys.exit('prepare DIR | run DIR JOB | verify LISTS OUTPUT')
