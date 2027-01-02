#!/usr/bin/env python3
"""Supplement NC02 with separate checkable contradictions for individual row patterns."""
import hashlib
import importlib.util
from itertools import combinations as choose
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
sys.path.insert(0,str(HERE))
import semantic
import small
from semantic import require


def module(path):
    spec=importlib.util.spec_from_file_location(path.stem,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def decode(raw):
    ns,code=raw.split()
    n=int(ns)
    N=ord(code[0])-63
    require(5<=n<=19 and 3<=N-n<=9 and 2*(N-n)+1>=n,'sizes')
    require(all(63<=ord(c)<=126 for c in code) and
            len(code)==1+(N*(N-1)//2+5)//6,'encoding')
    rows=[set() for _ in range(N-n)]
    bits=''.join(format(ord(c)-63,'06b') for c in code[1:])
    for j in range(N):
        for i in range(j):
            if bits[j*(j-1)//2+i]=='1':
                require(i<n<=j,'bipartition')
                rows[j-n].add(i)
    require(frozenset().union(*rows)==frozenset(range(n)), 'spanning')
    require(all(len(r)==3 for r in rows) and
            all(len(x&y)<=1 for x,y in choose(rows,2)), 'packing')
    return n,[frozenset(r) for r in rows]


def build(tmp):
    # This producer need not be trusted. Skip the entire root filtering
    # pass so names depend only on the rows and singleton exchanges.
    driver=module(REPO/'short/priority/driver.py')
    prog=driver.program()
    old='bool ok = c.viable(c.on, c.core, true, false);'
    require(prog.count(old)==1 and prog.count('assert(n>=13);')==1,'producer')
    prog=prog.replace(old,'bool ok = true;').replace('assert(n>=13);','assert(n>=5);')
    driver.build(tmp,'produce',prog)
    driver.build(tmp,'rup',driver.pinned('src/rup.cpp',
        'bcff588d2734338dd395feec24eaf783959c8c7ea1b208526e5d25cf7959226b'))
    # The encoder is the existing auxiliary-variable scheme on the smaller ground.
    driver.checker(tmp)
    src=(tmp/'certificates.py').read_text()
    require(src.count('check(ix == index and 13 <= n')==1,'encoder')
    p=tmp/'encode.py'
    p.write_text(src.replace('check(ix == index and 13 <= n','check(ix == index and 5 <= n'))
    return module(p)


def certify(tmp,enc,solver,name,index,raw):
    n,rows=decode(raw)
    masks=[sum(1<<j for j in x) for x in rows]
    print('CASE',name,index,n,masks,flush=True)
    data=' '.join(map(str,[index,len(rows),n,*masks]))+'\n'
    sp.run([tmp/'produce','4'],input=data,text=True,cwd=tmp,check=True)
    variables,clauses=enc.encode(tmp/f'case-{index}-4.txt',index,4)
    cnf=tmp/'input.cnf'
    with cnf.open('w') as f:
        print('p cnf',variables,len(clauses),file=f)
        for c in clauses:
            print(*c,0,file=f)
    print('CNF',variables,len(clauses),hashlib.sha256(cnf.read_bytes()).hexdigest(),flush=True)
    len_cnf=len(clauses)
    del clauses
    # Validate every input clause using only the original row pattern.
    semantic.audit(rows,cnf)
    proof=tmp/'proof.lrat'
    res=sp.run([solver,'--lrat','--no-binary',cnf,proof],cwd=tmp,stdout=sp.DEVNULL)
    require(res.returncode==20,'SAT or inconclusive')
    with proof.open('rb') as f:
        print('LRAT',proof.stat().st_size,hashlib.file_digest(f,'sha256').hexdigest(),flush=True)
    sp.run([tmp/'rup',cnf,proof],check=True)
    # A rejected empty derivation and a fabricated negative row unit.
    fake=tmp/'fabricated.lrat'
    fake.write_text(str(len_cnf+1)+' 0 0\n')
    wrong=sp.run([tmp/'rup',cnf,fake],capture_output=True)
    require(wrong.returncode==1 and b'invalid CNF or RUP trace' in wrong.stderr, 'RUP control')
    ids=semantic.names(rows)[2]
    fake_cnf=tmp/'fabricated.cnf'
    fake_cnf.write_text(f'p cnf {variables} 1\n-{ids[rows[0]]} 0\n')
    try:
        semantic.audit(rows,fake_cnf)
    except ValueError as exc:
        require(exc.args==((1,[-ids[rows[0]]]),),'unexpected rejection')
    else:
        raise ValueError('accepted false row clause')
    print('PASS',name,index,'and both negative controls',flush=True)


def main(args):
    require(len(args)>=2,'usage: replay.py LISTS RANGE:INDEX ...')
    lists=Path(args[0])
    refs=module(HERE.parent/'check.py')
    solver=shutil.which('cadical')
    require(solver is not None,'cadical executable')
    sp.run([solver,'--version'],check=True)
    small.check()
    seen=set()
    with tempfile.TemporaryDirectory() as work:
        tmp=Path(work)
        enc=build(tmp)
        for arg in args[1:]:
            name,num=arg.split(':')
            i=int(num)
            require(name in refs.PLAN and 0<=i<refs.PLAN[name][0] and (name,i) not in seen,'case')
            seen.add((name,i))
            data=(lists/(name+'.txt')).read_bytes()
            require(refs.sha(data)==refs.manifest('lists.sha256')['lists/'+name+'.txt'],'list')
            row=data.decode('ascii').splitlines()[i]
            with tempfile.TemporaryDirectory(dir=tmp) as folder:
                d=Path(folder)
                for binary in ('produce','rup'):
                    (d/binary).symlink_to(tmp/binary)
                certify(d,enc,solver,name,i,row)


if __name__=='__main__':
    main(sys.argv[1:])
