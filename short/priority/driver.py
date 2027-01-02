#!/usr/bin/env python3
"""Replay the row-graph order with the published search and certificate verifier."""
from pathlib import Path
from hashlib import sha256
import argparse, collections, importlib.util, os, shlex, subprocess as sp, sys, tempfile, time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CATALOG = '1009a6e9fa9db542ec9aee28df4aaa37e5e7dbb7fed425a143c08be11b4da89b'
TOTALS = (2157, 14458, 27579, 160428)


def require(b, label):
    if not b:
        raise ValueError(label)


def pinned(filename, digest):
    data = (ROOT / filename).read_bytes()
    require(sha256(data).hexdigest() == digest, filename)
    return data.decode('utf-8')


def program():
    s = pinned('src/nine.cpp', 'e22d5cf42548cd11cdfd4cae10a07c768da43e16960d377f7322c09b057df547')
    # Drop the old catalogue and its canonicalizer. Keep the connectivity test.
    common = s[s.index('#ifdef NDEBUG'):s.index('struct Cells')]
    common += s[s.index('bool connected('):s.index('template <class F> void expansions')]
    common += s[s.index('constexpr int N = MAX_POINTS;'):s.index('struct Conf')]
    engine = s[s.index('struct Conf'):s.index('        int diff = 0;', s.index('    bool lower('))]
    require(engine.count('static constexpr int m = 9;') == 1, 'packing size')
    engine = engine.replace('static constexpr int m = 9;', 'static inline int m;')
    engine += '        return preferred(p,g.P);\n    }\n'
    engine += s[s.index('    void conflicts()'):s.index('struct Result')]
    return common + (HERE/'priority.inc').read_text() + engine + (HERE/'batch.inc').read_text()


def build(d,name,src):
    flags = shlex.split(os.environ.get('CXXFLAGS','-O3'))
    if sys.platform == 'darwin' and 'CXXFLAGS' not in os.environ:
        sdk = sp.check_output(['xcrun','--show-sdk-path'],text=True).strip()
        flags += ['-isysroot',sdk,'-isystem',str(Path(sdk)/'usr/include/c++/v1')]
    (d/(name+'.cpp')).write_text(src)
    sp.run([*shlex.split(os.environ.get('CXX','c++')), '-std=c++20', *flags,
            name+'.cpp','-o',name],cwd=d,check=True)


def compile_all(d):
    build(d,'batch',program())
    build(d,'rup',pinned('src/rup.cpp',
          'bcff588d2734338dd395feec24eaf783959c8c7ea1b208526e5d25cf7959226b'))


def catalogue(genbg):
    # The first colour class consists of points, the second of triples.
    h = sha256()
    rows = []
    sizes = [0]*4
    for p in range(3,10):
        for n in range(5,2*p+2):
            cmd = [genbg,'-qc','-Z1','-d1:3',f'-D{p}:3',str(n),str(p),f'{3*p}:{3*p}']
            for row in sp.check_output(cmd).splitlines():
                z = n+p
                bits = (z*(z-1))//2
                require(len(row)==1+(bits+5)//6 and row[0]==z+63 and
                        all(63<=x<=126 for x in row[1:]),'graph6')
                s = ''.join(f'{x-63:06b}' for x in row[1:])
                require('1' not in s[:n*(n-1)//2] and '1' not in s[bits:],'padding')
                masks = []
                for j in range(n,z):
                    a = j*(j-1)//2
                    w = int(s[a:a+n][::-1],2)
                    require(w.bit_count()==3 and '1' not in s[a+n:a+j] and
                            all((v&w).bit_count()<=1 for v in masks),'incidence')
                    masks.append(w)
                name = ' '.join(map(str,masks))+'\n'
                h.update(name.encode())
                group = (0 if p<8 or (p==8 and n<=10) else
                         1 if p==8 else 2 if n<=12 else 3)
                sizes[group] += 1
                rows.append((group,n,str(len(rows))+' '+str(p)+' '+str(n)+' '+name))
    require(tuple(sizes)==TOTALS and h.hexdigest()==CATALOG, (sizes,h.hexdigest()))
    return rows


def checker(d):
    # The clauses depend only on the active triples and their geometry.
    s = pinned('ci/certify.py', '1cf6cf5d44d0943ab4329a31b1d35d92903522dd82d3b22e78eb9b75a53ee4e3')
    for old,new in (('len(men) == 9', '3 <= m <= 9 and len(men) == m'),
                    ('and m == 9 and order', 'and 3 <= m <= 9 and order')):
        require(s.count(old)==1,old)
        s = s.replace(old,new)
    file = d/'certificates.py'
    file.write_text(s)
    spec = importlib.util.spec_from_file_location('certificates',file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def refute(d, module, rec):
    i,p,n,*masks = map(int,rec.split())
    require(len(masks)==p and 13<=n<=19,rec)
    for k in (3,4):
        result = sp.check_output([d/'batch',str(k)], input=rec,text=True)
        require(result==f'{i} E{k}\n','export')
        path = d/f'case-{i}-{k}.txt'
        with path.open() as f:
            j,s,m,length,level = map(int,next(f).split())
            require((j,s,m,level)==(i,n,p,k) and p<=length<=512,rec)
            forced = []
            for _ in range(length):
                vertex_ids,live,row = next(f).split()
                require({live,row} <= {'0','1'},'flags')
                if row=='1':
                    forced.append(sum(1<<module.alphabet.index(x) for x in vertex_ids))
            require(sorted(forced)==sorted(masks),'required rows')
        ix,ok = module.verify((i,k,str(d/'rup')))
        require(ix==i,'certificate index')
        path.unlink()
        if ok:
            return 'RUP'+str(k)
    raise RuntimeError(f'unresolved case {i}')


def direct(d, items):
    results = sp.check_output([d/'batch','0'],text=True,input=''.join(items))
    lines = results.splitlines()
    require(len(lines)==len(items),'direct count')
    for rec,line in zip(items,lines):
        idx,stage,calls = line.split()
        require(idx==rec.split()[0] and int(calls)>=0 and stage in ('R','D2','D3','D4'),line)
        yield rec,stage,int(calls)


def replay(d, rows, indices, ledger):
    module = checker(d)
    old = Path.cwd()
    try:
        os.chdir(d)
        for j in range(0,len(indices),500):
            batch = [rows[i][2] for i in indices[j:j+500]]
            for rec,stage,visits in direct(d,batch):
                i=int(rec.split()[0])
                if stage=='R':
                    stage=refute(d,module,rec)
                print(i,stage,visits,file=ledger)
            ledger.flush()
    finally:
        os.chdir(old)


def audit(rows,indices,paths):
    seen=set()
    counts=collections.Counter()
    for path in paths:
        with path.open() as ledger:
            for line in ledger:
                i,s,v=line.split()
                i=int(i)
                require(0<=i<len(rows) and i not in seen and int(v)>=0,line)
                group,n,_=rows[i]
                require(s in ('D2','D3') or (n<=12 and s=='D4') or
                        (n>=13 and s in ('RUP3','RUP4')),line)
                seen.add(i)
                counts[group,s]+=1
    require(seen==set(indices),'incomplete or unexpected classes')
    return counts


def link_table(d,geng):
    build(d,'links',(HERE/'links.cpp').read_text())
    target = {3:(1,0),4:(3,0),5:(11,3),6:(62,4),7:(195,0),8:(2803,0),
              9:(3226,0),10:(11058,0),11:(34050,0)}
    bound = {7:12,8:15,9:14,10:15,11:16}
    for q,(count,left) in target.items():
        cmd = [geng,'-qd2',str(q)]
        if q>=7:
            cmd.append(f'0:{bound[q]-1}')
        data=sp.check_output(cmd)
        result=sp.check_output([d/'links',str(q)],input=data).decode()
        require(result==f'{q} {count} {left}\n',result)
    print('PASS link table',sum(count for count,_ in target.values()),'graphs')


def controls(d):
    # The complete triples on six points and triangles of K9 minus a matching.
    # Only for this negative control, disable all three cover exits.
    probes = ['0 4 6 7 25 42 52\n','1 9 9 416 328 152 100 274 42 134 81 261\n']
    require([s for _,s,_ in direct(d,probes)]==['D2','D2'],'covers on')
    s=program()
    for old,new in (('if ((q / 2) *','if (false && (q / 2) *'),
                    ('if (final && n <= 12)', 'if (false && final && n <= 12)'),
                    ('bool quick_cover(Bits h, int budget) {',
                     'bool quick_cover(Bits h, int budget) { return false;')):
        require(s.count(old)==1,old)
        s=s.replace(old,new)
    alt=d/'controls'
    alt.mkdir()
    build(alt, 'batch', s)
    require([s for _,s,_ in direct(alt,probes)]==['R','R'],'covers off')
    print('PASS two controls closed by covers, both still open without covers')
    # Never accept a timeout or an export alone as an exclusion.
    for bad in ('', '0 R 4\n','0 E4 0\n','0 D2 0\n0 D2 0\n',
                '0 RUP3 0\n','1 D2 0\n','0 D4 -1\n'):
        file=alt/'bad'
        file.write_text(bad)
        try:
            audit([(0,6,probes[0])],[0],[file])
        except ValueError:
            continue
        raise RuntimeError('accepted invalid ledger')
    print('PASS seven invalid ledgers rejected')


def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--genbg',default='genbg')
    arg.add_argument('--geng',default='geng')
    arg.add_argument('--range',choices=['all','base','eight','low-nine','high-nine'],default='all')
    arg.add_argument('--part',type=int,default=0)
    arg.add_argument('--parts',type=int,default=1)
    group=arg.add_mutually_exclusive_group(required=True)
    group.add_argument('--ledger',type=Path)
    group.add_argument('--audit',nargs='+',type=Path)
    group.add_argument('--controls',action='store_true')
    opt=arg.parse_args()
    require(0<=opt.part<opt.parts,'part')
    if opt.controls:
        with tempfile.TemporaryDirectory() as work:
            d=Path(work).resolve()
            compile_all(d)
            controls(d)
            link_table(d,opt.geng)
        return
    start=time.monotonic()
    rows=catalogue(opt.genbg)
    groups=['base','eight','low-nine','high-nine']
    indices=[i for i,(g,n,s) in enumerate(rows) if opt.range=='all' or groups[g]==opt.range]
    indices=indices[opt.part::opt.parts]
    require(indices,'empty selection')
    print('catalogue',len(rows),'selected',len(indices),'range',opt.range,
          'shard',opt.part,'of',opt.parts,flush=True)
    if opt.audit:
        paths=opt.audit
    else:
        paths=[opt.ledger]
        with tempfile.TemporaryDirectory() as work:
            d=Path(work).resolve()
            compile_all(d)
            with opt.ledger.open('x') as out:
                replay(d,rows,indices,out)
    counts=audit(rows,indices,paths)
    for (g,stage),count in sorted(counts.items()):
        print(groups[g],stage,count)
    print('PASS', 'ledger coverage only' if opt.audit else 'replay and ledger coverage',
          sum(counts.values()), 'elapsed', round(time.monotonic()-start,2),'seconds')


if __name__=='__main__':
    main()
