#!/usr/bin/env python3
"""Build both ten-point verifiers independently and compare. Python 3.10+."""
import os,subprocess,re,shutil,shlex,tempfile,sys,time,hashlib
from pathlib import Path
src=Path(__file__).resolve().parent
def need(test,s):
 if not test:raise RuntimeError(s)
def run(argv,folder,output=None):
 with (output.open('wb') if output else open(os.devnull,'wb')) as target:
  subprocess.run(argv,cwd=folder,stdout=target,check=True)
def main(d):
 jobs=int(os.getenv("JOBS","6"))
 need(1<=jobs<=64,"invalid JOBS")
 gen=Path(shutil.which(os.getenv("GENG") or shutil.which("nauty-geng") or "geng")or "").resolve()
 need(gen.is_file(),"set GENG to the path of nauty's geng")
 cc=shlex.split(os.getenv("CXX","c++"))
 flags=shlex.split(os.getenv("CXXFLAGS","-O3"))
 if sys.platform == "darwin" and "CXXFLAGS" not in os.environ:
     sdk = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
     flags += ["-isystem", str(Path(sdk) / "usr/include/c++/v1")]
 def stage(label):
  print(label,flush=True)
 a=d/"audpath";a.mkdir()
 run([gen,"-q","7"],d,a/"all7")
 for i in range(2,10):run([gen,"-q","-d1",str(i)],d,a/f"l{i}")
 for i in range(6,11):run([gen,"-q","-d5",str(i)],d,a/f"s{i}")
 stages=("diez","contraste10")
 for k in stages:
  run(cc+flags+["-std=c++20","-DNDEBUG","-pthread",str(src/(k+".cpp")),"-o",str(d/k)],d)
  stage("built "+k)
 for i in range(3,10):
  f=f"Y{i}.dat";shutil.copyfile(src/f,d/f)
  print(f,hashlib.sha256((d/f).read_bytes()).hexdigest())
 def check(k,success=True):
  t=time.monotonic()
  r=subprocess.run([d/k,str(jobs)],cwd=d,capture_output=True,text=True,timeout=1200)
  stage(f"{k} exit={r.returncode} wall={time.monotonic()-t:.3f}s")
  if not success:
   need(r.returncode==1 and ('check failed' in r.stderr or 'verification failure' in r.stderr),"did not reject: "+k)
   print("rejected",r.stderr.strip()[:160],flush=True);return
  need(r.returncode==0, k+r.stderr)
  need(r.stdout.endswith(("All finite checks passed.\n","Independent verification passed.\n")),"missing end marker")
  print(r.stdout,flush=True)
  def record(line):
   if line.startswith(('positive sums','minimum p=','special sizes')):return line
   if ' types ' in line:return 'types '+line.split(' types ')[1]
   if line.startswith('shadows'):return 'profiles '+line.split('sequences ')[1].split()[0]
   if 'support' in line:return 'supports '+str(re.findall(r'\d+',line)[:2])
   return ''
  return [a for l in r.stdout.splitlines() if (a:=record(l))]
 f,g=map(check,stages)
 need(f==g and len(f)==29,"comparison failed: "+repr((f,g)))
 stage("Matched "+str(len(f))+" summaries including 7 lower-price and 7 positive-triple rows.")
 if "--positive-only" in sys.argv:return
 for p,mode in ((8,"cut last entry"),(9,"all negative"),(3,"all positive")):
  file=d/f"Y{p}.dat"
  lines=file.read_text().splitlines()
  if p==8:lines=lines[:-1]
  if p==9:lines=['-1']*len(lines)
  if p==3:lines=[l.split()[0]+' 1' for l in lines]
  file.write_text('\n'.join(lines)+'\n')
  stage(f"control {p}: "+mode)
  for k in stages:check(k,False)
  shutil.copyfile(src/file.name,file)
 print("Both independent programs rejected all three altered tables.",flush=True)
if __name__=="__main__":
 with tempfile.TemporaryDirectory() as w:main(Path(w))
