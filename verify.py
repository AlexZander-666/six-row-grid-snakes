"""Serial rebuild and kernel replay. Run from the repository root with a clean Lean/.lake/build."""
import os,sys,re,json,subprocess,hashlib,time,platform
from pathlib import Path
os.chdir("Lean")
os.environ.update(LEAN_NUM_THREADS="1",OMP_NUM_THREADS="1")
cache=Path(".lake/packages")
lib=Path(".lake/build/lib/lean")
lib.mkdir(parents=True,exist_ok=False)
def run(cmd):
    print('$',' '.join(cmd),flush=True)
    st=time.monotonic()
    r=subprocess.run(cmd)
    print('exit',r.returncode,'elapsed',round(time.monotonic()-st,2),flush=True)
    r.check_returncode()
run(['lean','--version'])
print('architecture',platform.machine())
paths=[lib.absolute()]
for d in json.load(open('lake-manifest.json'))['packages']:
    p=cache/d['name']
    rev=subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
    if d['rev']!=rev:raise ValueError(d['name'])
    print('pinned',d['name'],rev)
    paths.append((p/'.lake/build/lib/lean').absolute())
os.environ['LEAN_PATH']=os.pathsep.join(map(str,paths))
files={p.stem:p for p in Path('.').glob('*.lean')}
def hashes():
    return {k:hashlib.sha256(p.read_bytes()).hexdigest() for k,p in files.items()}
before=hashes()
order=[]
def visit(k):
    if k in order:return
    for l in re.findall(r'^import +(\S+)',files[k].read_text(),re.M):
        if l in files:visit(l)
    order.append(k)
visit('SixSnakes')
if set(order)!=set(files): raise ValueError(set(files)-set(order))
for k in order:
    print('source',k,before[k],flush=True)
    run(['lean','-j1','-o',str(lib/(k+'.olean')),str(files[k])])
print('BUILD COMPLETE',len(order),flush=True)
for k in order:
    run(['leanchecker','--verbose',k])
if before!=hashes():raise ValueError('Source changed during check')
print('REPLAY COMPLETE',len(order))
