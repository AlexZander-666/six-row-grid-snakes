"""Offline replay. Rebuild from the Python sources alone, then compare to sealed tables.
Run from any working directory with python3 -IB /path/to/replay.py.
"""
from pathlib import Path
import tempfile,shutil,sys,subprocess,os,hashlib,csv
root=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('run without -O')
scripts=['calibration','audit_edges','bounds','strip','sections','rational','verify','identities','controls']
outputs={'bounds':['potentials'],'strip':['states','edges'],'sections':['segments'],'rational':['numerator','positive']}
def checked_file(p):
    if p.is_symlink() or not p.is_file():raise RuntimeError('missing or linked file: '+str(p))
    return p.read_bytes()
def replay():
    checks=0
    with tempfile.TemporaryDirectory(prefix='.rebuild-278-',dir=root) as tmp:
        d=Path(tmp)
        for k in ['frontier']+scripts:
            (d/(k+'.py')).write_bytes(checked_file(root/(k+'.py')))
        for k in scripts:
            cmd=[sys.executable,'-IB',k+'.py']+(['--tsv'] if k in outputs else [])
            r=subprocess.run(cmd,check=True,cwd=d,stdout=subprocess.PIPE,
                             env=dict(os.environ,TMPDIR=tmp,XDG_CACHE_HOME=tmp,
                                      OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1'))
            assert r.stdout==checked_file(root/(k+'.log')),('stdout changed',k)
            checks+=1
            for tag in outputs.get(k,[]):
                f=tag+'.tsv'
                assert checked_file(d/f)==checked_file(root/f),f
                checks+=1
            print(k,'fresh run verified')
    print('PASS: from-scratch byte comparisons',checks)
def article(filename):
    text=checked_file(filename).decode('utf8')
    left='<!-- NUMERATORS-BEGIN -->'
    right='<!-- NUMERATORS-END -->'
    assert text.count(left)==text.count(right)==1
    region=text.split(left)[1].split(right)[0]
    dense=[]
    for s in region.splitlines():
        if not s.strip() or s.startswith('```'):continue
        j,k,t,*a=map(int,s.split())
        assert a and a[0]!=0 and a[-1]!=0
        dense.extend((j,2 if j<=1 else 1,k,t+d,v) for d,v in enumerate(a) if v)
    with (root/'numerator.tsv').open() as f:
        data=csv.reader(f,delimiter='\t')
        next(data)
        assert dense==[tuple(map(int,w)) for w in data]
    print('PASS: article table exactly matches',len(dense),'numerator coefficients')
    h=hashlib.sha256(checked_file(root/'PROOF.sha256')).hexdigest()
    assert h in text
    print('PASS: article binds PROOF.sha256')
if __name__=='__main__':
    replay()
    if len(sys.argv)>1:article(Path(sys.argv[1]))
    elif (root/'CANDIDATE.md').is_file():article(root/'CANDIDATE.md')
