"""Phase I. Full unoptimised height-6 graph; no bands or conjectured periods here."""
from collections import Counter,deque
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frontier import graph,finish,START,DONE

def adjust(b):
    return 4*b.bit_count()-15

def reach(adj,seeds):
    seen=set(seeds)
    q=deque(sorted(seen))
    while q:
        for v in adj[q.popleft()]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return seen

def useful(states,rows):
    f=[[] for s in states]
    r=[[] for s in states]
    for i,row in enumerate(rows):
        for b,j,t in row:
            f[i].append(j)
            r[j].append(i)
    acc={i for i,s in enumerate(states) if finish(s) is not None}
    A=reach(f,[0])
    B=reach(r,acc)
    assert len(A)==len(states) and states[0]==START
    return A & B,acc

def longest(core,arcs,seeds):
    # Synchronous bounds for walks of length <=k.
    v={i:0 for i in seeds}
    for k in range(1,len(core)+1):
        nxt=v.copy()
        for i,j,w in arcs:
            if i not in v:continue
            val=v[i]+w
            if j not in nxt or nxt[j]<val:
                nxt[j]=val
        if nxt==v:
            assert set(v)==core
            return v,k
        v=nxt
    raise ValueError('strict improvement in pass |core|: positive cycle')

def analyse():
    states,rows=graph(6)
    core,acc=useful(states,rows)
    arcs=[(i,j,adjust(b)) for i in sorted(core) for b,j,t in rows[i] if j in core]
    U,nu=longest(core,arcs,[0])
    V,nv=longest(core,[(j,i,w) for i,j,w in arcs],acc)
    assert U[0]==0 and all(V[i]>=0 for i in acc)
    assert all(U[i]+w<=U[j] and w+V[j]<=V[i] for i,j,w in arcs)
    assert max(U[i] for i in acc)==V[0]==11
    assert max(U[i]+V[i] for i in core)==11
    return states,rows,core,acc,arcs,U,V,nu,nv

def report():
    states,rows,C,F,E,U,V,nu,nv=analyse()
    print('reachable vertices, arcs:',len(states),sum(map(len,rows)))
    print('useful vertices, arcs, acceptors:',len(C),len(E),len(F))
    print('U range, V range',min(U.values()),max(U.values()),min(V.values()),max(V.values()))
    print('stabilization passes',nu,nv,'U[0],V[0]',U[0],V[0])
    print('U+V distribution',sorted(Counter(U[i]+V[i] for i in C).items()))
    print('accepting U distribution',sorted(Counter(U[i] for i in F).items()))
    for d in (6,8):
        mult={i:max(0,U[i]+V[i]-d+1) for i in C}
        print('cutoff',d,'sum of interval sizes',sum(mult.values()),
              'arc upper',sum(mult[i] for i,j,w in E),
              'max multiplicity',max(mult.values()))
    # Deliberate failure: a positive loop on a useful vertex. Test the detector separately.
    try:
        longest({0,1},[(0,1,0),(1,1,1)],[0])
    except ValueError:
        print('positive loop rejected')
    else:raise AssertionError('positive loop escaped')
    assert longest({0,1},[(0,1,0),(1,1,0)],[0])==({0:0,1:0},2)
    print('zero loop allowed')
    print('PASS')
    return states,rows,U,V
if __name__=='__main__':
    states,rows,U,V=report()
    if '--tsv' in sys.argv:
        with open('potentials.tsv','x') as f:
            print('i','mask','left','blocks','finish','U','V',sep='\t',file=f)
            for i,(a,l,blocks) in enumerate(states):
                print(i,a,l,','.join(map(str,blocks)),finish(states[i]),U.get(i),V.get(i),sep='\t',file=f)
