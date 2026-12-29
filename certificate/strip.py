"""Construct the finite transfer. No guessed width, period, or deletion of tied labels.
The states and rows returned by make_band are indexed from zero.
"""
from collections import Counter,defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frontier import graph,finish
from bounds import analyse,adjust,reach

def make_band():
    states,rows,C,F,E,U,V,_,_=analyse()
    pairs=[(i,z) for i in sorted(C) for z in range(8-V[i],U[i]+1)]
    pos={q:k for k,q in enumerate(pairs)}
    edges=[[] for q in pairs]
    forward=[[] for q in pairs]
    reverse=[[] for q in pairs]
    acc={}
    for k,(i,z) in enumerate(pairs):
        if i in F and 8<=z<=11:
            acc[k]=finish(states[i])
        for b,j,t in rows[i]:
            target=(j,z+adjust(b))
            if target in pos:
                v=pos[target]
                edges[k].append((b,v,t))
                forward[k].append(v)
                reverse[v].append(k)
    root=pos[0,0]
    A=reach(forward,[root])
    B=reach(reverse,acc)
    H=sorted(A&B)
    labels={k:j for j,k in enumerate(H)}
    newedges=[[(b,labels[v],t) for b,v,t in edges[k] if v in labels] for k in H]
    end={labels[k]:t for k,t in acc.items() if k in labels}
    meta=(len(pairs),sum(map(len,edges)),len(A),len(B),len(acc))
    assert labels[root]==0 and 0 not in end
    return [pairs[k] for k in H],newedges,end,meta

def components(rows):
    adj=[[v for b,v,t in row] for row in rows]
    R=[reach(adj,[i]) for i in range(len(rows))]
    comp=[]
    unseen=set(range(len(rows)))
    while unseen:
        k=min(unseen)
        c={j for j in R[k] if k in R[j]}
        comp.append(c)
        unseen-=c
    return comp

def largest(rows,end,n):
    """Only for small exceptions or independent finite comparisons.
    At each state all ties of the same area are kept, including duplicate scores.
    """
    v={0:(0,Counter({0:1}))}
    for k in range(1,n+1):
        w={}
        for i,(size,poly) in v.items():
            for b,j,t in rows[i]:
                cand=size+b.bit_count()
                if j not in w or w[j][0]<cand:
                    w[j]=(cand,Counter())
                if w[j][0]==cand:
                    dst=w[j][1]
                    for a,c in poly.items():
                        dst[a+t]+=c
        v=w
        best=max(v[i][0] for i in end if i in v)
        ans=Counter()
        for i,t in end.items():
            if i in v and v[i][0]==best:
                for a,c in v[i][1].items():
                    ans[a+t]+=c
        yield best,ans

def uncut(n):
    states,rows=graph(6)
    end={i:finish(s) for i,s in enumerate(states) if finish(s) is not None}
    return largest(rows,end,n)

def series(rows,end,n):
    """All paths with coefficients, no max step."""
    v={0:Counter({0:1})}
    for k in range(1,n+1):
        w=defaultdict(Counter)
        for i,poly in v.items():
            for b,j,t in rows[i]:
                target=w[j]
                for a,c in poly.items():
                    target[a+t]+=c
        v=w
        ans=Counter()
        for i,t in end.items():
            if i in v:
                for a,c in v[i].items():
                    ans[a+t]+=c
        yield ans

def area(n):
    if n<=6:return (0,6,9,14,17,21,24)[n]
    return 15*(n//4)+(2,6,10,14)[n%4]

def check():
    pairs,rows,end,meta=make_band()
    print('raw band V,E,forward,backward,F:',meta)
    print('trim V,E,F:',len(rows),sum(map(len,rows)),len(end))
    print('terminal z:',sorted(Counter(pairs[k][1] for k in end).items()))
    print('max turn increment',max(t for row in rows for b,j,t in row))
    print('max terminal turns',max(end.values()))
    comp=components(rows)
    print('components by order:',sorted(Counter(map(len,comp)).items()))
    for c in comp:
        moves=[(i,j,b,t) for i in sorted(c) for b,j,t in rows[i] if j in c]
        if moves:
            print('nontrivial component',min(c),'V',len(c),'E',len(moves),
                  'turns',sum(t for i,j,b,t in moves),'internal outdegree',
                  sorted(Counter(Counter(i for i,j,b,t in moves).values()).items()))
            if len(moves)<35:print(' internal (i,j,b,t)',moves)
    # Blondin Masse, Goupil, Lapointe 2014, Table 2, h=6:
    old=[8,2,32,4,136,10,168,32,8]
    for n,((sz,f),a) in enumerate(zip(uncut(32),series(rows,end,32)),1):
        assert sz==area(n),(n,sz)
        if 2<=n<=10:assert sum(f.values())==old[n-2],(n,f)
        if n in (2,6):
            assert not a
        else:
            assert a==f,(n,a,f)
        print(n,sz,sum(f.values()),sorted(f.items()) if n<=16 else '')
    print('PASS: all turn coefficients vs. uncut to 32, 2014 totals to 10')
    return pairs,rows,end

def write(pairs,rows,end):
    with open('states.tsv','x') as f:
        print('vertex','profile','score','finish',sep='\t',file=f)
        for j,(i,z) in enumerate(pairs):
            print(j,i,z,end.get(j),sep='\t',file=f)
    with open('edges.tsv','x') as f:
        print('source','mask','target','turns',sep='\t',file=f)
        for i,row in enumerate(rows):
            for b,j,t in row:
                print(i,b,j,t,sep='\t',file=f)
if __name__=='__main__':
    band=check()
    if '--tsv' in sys.argv:write(*band)
