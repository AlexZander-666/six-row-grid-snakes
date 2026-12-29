"""Standalone certificate checker. Python standard library only.
No import of a generator, no cached graph or conjectural period.
The complete rectangular cell graph is rebuilt for each representative
and each possible next column. Run without -O.
"""
from collections import Counter,defaultdict,deque
from pathlib import Path
import sys,csv
root=Path(__file__).resolve().parent
assert __debug__
if not __debug__:raise RuntimeError('verification requires assertions')

def table(name):
    with (root/name).open() as r:
        reader=csv.reader(r,delimiter='\t')
        next(reader)
        return list(reader)

S=(0,0,())
D=(0,0,(0,))

def mask(seq):return sum(2**i for i in seq)

def geom(word):
    """Return canonical profile, paid bends and optional final bends.
    Unlike the generator: construct all neighbours, all connected components,
    and all turns of the actual prefix from scratch, without a cut update.
    """
    sites={(i,c) for c,v in enumerate(word) for i in range(6) if v>>i&1}
    if not sites:return S,0,None
    edges={u:set() for u in sites}
    for i,c in sites:
        for v in ((i-1,c),(i+1,c),(i,c-1),(i,c+1)):
            if v in sites:edges[i,c].add(v)
    if any(len(nb)>2 for nb in edges.values()):return
    components=[]
    todo=sites.copy()
    while todo:
        group={todo.pop()}
        stack=list(group)
        while stack:
            for v in edges[stack.pop()]:
                if v not in group:
                    group.add(v)
                    todo.remove(v)
                    stack.append(v)
        if sum(len(edges[v]) for v in group)!=2*len(group)-2:return
        components.append(group)
    bends=set()
    for u,nb in edges.items():
        if len(nb)==2:
            a,b=nb
            if a[0]!=b[0] and a[1]!=b[1]:bends.add(u)
    col=len(word)-1
    front=[{v for v in group if v[1]==col} for group in components]
    if any(all(len(edges[v])==2 for v in g) for g in front):
        if len(components)!=1:return
        return D,len(bends),0
    blocks=tuple(sorted(mask(i for i,j in g) for g in front))
    contact=mask(i for i in range(6) if (i,col) in sites and (i,col-1) in sites)
    paid=sum(j!=col for i,j in bends)
    return (word[-1],contact,blocks),paid,(len(bends)-paid if len(blocks)==1 else None)

def all_profiles():
    todo=deque([S])
    words={S:()}
    g={}
    term={}
    while todo:
        u=todo.popleft()
        prefix=words[u]
        own,was,last=geom(prefix)
        assert own==u
        if last is not None:term[u]=last
        g[u]=[]
        # Reverse order to avoid matching the generator's BFS representatives by design.
        for b in range(63,-1,-1):
            val=geom(prefix+(b,))
            if val is None:continue
            v,now,final=val
            assert now>=was
            if v not in words:
                words[v]=prefix+(b,)
                todo.append(v)
            assert final==geom(words[v])[2]
            g[u].append((v,b,now-was))
    return g,term

def access(rel,initial):
    a=set(initial)
    stack=list(a)
    while stack:
        for j in rel[stack.pop()]:
            if j not in a:
                a.add(j)
                stack.append(j)
    return a

def check_graph():
    g,term=all_profiles()
    rev=defaultdict(set)
    for i,row in g.items():
        for j,b,t in row:rev[j].add(i)
    good=access(rev,term)
    print('full cell rebuild:',len(g),'profiles',sum(map(len,g.values())),'arcs',len(good),'useful')
    assert len(g)==471 and sum(map(len,g.values()))==4795 and len(term)==140 and len(good)==403
    key={}
    U,V={},{}
    for k,a,l,P,f,u,v in table('potentials.tsv'):
        s=(int(a),int(l),tuple(map(int,P.split(','))) if P else ())
        assert s in g and str(term.get(s))==f and int(k) not in key
        key[int(k)]=s
        if s in good:
            U[s],V[s]=int(u),int(v)
        else:assert u==v=='None'
    assert len(key)==len(g) and set(key.values())==set(g)
    assert U[S]==0 and all(V[i]>=0 for i in term)
    assert max(U[i] for i in term)==V[S]==11
    # Tight paths are certificates of actual maximality. This never runs Bellman-Ford.
    fr,ba=defaultdict(set),defaultdict(set)
    ne=0
    for s in good:
        assert U[s]+V[s]<=11
        for v,b,t in g[s]:
            if v not in good:continue
            ne+=1
            w=4*bin(b).count('1')-15
            assert U[v]>=U[s]+w and V[s]>=V[v]+w
            if U[v]==U[s]+w:fr[s].add(v)
            if V[s]==V[v]+w:ba[v].add(s)
    assert ne==4012
    assert access(fr,[S])==good==access(ba,[s for s in term if V[s]==0])
    print('tight incoming/outgoing witnesses for all',len(good),'states, checked',ne,'edges')
    # Independent forward search: prune only by the suffix bound, no interval list.
    band={}
    start=(S,0)
    todo={start}
    ends={}
    while todo:
        h=todo.pop()
        s,z=h
        assert z<=U[s] and z+V[s]>=8
        if s in term and z>=8:
            assert z<=11
            ends[h]=term[s]
        row=[]
        for v,b,t in g[s]:
            z1=z+4*bin(b).count('1')-15
            if v in good and z1+V[v]>=8:
                dest=(v,z1)
                row.append((dest,b,t))
                if dest!=h and dest not in band:todo.add(dest)
        band[h]=row
    ref={}
    for j,i,z,f in table('states.tsv'):
        pair=(key[int(i)],int(z))
        assert pair in band and str(ends.get(pair))==f and int(j) not in ref
        ref[int(j)]=pair
    assert len(ref)==len(band) and set(ref.values())==set(band) and ref[0]==start
    listed=Counter((ref[int(i)],int(b),ref[int(j)],int(t)) for i,b,j,t in table('edges.tsv'))
    actual=Counter((i,b,j,t) for i,row in band.items() for j,b,t in row)
    assert listed==actual and len(band)==251 and sum(actual.values())==423 and len(ends)==23
    print('forward band:',len(band),'states',sum(actual.values()),'labelled edges',len(ends),'terminals, exact multiset match')
    return g,term,band,ends

def exceptions(g,term):
    # Full area and turn distributions (no maxima taken at intermediate layers).
    d={S:Counter({(0,0):1})}
    ans={}
    for n in range(1,7):
        cur=defaultdict(Counter)
        for i,p in d.items():
            for j,b,t in g[i]:
                a=bin(b).count('1')
                dest=cur[j]
                for (m,k),v in p.items():dest[m+a,k+t]+=v
        d=cur
        total=Counter()
        for i,p in d.items():
            if i in term:
                for (m,k),v in p.items():total[m,k+term[i]]+=v
        sz=max(a for a,t in total)
        f={t:v for (a,t),v in total.items() if a==sz}
        print('n',n,'full distribution total',sum(total.values()),'max',sz,'turns',sorted(f.items()))
        assert sz==[6,9,14,17,21,24][n-1]
        ans[n]=f
    return ans

def plus(target,poly,shift=0,times=1):
    for t,c in poly.items():
        target[t+shift]+=times*c

def vectors(band,ends,small):
    # Plain suffix counts G_m, without polynomial forcing.
    # D^2 G at width 25 uses only widths 9,13,17,21,25.
    w={i:({ends[i]:1} if i in ends else {}) for i in band}
    coeff=[]
    saved={}
    for n in range(26):
        if n>=9 and n%4==1:saved[n]=w
        if n in (2,6):
            assert not w[S,0]
            coeff.append(small[n])
        else:
            coeff.append(w[S,0])
            if n in small:assert w[S,0]==small[n]
        if n==25:break
        out={}
        for i,row in band.items():
            z=Counter()
            for j,b,t in row:plus(z,w[j],t)
            out[i]=dict(z)
        w=out
    # 1 - 2 x^4 y^10 + x^8 (y^20-2 y^12) + 2 x^12 y^22 + x^16 y^24
    d2=((0,0,1),(4,10,-2),(8,20,1),(8,12,-2),(12,22,2),(16,24,1))
    d1=((0,0,1),(4,10,-1),(8,12,-1))
    for i in band:
        out=Counter()
        for k,t,c in d2:plus(out,saved[25-k][i],t,c)
        assert not any(out.values()),('nonzero tail at state',i)
    print('independent suffix counts: all 251 rows of degree 25 vanish after D^2')
    # The series satisfies the matrix recurrence for every later width.
    # Check D^2 F at every earlier width against the proposed formula.
    proposed=Counter()
    for j,r,q,t,c in table('numerator.tsv'):
        j,r,q,t,c=map(int,(j,r,q,t,c))
        assert 0<=j<=3 and r==(2 if j<2 else 1) and q>=0 and t>=0 and c
        idx=(j,r,q,t)
        assert idx not in proposed
        proposed[idx]=c
    expanded=Counter()
    for (j,r,q,t),c in proposed.items():
        for k,a,w in (((0,0,1),) if r==2 else d1):
            expanded[4*q+j+k,t+a]+=w*c
    assert all(n<=24 or not c for (n,t),c in expanded.items())
    for n in range(26):
        val=Counter()
        for k,t,c in d2:
            if n>=k:plus(val,coeff[n-k],t,c)
        expected={a:c for (m,a),c in expanded.items() if n==m and c}
        assert {a:c for a,c in val.items() if c}==expected,(n,val,expected)
    totals=Counter()
    for (j,r,q,t),c in proposed.items():totals[j,q]+=c
    expected=[[0,32,104,76,-52,-92,-8],[1,2,23,6,17,24],[8,128,-136,-120],[2,8,8]]
    assert {(j,q):x for j,l in enumerate(expected) for q,x in enumerate(l) if x}=={k:c for k,c in totals.items() if c}
    assert [sum(coeff[n].values()) for n in range(2,11)]==[8,2,32,4,136,10,168,32,8]
    print('all',len(proposed),'reduced numerator terms, every width, all four specializations checked')
    return proposed

def check():
    g,term,band,ends=check_graph()
    small=exceptions(g,term)
    N=vectors(band,ends,small)
    print('PASS: standalone checker complete')
    return N
if __name__=='__main__':check()
