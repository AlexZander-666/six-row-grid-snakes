"""Cut at the two branching vertices in each 22-component and at one mirror pair
of the 8-cycle. Sum actual labelled segments, reusing (not halving) reflected tails.
"""
from collections import Counter,defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from strip import make_band,components
from frontier import graph

def flip(b):
    return int(f'{b:06b}'[::-1],2)

def mirror(s):
    a,l,p=s
    return flip(a),flip(l),tuple(sorted(flip(g) for g in p))

def segments():
    states,_=graph(6)
    pairs,rows,F,_=make_band()
    vertices=[(states[i],z) for i,z in pairs]
    where={q:j for j,q in enumerate(vertices)}
    R=[where[mirror(s),z] for s,z in vertices]
    assert R[0]==0 and all(R[R[i]]==i for i in range(len(R)))
    for i,row in enumerate(rows):
        assert F.get(i)==F.get(R[i])
        assert sorted((flip(b),R[j],t) for b,j,t in row)==sorted(rows[R[i]])
    ports={}
    cycles=[]
    for c in components(rows):
        if len(c)==1:
            i=next(iter(c))
            assert all(j!=i for b,j,t in rows[i])
            continue
        indeg=Counter(j for i in c for b,j,t in rows[i] if j in c)
        outdeg=Counter(i for i in c for b,j,t in rows[i] if j in c)
        assert {R[i] for i in c}==c
        if len(c)==22:
            cut=sorted(i for i in c if outdeg[i]==2)
            assert len(cut)==2 and sum(outdeg.values())==24
            assert cut==sorted(i for i in c if indeg[i]==2)
            assert [vertices[i][0] for i in cut]==[(45,37,(13,32)),(45,41,(1,44))]
            label='A'+str(vertices[cut[0]][1])
        else:
            assert len(c)==8 and sum(outdeg.values())==8
            cut=sorted(i for i in c if vertices[i][0][0] in (21,42))
            assert len(cut)==2 and {vertices[i][1] for i in cut}=={1}
            label='B'
        assert label not in ports and R[cut[0]]==cut[1]
        ports[label]=cut
        cycles.append((min(c),len(c),sum(outdeg.values()),label,cut))
    assert sorted(ports)==['A3','A4','A5','A6','B']
    target={v:key for key,vs in ports.items() for v in vs}
    assert set(target).isdisjoint(F)
    groups={'S':[0],**ports}
    # Each DFS path carries actual vertices and labels, never just a residue class.
    # On hitting another marked vertex we stop immediately.
    covered=set()
    ans={}
    lengths={}
    examples={}
    for label,starts in groups.items():
        by_source=[]
        for start in starts:
            stats=Counter()
            stack=[(start,(),(),0)]
            while stack:
                i,path,word,k=stack.pop()
                covered.add(i)
                if word and i in target:
                    key=target[i],len(word),k
                    stats[key]+=1
                    examples.setdefault((start,key),(i,word))
                    continue
                assert i not in path, ('uncut cycle',i,path)
                if i in F:
                    key='T'+str(pairs[i][1]-8),len(word),k+F[i]
                    assert (len(word)+pairs[start][1])%4==int(key[0][1])
                    stats[key]+=1
                    examples.setdefault((start,key),(i,word))
                for b,j,t in rows[i]:
                    stack.append((j,path+(i,),word+(b,),k+t))
            by_source.append(stats)
        assert all(x==by_source[0] for x in by_source)
        ans[label]=by_source[0]
        lengths[label]=max(n for d,n,t in ans[label])
    assert len(covered)==len(rows)
    for label in ports:
        loop={(n,t):v for (d,n,t),v in ans[label].items() if d==label}
        assert loop==({(4,6):1} if label=='B' else {(4,10):1,(8,12):1}), (label,loop)
    return cycles,ports,ans,examples

def write(cycles,ports,ans,examples):
    with open('segments.tsv','x') as f:
        print('source','target','width','turns','count','from_vertex','to_example','example_masks',sep='\t',file=f)
        for s,w in ans.items():
            start=0 if s=='S' else ports[s][0]
            for (d,n,t),v in sorted(w.items()):
                end,word=examples[start,(d,n,t)]
                print(s,d,n,t,v,start,end,','.join(map(str,word)),sep='\t',file=f)

def report(cycles,ports,ans,examples):
    print('components:',cycles)
    count=0
    for s,w in ans.items():
        print('from',s, 'support',len(w),'total',sum(w.values()))
        count+=len(w)
        out=defaultdict(Counter)
        for (d,n,t),v in w.items():out[d][n]+=v
        for d,vec in sorted(out.items()):
            print('  to',d,'at y=1:',sorted(vec.items()))
            if s==d:
                v=ports[s][0]
                for m,n,t in sorted(w):
                    if m==s:print('   ',(v,n,t),'->',examples[v,(m,n,t)])
    print('total terms',count)
    print('PASS: reflection, first-hit enumeration, coverage, loops')
if __name__=='__main__':
    data=segments()
    report(*data)
    if '--tsv' in sys.argv:write(*data)
