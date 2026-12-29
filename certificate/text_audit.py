"""Check the mathematical witness strings and length data printed in the article."""
from pathlib import Path
import sys,csv,re,ast
from collections import defaultdict,Counter
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d))
from replay import article
from calibration import raw
from sections import flip
from strip import area

def read(name):
    return list(csv.reader((d/name).open(),delimiter='\t'))[1:]
def walk(es,u,seq):
    t=0
    for b in seq:
        u,c=es[u,b]
        t+=c
    return u,t
def check(textfile):
    article(textfile)
    text=textfile.read_text()
    f={int(i):(int(z),int(h)) for i,old,z,h in read('states.tsv') if h!='None'}
    es={(int(i),int(b)):(int(j),int(t)) for i,b,j,t in read('edges.tsv')}
    assert len(es)==423
    ports={a:tuple(map(int,ab.split(','))) for a,ab in re.findall(r'\|\$(A_[3456]|B)\$\|([0-9]+,[0-9]+)\|',text)}
    assert len(ports)==5
    sec=text.split('例如从每个')[1].split('**全部宽度')[0]
    words=[tuple(map(int,a.split(','))) for a in re.findall(r'\$\(([0-9,]+)\)\$',sec)]
    assert len(words)==3
    for name,(a,b) in ports.items():
        for i,j,ref in [(a,b,False),(b,a,True)]:
            def adjust(w):return tuple(map(flip,w)) if ref else w
            if name=='B':
                assert walk(es,i,adjust(words[2]))==(j,6)
            else:
                assert walk(es,i,adjust(words[0]))==(j,10)
                assert walk(es,i,adjust(words[1]))==(i,12)
    trials=0
    for j,pre,key,tail,width in re.findall(r'^\|([0-3])\|\$\(([0-9,]+)\)\$\|\$(A_[3456])\$\|\$\(([0-9]+)\)\$\|([0-9]+)\|$',text,re.M):
        w=tuple(map(int,pre.split(',')))
        a,b=ports[key]
        for k in range(3):
            u,t=walk(es,0,w)
            assert u in (a,b)
            last=int(tail) if u==a else flip(int(tail))
            seq=w+(last,)
            v,t=walk(es,0,seq)
            assert len(seq)==int(width)+4*k and f[v][0]==8+int(j)
            assert raw(6,seq)==t+f[v][1]
            assert sum(x.bit_count() for x in seq)==area(len(seq))
            w+=tuple(map(flip,words[0])) if u==b else words[0]
            trials+=1
    assert trials==12
    print('PASS: both orientations of all return paths and',trials,'actual attainment strings')
    hist=ast.literal_eval((d/'rational.log').read_text().split('25 [')[1].split(']')[0])
    vals=tuple(map(int,text.split('非零行数依次为')[1].split('$Q$')[0].split()))
    assert hist==vals
    print('PASS: all 26 residual support sizes')
    agg=defaultdict(Counter)
    for s,b,m,t,w,i,last,masks in read('segments.tsv'):
        seq=tuple(map(int,masks.split(',')))
        assert len(seq)==int(m)
        j,paid=walk(es,int(i),seq)
        assert j==int(last)
        if b.startswith('T'):
            assert f[j][0]==8+int(b[1]) and f[j][1]+paid==int(t)
        else:
            assert j in ports[b.replace('A','A_')] and paid==int(t)
        agg[s,b][int(m)]+=int(w)
    one={1:1,5:2}
    two={8:2}
    three={3:1,7:2}
    cross={6:2,10:4}
    want={('S','A3'):{3:4,7:30,11:22},('S','A4'):{4:2,8:4},('S','A5'):{9:4},('S','A6'):{2:2,6:4},('S','B'):{5:8,9:4},('S','T0'):{4:16,8:36,12:8},('S','T1'):{1:1,9:8},('A3','T0'):one,('A4','T0'):two,('A4','T1'):one,('A5','T0'):three,('A5','T1'):two,('A5','T2'):one,('A5','A3'):cross,('A6','A3'):{5:6,9:10,13:2},('A6','A4'):cross,('A6','T0'):{2:6,6:17,10:11},('A6','T1'):three,('A6','T2'):two,('A6','T3'):one,('B','B'):{4:1},('B','A3'):{6:1},('B','T0'):three}
    for a in ['A3','A4','A5','A6']:want[a,a]={4:1,8:1}
    assert agg==want
    print('PASS: 107 segment witnesses and all',len(agg),'length polynomials')
if __name__=='__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else d/'CANDIDATE.md')
