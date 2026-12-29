"""Exact bivariate arithmetic, port factorisation, and a polynomial residual
identity on the entire 251-state transfer. No symbolic packages needed.
"""
from collections import defaultdict,Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from strip import make_band,uncut
from sections import segments

class Poly(dict):
    def __init__(self,d=()):
        super().__init__((k,v) for k,v in dict(d).items() if v)
    def __add__(self,b):
        t=Counter(self)
        t.update(b)
        return Poly(t)
    def __sub__(self,b):
        t=Counter(self)
        t.subtract(b)
        return Poly(t)
    def __mul__(self,b):
        t=Counter()
        for (i,j),v in self.items():
            for (k,l),w in b.items():
                t[i+k,j+l]+=v*w
        return Poly(t)
    def coeff(self,n):
        return {t:v for (m,t),v in self.items() if m==n}
    def total(self):
        t=Counter()
        for (i,j),v in self.items():t[i]+=v
        return {i:v for i,v in sorted(t.items()) if v}
    def part(self,j):
        return Poly({(n,t):v for (n,t),v in self.items() if n%4==j})

def p(i=0,j=0,c=1):return Poly({(i,j):c})

D=p()-p(4,10)-p(8,12)
E=p()-p(4,6)
R=Poly({(2,4):4,(2,5):4,(6,8):16,(6,9):16,(6,10):56,(6,11):32,(6,12):16})

def from_cuts():
    _,_,data,_=segments()
    blocks=defaultdict(Poly)
    for s,items in data.items():
        for (d,n,t),v in items.items():
            blocks[s,d]=blocks[s,d]+p(n,t,v)
    # Check support exhaustively before using the smaller expression.
    supp={'S':{'A3','A4','A5','A6','B','T0','T1'},
          'A3':{'A3','T0'},'A4':{'A4','T0','T1'},
          'A5':{'A3','A5','T0','T1','T2'},
          'A6':{'A3','A4','A6','T0','T1','T2','T3'},
          'B':{'A3','B','T0'}}
    assert set(blocks)=={(s,d) for s,ds in supp.items() for d in ds}
    h=blocks
    for a in ('A3','A4','A5','A6'):assert p()-h[a,a]==D
    assert p()-h['B','B']==E
    K=h['A3','T0']
    O=h['A4','T0']
    J=h['A5','T0']
    A=h['A6','T0']
    L=h['A5','A3']
    M=h['A6','A3']
    assert K==h['A4','T1']==h['A5','T2']==h['A6','T3']
    assert O==h['A5','T1']==h['A6','T2']
    assert J==h['A6','T1'] and L==h['A6','A4']
    assert h['B','T0']==p(2,2)*K and h['B','A3']==p(6,12)
    assert D*h['B','T0']+h['B','A3']*K==E*p(2,2)*(p()+p(4,6))*K
    C=h['S','T0']+h['S','T1']
    a3,a4,a5,a6,b=(h['S',k] for k in ('A3','A4','A5','A6','B'))
    Z0=C+R
    Z1=a3*K+a4*(O+K)+a5*(J+O+K)+a6*(A+J+O+K)+b*p(2,2)*(p()+p(4,6))*K
    Z2=a5*L*K+a6*(M*K+L*(O+K))
    assert all(v>0 for z in (Z0,Z1,Z2) for v in z.values())
    powers=[]
    for j in range(4):
        r=max(i for i,z in enumerate((Z0,Z1,Z2)) if z.part(j))
        powers.append(r)
        print('j',j,'highest denominator power',r,'top series at y=1 (u=x^4 coefficients)',
              sorted(((n-j)//4,c) for n,c in (Z0,Z1,Z2)[r].part(j).total().items()))
    assert powers==[2,2,1,1]
    Q0=Z0*D*D+Z1*D+Z2
    Q1=Z0*D+Z1
    reduced=[(Q0 if i<2 else Q1).part(i) for i in range(4)]
    assert Q0==reduced[0]+reduced[1]+(reduced[2]+reduced[3])*D
    return Q0,reduced,(Z0,Z1,Z2)

def residual(rows,end,den,max_steps=32):
    # W_n = M W_(n-1) + [x^n]den * f for all vertices, with W_(-1)=0.
    hist=[]
    result={}
    prev=[{} for _ in rows]
    for n in range(max_steps+1):
        layer=[]
        term=den.coeff(n)
        for i,row in enumerate(rows):
            c=Counter()
            if i in end:
                for t,v in term.items():c[t+end[i]]+=v
            for b,j,t in row:
                for r,v in prev[j].items():c[t+r]+=v
            layer.append({t:v for t,v in c.items() if v})
        hist.append(sum(bool(u) for u in layer))
        result.update({(n,t):v for t,v in layer[0].items()})
        if n>=max(a for a,t in den) and not any(layer):
            return Poly(result),hist
        prev=layer
    raise AssertionError(('unresolved polynomial tail',hist))

def check():
    numerator,reds,z=from_cuts()
    for j,Q in enumerate(reds):
        print('j',j,'reduced numerator in u at y=1',
              sorted(((n-j)//4,v) for n,v in Q.total().items()),'bivariate terms',len(Q))
    print('numerator size',len(numerator),'degrees',max(i for i,j in numerator),max(j for i,j in numerator))
    pairs,rows,end,meta=make_band()
    W,h=residual(rows,end,D*D)
    print('nonzero residual rows n=0..',len(h)-1,h)
    assert W+R*D*D==numerator
    for n,(sz,t) in enumerate(uncut(6),1):
        if n in (2,6):assert R.coeff(n)==t
    print('PASS: full vector vanishes after last forcing, start row equals cut formula')
    return numerator,reds,z

if __name__=='__main__':
    N,reds,z=check()
    if '--tsv' in sys.argv:
        with open('numerator.tsv','x') as f:
            print('j','power_D','power_u','power_y','coefficient',sep='\t',file=f)
            for j,Q in enumerate(reds):
                for (n,t),v in sorted(Q.items()):
                    print(j,2 if j<=1 else 1,(n-j)//4,t,v,sep='\t',file=f)
        with open('positive.tsv','x') as f:
            print('power_D','power_x','power_y','coefficient',sep='\t',file=f)
            for i,Z in enumerate(z):
                for (n,t),v in sorted(Z.items()):
                    print(i,n,t,v,sep='\t',file=f)
