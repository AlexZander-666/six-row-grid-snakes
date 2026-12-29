"""Check the exact Fibonacci/Lucas expressions by coefficientwise cross multiplication.
All polynomials have integer coefficients in order of increasing power.
"""
from pathlib import Path
from csv import reader
ROOT=Path(__file__).resolve().parent

def clean(a):
    v=list(a)
    while v and v[-1]==0:v.pop()
    return v

def add(*polys):
    v=[0]*max(map(len,polys))
    for a in polys:
        for k,x in enumerate(a):v[k]+=x
    return clean(v)

def mul(*polys):
    a=[1]
    for b in polys:
        c=[0]*(len(a)+len(b))
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]+=x*y
        a=clean(c)
    return a

def diff(a):
    return [j*a[j] for j in range(1,len(a))]

d=[1,-1,-1]
f=[0,1]
l=[2,-1]

def moment(a):
    # u * (a/d)' times d^2
    return mul([0,1],add(mul(diff(a),d),mul([-1],a,diff(d))))

def exact():
    algebra=[
        add(mul([32],moment(l)),mul([-46],l,d),mul([122],f,d),mul([92,-76,-8],d,d)),
        add(mul([20],moment(f)),mul([-56],f,d),mul([16],l,d),mul([-31,24],d,d)),
        add(mul([0,8],l),mul([8,120],d)),
        add([10],mul([-8],d))]
    read=[[] for j in range(4)]
    with (ROOT/'numerator.tsv').open() as h:
        rows=reader(h,delimiter='\t')
        next(rows)
        for row in rows:
            j,r,k,t,c=map(int,row)
            assert r==[2,2,1,1][j]
            read[j]=add(read[j],[0]*k+[c])
    assert algebra==read
    for j,a in enumerate(algebra):
        m,n=0,0
        for c in a[::-1]:
            m,n=c+n,m-n      # r^2=1-r
        print('j',j,'p_j',a,'mod 1-u-u^2:',m,n)
        assert (m,n)==[(160,-160),(-20,60),(-8,24),(10,0)][j]
    print('PASS: all rational identities incl. exceptions')

def totals(n):
    assert n>=1
    if n in (1,2,3,4,5,6,8):return {1:1,2:8,3:2,4:32,5:4,6:136,8:168}[n]
    q,j=divmod(n,4)
    a,b=0,1
    for _ in range(q):
        a,b=b,a+b
    ell=2*b-a
    return [(32*q-46)*ell+122*a,16*ell+(20*q-56)*a,8*(3*a-b),10*b][j]

def finite():
    expected=[1,8,2,32,4,136,10,168,32,8,20,444,72,24,30,940,
              184,32,50,1864,396,56,80,3604,800,88,130,6748,1556,144,210,12432]
    assert [totals(i) for i in range(1,33)]==expected
    print('PASS: explicit totals match 32 terms including all exceptions')

if __name__=='__main__':
    exact()
    finite()
