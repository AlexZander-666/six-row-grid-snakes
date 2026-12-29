"""Single-fault variants in memory. Files are never edited by these tests."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify as V
from calibration import raw
from strip import make_band,series
from frontier import graph,finish
from sections import flip
from identities import totals

def controls():
    text=StringIO()
    with redirect_stdout(text):
        g,term,H,F=V.check_graph()
        small=V.exceptions(g,term)
        true=V.vectors(H,F,small)
    table=V.table
    def changed(name):
        data=table(name)
        if name=='numerator.tsv':
            chosen=[v for v in data if v[:4]==['1','2','0','0']]
            assert len(chosen)==1
            chosen[0][3]='1'        # same count at y=1, wrong turn of full column
        return data
    bad=False
    try:
        V.table=changed
        with redirect_stdout(text):
            V.vectors(H,F,small)
    except AssertionError as e:
        assert e.args[0][0]==1,e
        print('changed one numerator exponent without changing y=1: rejected at width 1')
        bad=True
    finally:
        V.table=table
    assert bad
    with redirect_stdout(text):assert true==V.vectors(H,F,small)

    nodes,edges,end,_=make_band()
    # Do not divide by reflection: the leading 59 and 55 both survive.
    assert flip(59)==55 and raw(6,(59,45,55))==raw(6,(55,45,59))==8
    assert list(series(edges,end,3))[-1]=={8:2}
    broken=[[(b,j,t) for b,j,t in row if i or b!=59] for i,row in enumerate(edges)]
    assert list(series(broken,end,3))[-1]=={8:1}
    print('removed exactly one initial label 59: width 3 lost one of two reflected sets')

    # One 4-column segment changes side. Requiring the same side would miss this example.
    word=(59,45,55,16,55,45,59)
    i=0
    positions=[]
    for b in word:
        j,=[j for a,j,t in edges[i] if b==a]
        i=j
        positions.append(j)
    assert i in end and (positions[1],positions[5])==(191,157)
    assert raw(6,word)==18 and sum(b.bit_count() for b in word)==29
    print('odd side change 191 -> 157 at width 7:',word,'area 29, turns 18')

    # For a live terminal, suppressing the virtual-right charge keeps the total but alters y.
    costs={i:0 for i in end}
    f=list(series(edges,end,3))[-1]
    mutant=list(series(edges,costs,3))[-1]
    assert sum(mutant.values())==sum(f.values()) and mutant!=f
    print('dropped only virtual terminal turns: width 3',dict(f),'->',dict(mutant))

    # Small direct check of uncut witnesses at the two ends of the allowed width domain.
    assert small[2]=={4:4,5:4} and small[6]=={8:16,9:16,10:56,11:32,12:16}
    for n,poly in enumerate(series(edges,end,32),1):
        assert (sum(poly.values()) if n not in (2,6) else sum(small[n].values()))==totals(n)
    print('PASS: negative variants distinguished and original calculations restored')
if __name__=='__main__':controls()
