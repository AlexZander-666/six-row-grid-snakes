"""Compare *every* actual prefix/last-mask key with a separate cell-graph test.
No profile, cut, component update or turn formula from frontier is used in raw().
"""
from itertools import product
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frontier import START, DONE, step, finish, edges

@lru_cache(None)
def neighbors(h,w):
    out = []
    for j in range(w):
        for i in range(h):
            out.append(tuple(1 << (y*h+x) for x,y in
                  ((i-1,j),(i+1,j),(i,j-1),(i,j+1)) if 0<=x<h and 0<=y<w))
    return out

def raw(h,word):
    board = sum(m << (h*j) for j,m in enumerate(word))
    if not board:
        return None
    adj = neighbors(h,len(word))
    reached = frontier = board & -board
    degree_sum = bends = 0
    while frontier:
        bit = frontier & -frontier
        frontier ^= bit
        i = bit.bit_length()-1
        ns = [v for v in adj[i] if board & v]
        d = len(ns)
        if d > 2:
            return None
        degree_sum += d
        if d == 2:
            bends += (ns[0].bit_length()+ns[1].bit_length() != 2*bit.bit_length())
        for v in ns:
            if not (v & reached):
                reached |= v
                frontier |= v
    return bends if reached == board and degree_sum == 2*(board.bit_count()-1) else None

def walk(word, variant='normal'):
    # A list, never a set, even when the end labels and the scores coincide.
    paths = [(START,0)]
    for b in word:
        paths = [(v,z+t) for s,z in paths for v,t in edges(s,b,variant)]
    return [z+finish(s) for s,z in paths if finish(s) is not None]

def keycheck(h,w):
    good = 0
    total = 1 << (h*w)
    # Save the best area only AFTER comparing individual words, ties kept.
    at = Counter()
    missing = Counter()
    duplicated = Counter()
    winners = {}
    first_dup = first_miss = tie = None
    for pre in product(range(1<<h),repeat=w-1):
        accepted = {}
        for b in range(1<<h):
            key = pre + (b,)
            t = raw(h,key)
            normal = walk(key)
            assert normal == ([] if t is None else [t]), (key,t,normal)
            if t is None:
                continue
            good += 1
            size = sum(x.bit_count() for x in key)
            at[size,t] += 1
            accepted.setdefault(b.bit_count(),[]).append((b,t))
            omit = walk(key,'omit')
            extra = walk(key,'extra')
            assert omit in ([],[t]) and extra in ([t],[t,t]), (key,t,omit,extra)
            if not omit:
                missing[size,t] += 1
                if first_miss is None or first_miss[0] < size:
                    first_miss = (size,key,t)
            if len(extra)==2:
                duplicated[size,t] += 1
                if first_dup is None:
                    first_dup = (size,key,t)
            if len(winners.get(size,[]))<3:
                winners.setdefault(size,[]).append(key)
        if accepted and len(accepted[max(accepted)])>1:
            group = accepted[max(accepted)]
            score = sum(x.bit_count() for x in pre) + max(accepted)
            if tie is None or score > tie[0]:
                tie = (score,pre,group)
    best = max(a for a,t in at)
    newbest = max(a for a,t in at if at[a,t] > missing[a,t])
    print('h,w',h,w,'keys',total,'accepted',good,'rejected',total-good,
          'bad keys',0,'max',best,'turn hist',{t:c for (a,t),c in sorted(at.items()) if a==best})
    print('examples',winners[best], 'tied last masks',tie)
    print('omit max',newbest,'lost',sum(missing.values()), 'max lost example',first_miss,
          'extra twice',sum(duplicated.values()),'first',first_dup)
    if (h,w)==(3,6):
        assert (best,newbest)==(14,13)
    if (h,w)==(6,1):
        assert best==6 and winners[6]==[(63,)] and at[6,0]==1
    if w>1:
        assert tie and first_dup
    return at

def local_controls():
    # Active nonempty predecessor, last mask connected, can be extended by 1 again.
    for word,expected in [((1,1),0),((1,1,1),0),((1,3),1),((3,1),1),
                          ((0,1,3,0),1),((3,3),None),((1,0,1),None),
                          ((2,7),None),((0,),None),((4,),0)]:
        assert raw(6,word)==expected and walk(word)==([] if expected is None else [expected])
    assert walk((1,1),'extra')==[0,0]
    assert walk((1,1),'omit')==[0]
    assert all(walk((2,b)) == [1] for b in (3,6))
    print('continued (1,1) -> (1,1,1); extra',walk((1,1),'extra'),
          'ties (2,3),(2,6)',walk((2,3)),walk((2,6)))

if __name__=='__main__':
    local_controls()
    keycheck(6,1)
    keycheck(6,2)
    a=keycheck(3,6)
    b=keycheck(6,3)
    assert a==b
    print('PASS: all keyed tests and transpose histograms')
