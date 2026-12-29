"""Exercise every reachable profile with one actual (shortest) history and every final mask."""
from collections import Counter, defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from calibration import raw,walk
from frontier import graph,START,DONE,finish,step,edges

def check(h):
    states,rows = graph(h)
    reps = {0:()}
    for i,row in enumerate(rows):
        for b,k,z in row:
            reps.setdefault(k,reps[i]+(b,))
    assert len(reps)==len(states)
    stats=Counter()
    for i,s in enumerate(states):
        assert len(rows[i])==len({b for b,k,z in rows[i]})
        pre=reps[i]
        admitted=defaultdict(list)
        for b in range(1<<h):
            key=pre+(b,)
            ref=raw(h,key)
            result=walk(key)
            assert result == ([] if ref is None else [ref]), (key,ref,result)
            stats['tested']+=1
            if ref is None:
                stats['invalid']+=1
                continue
            stats['accepted']+=1
            target,z,kind=step(s,b)
            if s[0] and b:
                admitted[b.bit_count()].append(b)
                if kind=='live':
                    # Replacing just this last transition by the extra alternative.
                    assert finish(target)!=None
                    assert len(edges(s,b,'extra'))==2
                    assert len(edges(s,b))==1
                    assert walk(key,'extra')==[ref,ref]
                    stats['duplicated_by_extra']+=1
                    # Same connected component has an open site for a one-bit extension.
                    assert any(raw(h,key+(1<<j,)) is not None for j in range(h))
                else:
                    assert kind=='saturated' and target==DONE
                    assert walk(key,'omit')==[]
                    stats['lost_by_omit']+=1
        if admitted and len(admitted[max(admitted)])>1:
            tied=admitted[max(admitted)]
            stats['tie_prefixes']+=1
            stats['tie_keys']+=len(tied)
    print(h,'rows',len(states),'edges',sum(map(len,rows)),'max representative width',
          max(map(len,reps.values())),'stats',dict(stats))
    assert stats['tie_prefixes'] and stats['duplicated_by_extra'] and stats['lost_by_omit']
if __name__=='__main__':
    check(3)
    check(6)
    print('PASS: profile/label coverage on actual histories')
