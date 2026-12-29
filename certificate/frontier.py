"""Deterministic transfer on labelled columns. Integers are row masks, bit 0 at the top.
A live profile (a,l,P) stores the column, its left contacts, and blocks of ALL its cells.
START is before the snake. DONE is an already completely scored, closed snake.
No score optimisation or identification up to symmetry occurs in this module.
"""
from functools import lru_cache

START = (0, 0, ())
DONE = (0, 0, (0,))

def ones(w):
    while w:
        z = w & -w
        yield z
        w -= z

def turns(a, left, right):
    return (a & ((a << 1) ^ (a >> 1)) & (left ^ right)).bit_count()

def finish(s):
    """Residual turns at a *virtual*, zero-width, right boundary, or None."""
    a, l, blocks = s
    if len(blocks) != 1:
        return None
    return turns(a, l, 0)

def runs(b):
    r = []
    for bit in ones(b):
        if r and (bit >> 1) & r[-1]:
            r[-1] |= bit
        else:
            r.append(bit)
    return r

@lru_cache(None)
def step(s,b):
    """Invalid -> None. Otherwise (next state, turns paid, type).
    'saturated' identifies the only edge to DONE with nonempty b.
    """
    a, l, blocks = s
    if not b:
        if s == START:
            return START, 0, 'lead'
        t = finish(s)
        return None if t is None else (DONE,t,'zero')
    if s == DONE:
        return None
    r = a & b
    if r & (((a << 1) & (a >> 1)) | (l & ((a << 1) | (a >> 1)))):
        return None                       # old degree > 2
    if r & (b << 1) & (b >> 1):
        return None                       # new degree > 2
    groups = runs(b)                      # all vertical edges
    for c in blocks:
        contacts = c & r
        if not contacts:
            return None                   # an old component disappeared
        merged, rest = 0, []
        for g in groups:
            hits = (g & contacts).bit_count()
            if hits > 1:
                return None               # two edges to a connected piece form a cycle
            if hits:
                merged |= g
            else:
                rest.append(g)
        groups = rest + [merged]
    full = b & (((b << 1) & (b >> 1)) | (r & ((b << 1) | (b >> 1))))
    paid = turns(a,l,b)
    if any((g & ~full) == 0 for g in groups):
        if len(groups) != 1:
            return None
        return DONE, paid + turns(b,r,0), 'saturated'
    return (b,r,tuple(sorted(groups))), paid, 'live'

def edges(s,b,variant='normal'):
    """Keep edge multiplicity BEFORE any set, max or sum. Variants are negative controls."""
    e = step(s,b)
    if e is None:
        return ()
    v,t,kind = e
    if variant == 'omit' and kind == 'saturated':
        return ()
    if variant == 'extra' and s[0] and kind == 'live' and finish(v) is not None:
        return ((v,t), (DONE,t+finish(v)))
    return ((v,t),)

def graph(h=6):
    """All reachable vertices. Row i contains (mask, target index, turn increment)."""
    states, index, rows = [START], {START:0}, []
    for s in states:
        row = []
        for b in range(1<<h):
            for v,t in edges(s,b):
                if v not in index:
                    index[v] = len(states)
                    states.append(v)
                row.append((b,index[v],t))
        rows.append(row)
    return states,rows
