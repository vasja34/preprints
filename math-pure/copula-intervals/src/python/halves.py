"""Intersect legal top and bottom triples of row bands by bit sets."""
from itertools import combinations, permutations, product, chain
from functools import lru_cache

def rows(i, n=7):
    """Every horizontal increment is a bit, with exactly i ones."""
    lo = [tuple(sum(x <= j for x in s) for j in range(n+1))
          for s in combinations(range(1, n+1), i)]
    return [(a,b) for a,b in product(lo, repeat=2)
            if all(x == y or x + 1 == y for x,y in zip(a,b))]

@lru_cache(maxsize=None)
def pair(p, q):
    """All rectangles using the given rows, with adjacent vertical steps."""
    a,b = p
    c,d = q
    if c[-1] == a[-1]+1 and any(not (0 <= z-x <= 1 and 0 <= w-y <= 1)
                                  for x,y,z,w in zip(a,b,c,d)):
        return False
    # IC2 adds the smallest of four corrections to the lower volume.
    u = [y-x for x,y in zip(a,b)]
    v = [y-x for x,y in zip(c,d)]
    for l in range(1, len(a)):
        for k in range(l):
            vol = a[k]+c[l]-a[l]-c[k]
            if vol+min(u[k],v[l],u[k]+v[l]-u[l],u[k]+v[l]-v[k]) < 0:
                return False
    return True

def triples(layers):
    a,b,c = layers
    outgoing = {y:[z for z in c if pair(y,z)] for y in b}
    return [(x,y,z) for x in a for y in b if pair(x,y)
            for z in outgoing[y] if pair(x,z)]

def coverage(bands):
    """Try every order of the first or last three rooks in the given half."""
    group = []
    for z in range(3):
        j = bands[z][0][0][-1]
        from_bottom = j >= 4
        q = []
        for p in permutations(range(1,8),3):
            head = p[:(7-j if from_bottom else j)]
            row = [sum(x <= k for x in head) for k in range(8)]
            if from_bottom:
                row = [k-x for k,x in enumerate(row)]
            q.append(row)
        group.append({band:sum(1<<i for i,h in enumerate(q)
                               if all(x <= a <= y for x,a,y in zip(band[0],h,band[1])))
                      for band in bands[z]})
    return group

def encode(triple):
    return ''.join(chr(65+x+y) for a,b in triple for x,y in list(zip(a,b))[1:7])

def compute():
    layers = [rows(i) for i in range(1,7)]
    top = triples(layers[:3])
    bottom = triples(layers[3:])
    order = tuple(frozenset(p) for p in permutations(range(1,8),3))
    def classes(layer,half):
        masks = coverage(layer)
        table = {key:0 for key in set(order)}
        for i,(a,b,c) in enumerate(half):
            possible = masks[0][a] & masks[1][b] & masks[2][c]
            while possible:
                bit = possible & -possible
                table[order[bit.bit_length()-1]] |= 1 << i
                possible ^= bit
        return table
    left = classes(layers[:3],top)
    right = classes(layers[3:],bottom)
    # Disjoint three-sets leave exactly one column for the middle rook.
    matches = {s:0 for s in left}
    for s,t in product(left,right):
        if s.isdisjoint(t):
            matches[s] |= right[t]
    index = {p:0 for p in chain(*layers[3:])}
    for i,t in enumerate(bottom):
        for p in t:
            index[p] |= 1<<i
    compatibility = {}
    for p in chain(*layers[:3]):
        good = (1<<len(bottom))-1
        for layer in layers[3:]:
            good &= sum(index[q] for q in layer if pair(p,q))
        compatibility[p] = good
    total,missing = 0,[]
    for i, t in enumerate(top):
        a,b,c = t
        keep = compatibility[a] & compatibility[b] & compatibility[c]
        total += keep.bit_count()
        for key in left:
            if left[key]>>i & 1:
                keep &= ~matches[key]
                if not keep:
                    break
        while keep:
            bit = keep & -keep
            missing.append(encode(t + bottom[bit.bit_length()-1]))
            keep ^= bit
    return len(top), len(bottom), total, sorted(missing)

if __name__=='__main__':
    a,b,total,missing = compute()
    print(a,b,total,len(missing))
    print(*missing,sep='\n')
