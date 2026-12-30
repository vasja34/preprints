"""Verify all data with structural formulas and an independent enumeration of truth sets."""
import csv
from itertools import product
from pathlib import Path
from math import gcd
from collections import Counter

if not __debug__:
    raise RuntimeError('Do not disable assertions')
base = Path(__file__).resolve().parents[1] / 'data'

def read(name, bits=()):
    with (base / (name + '.csv')).open() as f:
        for row in csv.DictReader(f):
            yield tuple(value if key in bits else int(value) for key,value in row.items())

worlds = ((1,1),(1,2),(2,2),(1,3),(2,3))
def record(x,y):
    # In the unequal case the first entry must contain one further block.
    g = gcd(x,y,27)
    u = gcd(3*g,27) if (x//g)%3==0 else g
    return sum(1 << (27*i+j) for i in range(0,27,u) for j in range(0,27,g))

def check_records():
    rows=list(read('records',('mask_hex',)))
    seen=set()
    for x,y,a,b,size,l3,l9,mask in rows:
        key=(x,y,(a,b))
        assert key not in seen
        seen.add(key)
        target=record(x,y)
        assert len(mask)==192 and int(mask,16)==target and target.bit_count()==size
        # Lines are primitive cyclic submodules of the full plane modulo q.
        for q,count in ((3,l3),(9,l9)):
            generators=((1,0,0,1),(0,-3*a,1,0),(3**b,0,0,0),(0,3**b,0,0),(0,0,3**b,0),(0,0,0,3**b))
            candidates={frozenset((k*i%q,k*j%q) for k in range(q)) for i,j in product(range(q),repeat=2) if gcd(i,j,q)==1}
            good=sum(all(((r*i+s*j)%q,(t*i+u*j)%q) in ray for r,s,t,u in generators for i,j in ray) for ray in candidates)
            assert good==count
    assert seen==set(product(range(27),range(27),worlds))
    print('PASS records',len(rows),'full masks, line counts modulo 3 and 9')

def check_cover():
    seen=set()
    target_counts=Counter()
    for x,y,z,target,i,j,k,l in read('cover'):
        assert i*l-j*k==1
        assert (x,y,z) not in seen
        seen.add((x,y,z))
        target_counts[target]+=27
        assert target in (3,4)
        a,b=worlds[target-1]
        for w in range(27):
            r=i*(x+w)+j*z
            s=i*y+j*w
            t=k*(x+w)+l*z
            u=k*y+l*w
            d=(r*l-s*k,-r*j+s*i,t*l-u*k,-t*j+u*i)
            # Apply the two composites separately on the two axes.
            for h,n in ((1,0),(0,1)):
                X,Y=d[0]*h+d[1]*n,d[2]*h+d[3]*n
                assert (-3*a*n*d[0]+h*d[1]+3*a*Y)%3**b==0
                assert (-3*a*n*d[2]+h*d[3]-X)%3**b==0
    assert seen=={(x,y,z) for x,y,z in product(range(27),repeat=3) if x%9==0 and (y+3*z)%9==0}
    print('PASS cover',len(seen),'modulo scalar shift, all',sum(target_counts.values()),'actions',dict(target_counts))

def check_tests():
    cases=set()
    counts=Counter()
    for p,a,b,n,f,K,candidates,yes,x,y,z,w in read('tests'):
        key=(p,a,b,n,f)
        assert K==f*n*n and key not in cases
        cases.add(key)
        q=p**b
        squares={r*r%p for r in range(1,p)}
        success=(n%q==0 if f==1 else (n*p%q==0 or (f//p)*pow(a,-1,p)%p in squares))
        assert yes==int(success)
        # Partition by exact p-order of z, including the zero residue.
        total=int(K%(q*q)==0)
        for j in range(b):
            total+=sum((p*a*(r*p**j)**2-K)%p**(b+j)==0 for r in range(1,p**(b-j)) if r%p)
        assert total==candidates and (candidates>0)==success
        if yes:
            assert (x-w)%q==(y+p*a*z)%q==0
            assert (x*x+y*z,x*y+y*w,z*x+w*z,z*y+w*w)==(-K,0,0,-K)
        else:
            assert x==y==z==w==0
        counts[yes]+=1
    assert cases=={(p,a,b,p**r,f) for p,d in ((3,2),(7,3),(11,2))
                  for a,b,r,f in product((1,d),range(1,4),range(4),(1,p,p*d))
                  if (p,a,b)!=(3,2,1)}
    print('PASS tests',len(cases),'integral yes',counts[1],'finite no',counts[0])

def compare(order,S,T):
    return ''.join(str(int(all(any(order(i,j) if forward else order(j,i) for j in B) for i in A)))
              for A,B,forward in ((T,S,False),(T,S,True),(S,T,True),(S,T,False)))

def check_comparisons():
    seen=set()
    gaps=Counter()
    for mark,s,t,res,single,full in read('comparisons',('translated','single','full')):
        assert (mark,s,t) not in seen
        seen.add((mark,s,t))
        indices=range(4 if mark==6 else 5)
        S={i for i in indices if s>>i&1}
        T={i for i in indices if t>>i&1}
        scales=(1,2,3,6) if mark==6 else tuple(3**b for _,b in worlds)
        order=lambda i,j: scales[i]%scales[j]==0
        emb=lambda i,j: order(i,j) and (mark==6 or worlds[j][1]==1 or worlds[i][0]==worlds[j][0])
        assert res==compare(order,S,T) and full==compare(emb,S,T)
        if mark==6:
            assert res==single==full
        else:
            # Empty and precisely the profiles where the two cutoffs agree
            # or at least one branch is present up to the top.
            profiles=[set()]+[{i for i,(a,b) in enumerate(worlds) if b<=(r,l)[a-1]}
                              for r,l in product(range(1,4),repeat=2) if r==l or max(r,l)==3]
            bits=[all(not (A<=H) or B<=H for H in profiles) for A,B in ((S,T),(T,S))]
            bits.extend(all(not A.intersection(H) or B.intersection(H) for H in profiles) for A,B in ((S,T),(T,S)))
            # The dual of a common law is a possible negation in the reverse direction.
            bits=[bits[i] for i in (0,3,2,1)]
            assert single==''.join('1' if z else '0' for z in bits)
            if (s,t)==(2,12):
                assert (res,single,full)==('0111','0011','0001')
        gaps[mark,'scale']+=res!=full
        gaps[mark,'single']+=single!=full
    assert seen=={(m,i,j) for m,h in ((6,16),(27,32)) for i,j in product(range(1,h),repeat=2)}
    print('PASS comparisons',len(seen),'class pairs, incomplete comparisons',dict(gaps))

if __name__=='__main__':
    check_records()
    check_cover()
    check_tests()
    check_comparisons()
