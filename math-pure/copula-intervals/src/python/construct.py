"""Small constructive experiments. Indices of cells start at one."""
from itertools import product
from collections import defaultdict
from fractions import Fraction


def sums(x):
    f=[row.copy() for row in x]
    n=len(f)
    for i in range(1,n):
        for j in range(1,n):
            assert x[i][j]>=0
            f[i][j]+=f[i][j-1]+f[i-1][j]-f[i-1][j-1]
    return f


def addition(k,y,z):
    if not (k>0 and 0<=y and 0<=z and y+z<=k):
        raise ValueError("The output cannot be carried by a unit signal.")
    a=[[0]*17 for _ in range(17)]
    def pair(i,j,h,l,x):
        a[i][h]=a[j][l]=x
        a[i][l]=a[j][h]=k-x
    for i,(c,x) in enumerate(zip((5,8,10),(y,z,y+z))):
        pair(i+1,14+i,c,c+1,k-x)
        pair(4+2*i,5+2*i,1+i,14+i,x)
    pair(11,12,4,13,y)
    pair(10,13,7,12,z)
    b=sums(a)
    assert all(b[i][16]==b[16][i]==k*i for i in range(17))
    return b


def gate_test():
    pins=set(product((0,1,2,3,5,7,9,13,14,15,16),(0,1,2,3,4,6,7,9,11,12,13,14,15,16)))
    pins.update([(4,5),(6,8),(8,10),(11,5),(10,8),(11,10),(10,4),(12,4),(10,12),(12,12)])
    zero=addition(1,0,0)
    count=0
    for k in range(1,7):
        for y in range(k+1):
            for z in range(k-y+1):
                f=addition(k,y,z)
                assert all(f[i][j]==k*zero[i][j] for i,j in pins)
                assert (f[4][1],f[6][2]-k,f[8][3]-2*k)==(y,z,y+z)
                count+=1
    assert count==83
    # Check the converse at unit scale without an arithmetic gate assumption.
    current={0:1}
    for i in range(1,17):
        nxt=defaultdict(int)
        for c in range(16):
            for state,num in current.items():
                if state>>c&1:
                    continue
                used=state|(1<<c)
                if all((used&((1<<j)-1)).bit_count()==zero[i][j] for j in range(17) if (i,j) in pins):
                    nxt[used]+=num
        current=nxt
    assert current=={65535:3}
    return count


def joint(k,x,y,allowed):
    """Integral lift with prescribed marginals, returning None on an empty fibre."""
    if not 0<=x<=k or not 0<=y<=k:
        return None
    for t in range(max(0,x+y-k),min(x,y)+1):
        plan=(k-x-y+t,y-t,x-t,t)
        if all(v==0 or allowed>>i&1 for i,v in enumerate(plan)):
            return plan
    return None


def check_joint():
    # Compute supports of the k-fold sum of allowed binary pairs independently.
    count=0
    for allowed in range(1,16):
        points=[(i//2,i%2) for i in range(4) if allowed>>i&1]
        reach={(0,0)}
        for k in range(1,12):
            reach={(a+x,b+y) for a,b in points for x,y in reach}
            for x,y in product(range(k+1),repeat=2):
                v=joint(k,x,y,allowed)
                assert (v is not None)==((x,y) in reach)
                if v is not None:
                    assert min(v)>=0 and sum(v)==k and v[2]+v[3]==x and v[1]+v[3]==y
                count+=1
    return count


def fill(row,col):
    # Both the integral and the half-integral tests below use exact units.
    if sum(row)!=sum(col) or min(row+col)<0:
        raise ValueError("Nonnegative margins of equal total required.")
    x=[[0]*len(col) for _ in row]
    u,v=row[:],col[:]
    i=j=0
    while i<len(u) and j<len(v):
        a=min(u[i],v[j])
        x[i][j]=a
        u[i]-=a
        v[j]-=a
        i+=int(u[i]==0)
        j+=int(v[j]==0)
    assert list(map(sum,x))==row and list(map(sum,zip(*x)))==col
    return x


def groups(p,k):
    """Pool totals in the binary chain, not the expanded interval."""
    chain=[1]
    for bit in bin(5*p)[3:]:
        chain.append(2*chain[-1])
        if bit=="1":
            chain.append(chain[-1]+1)
    assert chain[-1]==5*p
    all_totals=[]
    for i in chain:
        t=10*k+Fraction(i*k,p)
        vec=[t,20*k-t]+[10*k]*8
        assert 5*k<=min(vec) and max(vec)<=15*k
        pool=fill([k]*100,vec)
        assert all(sum(row)==k for row in pool)
        all_totals.append(t)
    assert (all(t.denominator==1 for t in all_totals))==(k%p==0)
    assert 2*all_totals[-1]==30*k
    return all_totals


def check_groups():
    for p in [1,2,3,5,17,257]:
        for k in [1,2,3,p,2*p]:
            groups(p,k)
    # Two disjoint prescribed positions in an auxiliary comparison matrix.
    for j in (0,1,2):
        rows=[1]*100
        cols=[1]*100
        for s in range(j):
            rows[s]-=1
            cols[99-s]-=1
        for s in range(10,20):
            rows[s]=cols[99-s]=0
        x=fill(rows,cols)
        for s in range(j):
            x[s][99-s]+=1
        assert sum(map(sum,x))==90
    return 30


def designated(a,d,k,z):
    """Build the last colour pool, the Y matrix and all split column totals."""
    if not 0<a<d or k<=0 or len(z)<5 or any(v<0 or v>k for v in z):
        raise ValueError("Require a proper fraction, positive scale and at least five legal readings.")
    if sum(z)!=2*k+Fraction(k*a,d):
        raise ValueError("The readings miss the required slice.")
    t=10*k+Fraction(a*k,d)
    pool=fill([k]*100,[t,20*k-t]+[10*k]*8)
    y=fill([k]*28+list(z),[line[0]+line[2]+line[3] for line in pool])
    for line,col in zip(pool,zip(*y),strict=True):
        current=0
        for cell in col:
            nxt=current+cell
            assert 0<=nxt<=k and current+cell+(k-nxt)==k
            current=nxt
        assert current+sum(line[j] for j in (1,4,5,6,7,8,9))==k
    assert all(sum(row)==v for row,v in zip(y[28:],z,strict=True))
    return pool,y


def check_designated():
    from itertools import product
    count=0
    for r,a,d in [(5,1,2),(7,2,5),(12,1,257),(8,98,101)]:
        for omitted in range(r):
            z=[0]*r
            z[omitted]=Fraction(a,d)
            z[(omitted+1)%r]=z[(omitted+2)%r]=1
            designated(a,d,1,z)
            pool,matrix=designated(a,d,d,[v*d for v in z])
            assert all(v.denominator==1 for t in (pool,matrix) for line in t for v in line)
            count+=2
    # At scale two there are 51 integer vectors, including the centre of the slice.
    cases=[z for z in product(range(3),repeat=5) if sum(z)==5]
    assert (1,1,1,1,1) in cases and len(cases)==51
    for z in cases:
        pool,matrix=designated(1,2,2,z)
        assert all(v.denominator==1 for t in (pool,matrix) for line in t for v in line)
    return count+len(cases)
