"""Read Figure 1 as literal bases, independently test all intersections."""
from fractions import Fraction
from itertools import product
from collections import Counter

# At n<=3 the ambient size is at most 3^8. Enumerate actual vector sets.
def experiment(p):
    def plus(x,y):return tuple((i+j)%p for i,j in zip(x,y))
    def span(d,V):
        A={(0,)*d}
        for v in V:
            assert len(v)==d and all(0<=i<p for i in v)
            P=A.copy()
            for _ in range(p-1):
                P={plus(x,v) for x in P}
                A.update(P)
        return A
    def dim(A):
        i=0
        while p**i<len(A):i+=1
        assert p**i==len(A)
        return i
    def check(labels,Y,Z):
        s=len(labels)
        space=span(s,tuple(tuple(int(i==j) for i in range(s)) for j in range(s)))
        zeros=(0,)*s
        def reflect(data,first):
            W=[{zeros}]+[span(s,V) for V in data]+[space]
            return [{x+y if first else y+x for x,y in product(space,v)} for v in W]
        A,B=reflect(Y,True),reflect(Z,False)
        C=[{v+v for v in space if all(t>i or b==0 for t,b in zip(labels,v))} for i in range(4)]
        for i in range(3):
            assert C[i+1]<=C[i] and A[i]<=A[i+1] and B[i]<=B[i+1]
            assert dim(A[i])+dim(C[i])==dim(B[i])+dim(C[i])==2*s
            assert dim(C[i]&A[i])==dim(C[i]&B[i])==0
        assert dim(A[0]&B[0])==0
        T={(i,j):dim(C[i]&A[j]&B[j]) for i,j in product(range(4),repeat=2)}
        a=[T[i-1,j]-T[i,j]-T[i-1,j-1]+T[i,j-1]
           for i in range(1,4) for j in range(i,4)]
        assert min(a)>=0 and sum(a)==s
        return a,T
    four=check([1,1,2,3],[[[1,0,1,0],[0,1,0,0]],[[1,0,0,0],[0,1,0,0],[0,0,1,0]]],
                         [[[1,0,0,0],[0,1,1,1]],[[1,0,0,0],[0,1,0,0],[0,0,1,1]]])
    one=check([3],[[],[]],[[],[]])
    three=check([1,2,3],[[[1,0,0]],[[1,0,0],[0,1,0]]],
                        [[[1,1,1]],[[1,0,0],[0,1,1]]])
    two=check([1,3],[[[1,0]],[[1,0]]],[[[1,1]],[[1,1]]])
    for ind,(u,v,expected) in enumerate([(four,one,[0,2,0,0,1,2]),(three,two,[0,1,1,0,1,2])]):
        assert [i+j for i,j in zip(u[0],v[0])]==expected
        counts=Counter()
        for a,T in (u,v):
            s=sum(a)
            counts.update({key:Fraction(s,5)*Fraction(val,2*s) for key,val in T.items()})
        assert [10*counts[i,3] for i in range(3)]==[5,3,2]
        assert [10*counts[i,i+1] for i in range(3)]==[0,0,2]
        assert counts[0,2]==Fraction(2-ind,10)
        print(p,','.join(map(str,expected)),counts[0,2],sum(Fraction(sum(a),5) for a,_ in (u,v) if sum(a)>=4),sep='\t')
    # Fixed pair in Appendix A. Each complete opposite in three dimensions
    # is a graph with three free coefficients.
    pairs=[]
    for a,b,c in product(range(p),repeat=3):
        col=(1,a,b)
        pairs.append((span(3,[col]),span(3,[col,(0,1,c)])))
    D=span(3,[(1,0,0)])
    count=sum(len(u[0]&v[0])==1 and (u[1]&v[1])==D for u,v in product(pairs,repeat=2))
    assert count==(p*p-1)*(p*p-p)
    print(p,'fixed-pair',count,'-',sep='\t')

if __name__=='__main__':
    print('field\tcounts\tT02_or_count\tP8')
    for prime in (2,3):experiment(prime)
