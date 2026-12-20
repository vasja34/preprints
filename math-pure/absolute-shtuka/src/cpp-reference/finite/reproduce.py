"""Compare exhaustive C++ images to a second derivation over the integers and GF(4)."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from collections import Counter
import csv, sys
if not __debug__:raise SystemExit("Assertions required")
S=Path(__file__).resolve().parent

def valuation(x,p):
    if not x:return 20
    return 0 if x%p else 1+valuation(x//p,p)

def interval():
    for p in (2,3,5,7):
        for code in range(p**4+4):
            a,b,c,d=([code//p**j%p for j in range(4)] if code<p**4 else
                [(1,0,0,p),(p,0,0,p),(p*p,0,0,p*p),(1,p,0,0)][code-p**4])
            for k in range(-3,p+2):
                if k==-3: powers=[]
                elif k==-2:
                    small=min(valuation(x,p) for x in (a,b,c,d))
                    powers=[small,valuation(a*d-b*c,p)-small if a*d!=b*c else 20]
                else:
                    x,y=(1,0) if k==-1 else (p*p if k==p+1 else k,1)
                    powers=[min(valuation(a*x+b*y,p),valuation(c*x+d*y,p))]
                s=len(powers)
                rank=powers.count(0)
                size=p**sum(max(0,2-e) for e in powers)
                yield p,k,a,b,c,d,s,rank,rank,2-rank,s-rank,size,size//p**rank,p**(2+rank)

def product(a,b):
    if a*b==0:return 0
    return 1+(a+b-2)%3

def rank(a,b,c,d,k):
    if k==-3:return 0
    if k==-2:return int(any((a,b,c,d)))+int(product(a,d)!=product(b,c))
    if k==-1:return int(bool(a or c))
    return int(product(a,k)!=b or product(c,k)!=d)

def extension():
    for m in range(256):
        x=[m//4**j%4 for j in range(4)]
        for k in range(-3,4):
            i=rank(*x,k)
            j=rank(*[product(t,t) for t in x],k)
            yield m,k,i,j,i+j,int(k<=1)

def main():
    initialize=sys.argv[1:]==['--record']
    assert initialize or not sys.argv[1:]
    with TemporaryDirectory() as td:
        path=Path(td)
        run(['g++','-std=c++20','-Wall','-Wextra','-Werror','-O2',str(S/'experiment.cpp'),'-o',str(path/'test')],check=True)
        run([str(path/'test')],cwd=path,check=True)
        total=0
        for name,f in [('interval',interval),('extension',extension)]:
            source=path/(name+'.csv')
            dst=S/'data'/source.name
            with source.open() as fd:
                rows=csv.reader(fd)
                next(rows)
                counts=Counter()
                for i,(row,expected) in enumerate(zip(rows,f(),strict=True),1):
                    assert tuple(map(int,row))==expected,(name,i,row,expected)
                    counts[expected[7] if name=='interval' else int(expected[2]!=expected[3])]+=1
            if initialize:
                with dst.open('xb') as fd:fd.write(source.read_bytes())
            assert source.read_bytes()==dst.read_bytes()
            print(name,i,sorted(counts.items()))
            total+=i
        print('All',total,'rows identical')
if __name__=='__main__':main()
