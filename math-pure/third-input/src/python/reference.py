"""Rebuild tables, measure returns, compute saturated actions and compare pair data."""
import csv, os, sys, subprocess, tempfile
from pathlib import Path
from itertools import product
from math import comb
sys.path.insert(0,str(Path(__file__).resolve().parent))
from independent import span, bits, vec, outer, det, check
from projection import projection, adjugate, reduce_rows, planes, normals, discr_check

root=Path(__file__).resolve().parents[2]
fixtures=root/'tests/fixtures'
I=[int(i%4==0) for i in range(9)]
binary={'p2':('101100000','110011110'),
        'cube_first':('011111100','000111001','100111000'),
        'cube_second':('111110111','010011000','111010000')}


def inputs(name):
    if name in binary:
        raw=[I]+[list(map(int,t)) for t in binary[name]]
        b=len(raw)-1
        return 2,b,[[x*2**(b-i) for x in row] for i,row in enumerate(raw)],raw
    p=int(name.split('_')[0][1:])
    a=1 if p==3 else 2
    if name.endswith('_v'): a=(1-p)//2
    if p==3:
        u=[0,-a,0,a,0,-a,0,0,-1]
        v=[0,1,0,1,0,-1,0,0,0]
        Q=[I,[-a,0,0,0,a,0,0,0,0],[0,-a,1,a,0,0,0,0,1]]
    else:
        inv=pow(a,-1,p*p)
        if inv*2>p*p: inv-=p*p
        u=[-1,0,0,0,-a,-p,0,-(a*inv-1)//p,-inv]
        s=[1,a,inv]
        Q=[I,[0]*9,[0]*9]
        for j in range(3):
            Q[1][4*j]=s[j]-sum(s)
            Q[2][4*j]=s[(j+1)%3]*s[(j+2)%3]
        Q[1][1]=Q[1][5]=1
        v=[(sum(Q[1][3*(j//3)+k]*u[3*k+j%3] for k in range(3))+p//2)%p-p//2 for j in range(9)]
    return p,2,[[-p*p*x for x in u],[-p*x for x in v]],Q


def readback(path,C,d):
    with path.open() as f:
        rules=[tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
    n=len(rules)
    assert n>8
    children=[]
    for j,(i,v,w) in enumerate(rules):
        assert i==j and min(v,w)>=0 and max(v,w)<n
        if i<4:assert (v,w)==(i,4)
        if 4<=i<8:assert v==i and w>=8
        if i>=8:assert max(v,w)<i
        nodes={(0,i):1}
        if i>=8:
            nodes={}
            for child in (v,w):
                for (k,l),count in children[child].items():
                    nodes[k+1,l]=nodes.get((k+1,l),0)+count
        children.append(nodes)
    roots=[children[rules[i][-1]] for i in range(4,8)]
    for i,t in enumerate(roots):
        assert [(k,j,m) for (k,j),m in t.items() if j<4]==[(1,i,1)]
        assert all(t.get((d,j),0)>0 for j in range(4,8)), "missing mandatory return at the selected depth"
    seen={0}
    stack=[0]
    while stack:
        for j in rules[stack.pop()][1:]:
            if j not in seen:
                seen.add(j)
                stack.append(j)
    assert len(seen)==n
    # Every internal vertex returns to an initial label by descent.
    h=len(C)
    u=[comb(i+h-2,h-2) for i in range(d)]
    u.append(1-sum(u))
    H=h*(d+1)+d
    assert max(k for t in roots for k,j in t)<H
    for j in range(3):
        def measured(i,k):return roots[j+1].get((k,i),0)-roots[0].get((k,i),0)
        assert all(sum(measured(i,k) for i in range(4,8))==0 for k in range(H))
        for i in range(3):
            out=[int(i==j),-int(i==j)]+[0]*(H-1)
            for a,r in enumerate(C+[I]):
                for s in range(a+1):
                    for t,y in enumerate(u):
                        out[(h-a)*(d+1)+s+t]-=r[3*i+j]*(-1)**s*comb(a,s)*y
            assert out==[0]+[measured(5+i,k) for k in range(H)]
    if path.name=="p2_rules.csv":assert roots[1][10,5]-roots[0].get((10,5),0)==77
    return n


def show(x):return ''.join(map(str,vec(x)))


def trace(x,y):
    return sum(vec(x)[i]*vec(y)[i%3*3+i//3] for i in range(9))%2


def witnesses():
    Q=inputs('p2')[3]
    base=list(map(bits,adjugate(Q,2)))
    B=span(base)
    assert base==[273,284,211,246,365] and len(set(B))==32
    W=span([40,81,276,159])
    assert len(set(W))==16 and not any(trace(x,y) for x in W for y in B)
    assert [det(x)%2 for x in W]==[0]*8+[1]*8
    assert [trace(x,320) for x in (40,81,276,159)]==[0,0,0,1]
    for y in (320,0,1):
        rows=[]
        for l in range(1,8):
            choices=[(v,y^outer(v,l)) for v in range(8) if y^outer(v,l) in B]
            rows.append(len(choices))
            print(show(y),show(l)[:3],len(choices),
                  ' '.join(show(v)[:3]+' -> '+show(w) for v,w in choices))
        print('planes matched',sum(t>0 for t in rows),'member',y in B)
        assert (sum(t>0 for t in rows),y in B)=={320:(7,False),0:(7,True),1:(2,False)}[y]
    assert 320^outer(5,7)==base[1]^base[3]^base[4]==135
    assert 325 in W[:8] and trace(325,1)==1
    assert sum(all(any(y^outer(v,l) in B for v in range(8)) for l in range(1,8))
               for y in range(512))==64


def cube(B,i):
    w=set(span(list(map(bits,normals(B,2)))))
    N=bits(map(int,'101011000'))
    h=bits(map(int,('010110011','001010111')[i]))
    assert w=={0,N,h,N^h}
    assert det(N)%2==0 and len(reduce_rows([vec(N)[k:k+3] for k in (0,3,6)],2))==2
    def poly(z):
        a,b,c,d,e,f,g,j,k=vec(z)
        return ((a+e+k)%2,(a*e+a*k+e*k-b*d-c*g-f*j)%2,det(z)%2)
    assert [poly(h),poly(h^N)]==[(0,0,1),(0,1-i,1)]
    assert (192 in span(list(map(bits,B))))==(i==0)


def eleven():
    with (fixtures/'eleven.csv').open() as f:rows=list(csv.DictReader(f))
    spaces=[]
    for name in ('first','twin'):
        C=[[-11**(3-i)*int(x) for x in r['entries_row_major'].split()]
           for i,r in enumerate(r for r in rows if r['sample']==name)]
        a,b,c,d,e,f,g,h,i=[x//(-11**3) for x in C[0]]
        assert a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)==1
        k,B=projection(C,11,3)
        assert (k,len(B))==((9,7) if name=='first' else (11,9))
        spaces.append(B)
    assert planes(*spaces,11)==133
    print('Prior cube at eleven. Dimensions 7 and 9, all 133 planes agree.')


def main():
    exe=Path(os.environ.get('CARGO_TARGET_DIR',root/'src/rust/target'))/'release/third-input-controls'
    results=subprocess.check_output([exe])
    assert results==(fixtures/'exhaustive.csv').read_bytes()
    with (fixtures/'exhaustive.csv').open() as f:rows=list(csv.DictReader(f))
    total=[sum(int(r[k]) for r in rows) for k in ('rings','retained','defects_retained','duplicate_retained_across_layers')]
    assert total==[214376,203632,168,0]
    print('Four, Rust and fixture',total)
    check(rows)
    with tempfile.TemporaryDirectory() as t:
        t=Path(t)
        raw=subprocess.check_output([exe,'--tables'],cwd=t,text=True)
        delays={}
        for line in raw.splitlines():
            if ' delay ' in line:
                label,_,d,*_=line.split()
                delays[label]=int(d)
        for file in fixtures.glob('*_rules.csv'):
            assert file.read_bytes()==(t/file.name).read_bytes()
        images={}
        counts={}
        for f in sorted(t.glob('*_rules.csv')):
            name=f.name.split('_rules')[0]
            p,b,C,Q=inputs(name)
            d=delays['cube' if b==3 else str(p)]
            n=readback(f,C,d)
            if p==2:assert discr_check(C,13)
            k,B=projection(C,p,b)
            assert k==3*len(C) and len(B)==2*b+1
            assert reduce_rows(B,p)==reduce_rows(adjugate(Q,p),p)
            if b==3:cube(B,int(name.endswith('second')))
            images[name]=B
            counts[name]=n
            print(name,'delay',d,'names',n,'commutant rank',k,'directions',len(B))
        assert [counts[name] for name in binary]==[654,1723,1686]
        assert len(counts)==23 and sum(counts.values())==22436
        assert planes(images['cube_first'],images['cube_second'],2)==7
        odd=sum(planes(images[f'p{p}_u'],images[f'p{p}_v'],p)
                for p in (3,5,7,11,13,17,19,23,29,31))
        assert odd==3522
        print('23 tables, 22436 names,',odd,'odd-prime planes and 7 planes for the pair at eight')
    eleven()
    witnesses()


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without optimization to keep assertions enabled.')
    if sys.argv[1:]==['--example']:witnesses()
    elif sys.argv[1:]==['--eleven']:eleven()
    elif len(sys.argv)==1:main()
    else:raise SystemExit('Choose --example, --eleven or no option.')
