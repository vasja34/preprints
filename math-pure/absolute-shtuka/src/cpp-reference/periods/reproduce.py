"""Compare the three tables. Use --generate only to replace the fixtures."""
import csv, math, subprocess as sp, sys, tempfile
from pathlib import Path
if not __debug__ or sys.argv[1:] not in ([],['--generate']):raise SystemExit(__doc__)
base=Path(__file__).resolve().parent
def cases():
    yield 'torus','d e dimension components period',(
        (d,e,d*e,math.gcd(d,e),math.lcm(d,e)) for d in range(1,33) for e in range(1,33))
    def transfers():
        for p in (2,3,5,7):
            for n in range(1,61):
                for m in range(1,n+1):
                    if n%m:continue
                    for k in range(1,m+1):
                        if m%k:continue
                        v=[i*i+i+1 for i in range(n)]
                        yield p,n,m,k,n//m,(n//m)%p,sum(v[::k])%p,sum((2*(i%m)+1)*x for i,x in enumerate(v))%p
    yield 'transfer','prime n m k fiber unit composite projected',transfers()
    yield 'window','hundredths millionths',(
        (j,round(500000*math.erfc(j/100/math.sqrt(2)))) for j in range(-300,301))
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    sp.run(['g++','-std=c++20','-O2','-Wall','-Wextra','-Werror',base/'experiment.cpp','-o',d/'test'],check=True)
    sp.run([d/'test'],cwd=d,check=True)
    total=0
    for name,cols,data in cases():
        path=d/(name+'.csv')
        with path.open() as f:
            rows=csv.reader(f)
            assert next(rows)==cols.split()
            for n,(x,y) in enumerate(zip(rows,data,strict=True),1):assert x==list(map(str,y)),(name,n,x,y)
        dest=base/'data'/path.name
        if len(sys.argv)>1 and not dest.exists():dest.write_bytes(path.read_bytes())
        assert dest.read_bytes()==path.read_bytes()
        print(name,n,'OK')
        total+=n
    assert math.gcd(4,6)==2 and math.lcm(4,6)==12
    print('PASS',total,'rows')
