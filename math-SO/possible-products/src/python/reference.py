"""Verify the published fixtures and, if selected, byte-compare new Rust outputs."""
from pathlib import Path
import argparse
import csv
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
FIX=HERE.parents[1]/'tests/fixtures'
OUTPUTS={'devices':['devices'], 'panels':['panels','profiles'],
         'joint':['returns','ladders','omissions'], 'glue':['glue','rowcuts']}


def run(native=None):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    with TemporaryDirectory() as folder:
        tmp=Path(folder)
        for program,tables in OUTPUTS.items():
            if native:
                for name in tables:
                    output=tmp/(name+'.csv')
                    if program=='devices':
                        subprocess.run([native/program],cwd=tmp,check=True)
                    else:
                        with output.open('wb') as dest:
                            subprocess.run([native/program,name],stdout=dest,cwd=tmp,check=True)
                    if output.read_bytes()!=(FIX/output.name).read_bytes():
                        raise AssertionError("Native output differs at "+name)
            subprocess.run([sys.executable,'-IB',HERE/(program+'.py')],
                           cwd=tmp if native else FIX,check=True)
    sys.path.insert(0,str(HERE))
    from reconstruct import reconstruct,signature,width
    with (FIX/'panels.csv').open() as f:
        samples={int(r['panel']):r for r in csv.DictReader(f)}
    with (FIX/'profiles.csv').open() as f:
        profiles=list(csv.DictReader(f))
    assert len(profiles)==949
    for r in profiles:
        sample=samples[int(r['example'])]
        signed=lambda w:w.count('A')-w.count('B')
        u=[] if sample['settings']=='-' else list(map(signed,sample['settings'].split('.')))
        sig=signature(signed(sample['d']),u)
        m=int(r['minimum'])
        for e in [m,-m,m+3]:
            plan=reconstruct(len(u),sig,e)
            assert plan['minimum']==m
            assert signature(e,plan['settings'])==sig
    with (FIX/'returns.csv').open() as f:
        for r in csv.DictReader(f):
            assert width(int(r['a']),int(r['b']))==int(r['width'])
    print("PASS all 949 signature reconstructions at three signed coefficients each.")


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native',type=Path)
    args=parser.parse_args()
    run(args.native.resolve() if args.native else None)
