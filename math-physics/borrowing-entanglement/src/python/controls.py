"""Reproduce the independent finite grids, transport checks and numerical controls."""
import csv
from math import log, pi, sqrt
import os
from pathlib import Path
import subprocess
import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal

from checks import allocation, connections, positions, tower
from reference import profile

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / "tests" / "data"


def table(path, sep=","):
    with path.open(newline="") as file:
        return list(csv.DictReader(file,delimiter=sep))


def uniform(out):
    rust = Path(os.environ["CARGO_TARGET_DIR"]) / "release" / "borrowing-entanglement-controls"
    with (out/"weights.csv").open("xb") as stream:
        subprocess.run([rust],check=True,stdout=stream)
    a,b = table(out/"weights.csv"),table(DATA/"weights.csv")
    assert len(a)==len(b)==312
    error = 0.
    checked = 0
    for x,y in zip(a,b,strict=True):
        assert list(x)==list(y)
        for key in x:
            if key in ("k","n","method","q"):
                assert x[key]==y[key]
            else:
                gap=abs(float(x[key])-float(y[key]))
                assert gap < 3e-12, (key,x,y)
                error=max(error,gap)
        n,q=int(x["n"]),int(x["q"])
        if n <= 2**14:
            w=profile(n,("flat","harmonic","bare","sine")[int(x["method"])])
            z=np.sort(w)[::-1]
            d=np.linalg.norm(np.pad(z,(0,(q-1)*n))-np.repeat(z,q)/sqrt(q))
            assert abs(d-float(x["delta"])) < 2e-12
            checked+=1
    assert checked==216
    print(f"Rust grid {len(a)} rows, maximum absolute difference {error:.4g}, explicit checks {checked}")


def optimum():
    rows=table(DATA/"optimum.csv")
    assert len(rows)==138
    for row in rows:
        q,k = int(row["q"]),int(row["k"])
        diag=np.zeros(k+1)
        diag[0]=1/sqrt(q)
        edges=np.full(k,.5)
        edges[0]=.5*sqrt(1-1/q)
        lam,vec=eigh_tridiagonal(diag,edges,select="i",select_range=(k,k))
        u=np.abs(vec[:,0])
        assert u[0]+1e-9>=u[1]/sqrt(q-1) and np.all(u[1:-1]*sqrt(q)+1e-9>=u[2:])
        d=sqrt(2-2*lam[0])
        assert abs(float(row["best_dot"])-lam[0])<2e-13
        assert abs(float(row["distance"])-d)<2e-11
        assert abs(float(row["scaled"])-d*k/pi)<5e-9 and row["ordered"]=="1"
        if k<=7 and q**k<=100:
            n=q**k
            full=np.zeros((n,n))
            full[np.arange(n),np.arange(n)//q]=1/sqrt(q)
            assert abs(np.linalg.eigvalsh((full+full.T)/2)[-1]-lam[0])<1e-12
    print("Tridiagonal grid",len(rows))


def run():
    out=Path(os.environ["SHTUKA_RUN"])
    uniform(out)
    optimum()
    subprocess.run([sys.executable,"-IB",HERE/"shells.py",out],check=True)
    a,b=table(out/"shells.csv"),table(DATA/"shells.csv")
    assert len(a)==len(b)==21
    for x,y in zip(a,b,strict=True):
        assert list(x)==list(y)
        for key in x:
            if not y[key] or key=="k":
                assert x[key]==y[key]
            else:
                assert abs(float(x[key])-float(y[key]))<=3e-12
    print("Dyadic grid",len(a))
    expected=table(HERE/"checks/replication.tsv","\t")
    assert len(expected)==16
    for (n,name,*values),row in zip(connections.rows(),expected,strict=True):
        assert row["n"]==str(n) and row["target"]==name
        assert max(abs(x-float(row[k])) for x,k in zip(values,list(row)[2:],strict=True))<2e-12
    assert [connections.rank(n)[-1] for n in (256,4096,65536)]==[False,True,True]
    positions.check()
    allocation.stress()
    rows=table(DATA/"limit.csv")
    assert len(rows)==5
    for row in rows:
        n=int(row["nodes"])
        eq,mix=tower.check() if n==0 else [tower.spherical(m,n) for m in (False,True)]
        for key,x in (("equal_copies",eq),("mixed_copies",mix),("diff",mix-eq)):
            assert abs(x-float(row[key]))<5e-12
    print("Checked 16 replication rows, three rank decisions and five quadratures.")
