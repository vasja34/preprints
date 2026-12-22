"""Dyadic shell calculation by Vadim Moldavsky with a local CSV writer."""
from math import pi,sqrt,sin,acos,cos,asin
import csv,sys
from pathlib import Path

def emit(dest,name,headers):
    file=(dest/(name+".csv")).open("x",newline="")
    writer=csv.writer(file)
    writer.writerow(headers.split())
    return writer.writerow
from scipy.linalg import eigh_tridiagonal
import numpy as np
out=emit(Path(sys.argv[1]),'shells','k raw_dot2 raw_dot3 sorted_d2 sorted_d3 optimum2 ceiling2three ceiling4three')
for k in [4,6,8,10,14,16,18,20,22,30,35,36,40,64,100,200,500,1000,1024,2048,10000]:
 s=np.sqrt(2/(k+1))*np.sin(pi*np.arange(1,k+1)/(k+1))
 z=s[1:]@s[:-1];t=(s[2:]@s[1:-1]*sqrt(2)+2*(s[2:]@s[:-2]))/(2*sqrt(3))
 # j=2: indices 2,3. parent indices 0 and 1
 t+=(s[1]*s[0])/sqrt(6)
 assert abs(z-cos(pi/(k+1)))<1e-12
 ds=['','']
 if k<=22:
    U=np.arange(k);w=np.r_[0.,np.repeat(s/np.sqrt(2**U),2**U)]
    a=np.sort(w)[::-1]
    for q,r in [(2,z),(3,t)]:
       idx=np.arange(2**k)//q
       assert abs((w@w[idx])/sqrt(q)-r)<1e-10
       ds[q-2]=round(sqrt(2-2*((a@a[idx])/sqrt(q))),12)
 d=2*sin(pi/(2*(k+1)))
 b=np.zeros(k+1);b[0]=1/sqrt(2)
 c=np.full(k,.5);c[0]=.5/sqrt(2)
 lam=eigh_tridiagonal(b,c,select='i',select_range=(k,k),eigvals_only=True)[0]
 out([k,round(z,14),round(t,14),*ds,round(sqrt(2-2*lam),12),round(3/(2*(k+1)),12),round(3*asin(d)/pi,12)])
