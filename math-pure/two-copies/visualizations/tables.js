"use strict";
const Copies=(()=>{
  function frac(a,b){
    a=BigInt(a);b=BigInt(b);
    if(b<=0n||a<0n)throw RangeError("Expected a nonnegative ratio.");
    let x=a,y=b;
    while(y)[x,y]=[y,x%y];
    return a===0n?"0":a===b?"1":b===x?String(a/x):String(a/x)+"/"+String(b/x);
  }
  function weights(d,counts){
    if(![2,7].includes(d)||counts.length!==5||!counts.every(c=>Number.isInteger(c)&&c>=0&&c<=4))throw RangeError();
    const col=counts.map((_,i)=>counts.slice(i).reduce((x,y)=>x+y,0));
    const n=col.reduce((x,y)=>x+y,0);
    const loss=col.reduce((x,y)=>x+y*y,0);
    return {col,n,loss,rate:n?frac(loss,d*n*n):null};
  }
  function view(d,n){
    if(![2,7].includes(d)||!Number.isInteger(n)||n<1||n>100)throw RangeError();
    const p=d===7?42n:2n,k=d===7?6n:2n;
    return {r:frac(1,p**BigInt(n-1)),s:frac(1,k**BigInt(n-1)),
      m0:frac(1,p),m:frac(1,k),gap:frac(p-k,p*k),
      left:frac(4n*p-1n,4n*p),right:frac(4n*k-1n,4n*k)};
  }
  function toy(n){
    if(!Number.isInteger(n)||n<1||n>100)throw RangeError();
    const j=BigInt(n);
    return [frac(2n,2n**j),frac(4n**j+2n,6n**j)];
  }
  function cost(n,k){
    if(!Number.isInteger(n)||n<2||n>100||!Number.isInteger(k)||k<4||k>20)throw RangeError();
    return n*(n-1)*Math.sqrt(3*10**(-k));
  }
  return {frac,weights,view,toy,cost};
})();
