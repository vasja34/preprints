"use strict";
const Intervals=(()=>{
  function q(n,d=1){
    if(!Number.isInteger(n)||!Number.isInteger(d)||d<=0)throw new RangeError("fraction");
    let x=Math.abs(n),y=d;
    while(y)[x,y]=[y,x%y];
    const k=d/x;
    return k===1?String(n/x):n/x+"/"+k;
  }
  function read(m,p,k){
    if(!Number.isInteger(m)||m<=0||p<2||k<1)throw new RangeError("relation");
    let copies=0;
    for(let j=m;j%p===0;j/=p)copies++;
    return {copies,miss:Math.min(copies,k),carry:Math.max(0,k-copies)};
  }
  function middle(k){
    const carry=x=>Math.max(0,k-x)-Math.max(0,k-1-x);
    const a=carry(1),c=carry(2);
    return [a,c,1-2*a+c];
  }
  function hidden(h,k){
    const one=v=>Math.max(0,k-v);
    return [one(h-1)+one(h+1),2*one(h)];
  }
  function width(m){return 2**Math.ceil(Math.log2(2*(2*m-3)));}
  function digits(n){
    return 2+[...n.toString(2).slice(1)].reduce((s,k)=>s+6+4*Number(k),0);
  }
  return {q,read,middle,hidden,width,digits};
})();
