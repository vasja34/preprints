"use strict";
const Signals=(()=>{
  function fraction(n,d=1){
    if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||d<=0)throw new RangeError("rational");
    let a=Math.abs(n),b=d;
    while(b)[a,b]=[b,a%b];
    return d===a?String(n/a):(n/a)+"/"+(d/a);
  }
  function meter({prefix,one,two,three,base,pulse}){
    const active=[one,two,three].slice(0,prefix);
    const units=active.reduce((s,x)=>s*base+(base-1)*x,0)*base;
    const den=2*base**(prefix+1);
    return {labels:active.map(x=>fraction(x,2)).join(", ")||"none",light:fraction(units,den),
      a:fraction(units+(base-1)*pulse,den), b:fraction(units+2,den)};
  }
  function bands(tick){
    const total=[0,0], full=[];
    for(let z=-7;z<=7;z+=1){
      const taper=Math.max(0,Math.min(4,12-Math.abs(tick-12*z)));
      total[(z+8)%2]+=taper;
      if(taper===4)full.push(z);
    }
    return {total,full};
  }
  function piece({level,log,stretch,divisor}){
    const j=Math.floor((log+3)/8), h=8-Math.abs(log-j*8), b=2**(level+j+3);
    const k=b*b*stretch, d=8*b*divisor;
    return {j,k,b,t:fraction(h,d),height:fraction(h,8),bound:fraction(h*k,2*d),
      saved:fraction(3*h*k,8*d),travel:fraction(2*h,d)};
  }
  function visits({globalStop,s2,s3,s5}){
    const list=[0,0,0,0,0,0,0], ends=[s2,s3,s5];
    for(let n=1;n<=6;n+=1){
      if(globalStop&&n>=globalStop)break;
      list[n]+=1;
      ends.forEach((end,i)=>{if(i<n&&(!end||n<end))list[i]+=1;});
    }
    return list;
  }
  function divide(weights){
    const total=weights.reduce((a,b)=>a+b,0);
    if(total>12)return {total};
    let risk=13,chosen=0,bill=0;
    for(let mask=0;mask<16;mask+=1){
      const left=weights.reduce((a,w,i)=>a+((mask>>i)&1?w:0),0);
      const value=Math.max(left,total-left);
      if(value<risk){risk=value;chosen=mask;bill=left;}
    }
    const labels="ABCD".split("").filter((_,i)=>weights[i]&&((chosen>>i)&1)).join(", ");
    return {total,risk,bill,labels:labels||"none"};
  }
  return {fraction,meter,bands,piece,visits,divide};
})();
