"use strict";
const OldImage=(()=>{
 function q(n,d=1){
   if(!Number.isInteger(n)||!Number.isInteger(d)||d<=0)throw new RangeError("fraction");
   let a=Math.abs(n),b=d;
   while(b)[a,b]=[b,a%b];
   return d===a?String(n/a):String(n/a)+"/"+String(d/a);
 }
 function shifted(h,t,k){return Math.min(h,Math.max(0,k-t));}
 function lamps(h,t,k,part){
   const K=Math.min(h,t);
   const e=shifted(h,K,k),l=shifted(h,h,k);
   const both=Math.min(k,h+K)+Math.min(k,2*h);
   const fresh=Math.min(k,K)+Math.min(k,h);
   const mixed=(4-part)*e+part*l;
   const distance=2*(h-K);
   return {K,e,l,both,fresh,mixed,distance};
 }
 function fixed(h,t,k){
   return {now:Math.max(0,Math.min(h,k)-t),end:Math.max(0,h-t)};
 }
 function chain(a,b,c,extraF,extraG){
   const t=Math.min(b,Math.max(0,b-a)+extraF),u=Math.min(c,Math.max(0,c-b)+extraG);
   const price=a+t+u,j=c-u,lost=b-j;
   const firstBound=j/2,secondBound=u+lost,first=firstBound<=secondBound;
   let trueLayers=[],estimate=[],error=0;
   for(let k=1;k<=c;k++){
     const room=Number(k>u),truth=Number(k>t+u);
     const guess=first?room/2:Math.min(room,Number(k>t));
     trueLayers.push(truth);estimate.push(guess);
     error+=Math.abs(guess-truth);
   }
   return {t,u,price,j,lost,firstBound,secondBound,first,trueLayers,estimate,error};
 }
 function signTrial(L,wanted){
   const s=Math.min(L,wanted),n=2**s;
   let counts=new Map(),sum=0;
   for(let mask=0;mask<n;mask++){
     let value=0;
     for(let i=0;i<s;i+=1)value+=((mask>>i)&1)?1:-1;
     const a=Math.abs(value);
     counts.set(a,(counts.get(a)||0)+1);
     sum+=a;
   }
   let choose=1;
   for(let j=1;j<=Math.floor((L-1)/2);j+=1)choose=choose*(L-j)/j;
   const sharp=choose/(2**(L-1));
   const alpha=1/(1+sharp),loss=1-sum/(n*L);
   const mixed=alpha*loss+(1-alpha)*s/L;
   return {s,n,counts:[...counts].sort((a,b)=>a[0]-b[0]),sum,alpha,loss,mixed};
 }
 function settings(a,K,graph){
   const keys=[36];
   if(K>0)keys.push(36+K);
   if(K===0||a>2*K*(graph?8:1))keys.push(72);
   keys.push(80);
   return keys;
 }
 function jointCount(d,k){
   if(!d)return null;
   return Math.ceil(Math.log(19)/(-Math.log1p(-d/(4*k))));
 }
 function cost(r){
   const innerA=3*r,innerB=4*(2-r);
   return {innerA,innerB,paid:[72,70,68][r],upper:14*4+3*(innerA+innerB)};
 }
 function ratios(h){return [(h-1)/(4*h),(h-1)/(3*h+1)];}
 return {q,shifted,lamps,fixed,chain,signTrial,cost,ratios,settings,jointCount};
})();
