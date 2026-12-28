"use strict";
const Answers=(()=>{
 const enter=x=>[x&1,(x>>1)&1,(x>>2)&1];
 function row(x,m){
   const [a,b,c]=enter(x);
   return m===4?[a,b,c,a^b^c]:[a,b,a^b,c,a^c,b^c,a^b^c];
 }
 function event(mask,m){
   const total=Array(m).fill(0);
   let count=0,energy=0,information=0;
   for(let x=0;x<8;x++)if(mask&(1<<x)){
     row(x,m).forEach((v,i)=>{total[i]+=v});count++;
   }
   if(!count)throw Error("Choose one or more inputs");
   for(let k of total){
     energy+=(2*k-count)**2;
     for(let t of [k,count-k])if(t)information+=t/count*Math.log2(2*t/count);
   }
   return {count,total,energy,information};
 }
 const phi=x=>Math.exp(-x*x/2)/Math.sqrt(2*Math.PI);
 function integrate(f,a,b,m=128){
   const h=(b-a)/m;
   let sum=f(a)+f(b);
   for(let i=1;i<m;i++)sum+=(i%2?4:2)*f(a+i*h);
   return h*sum/3;
 }
 function threshold(n){
   let lo=0,hi=6;
   for(let i=0;i<42;i++){
     let mid=(hi+lo)/2;
     if(integrate(phi,mid,12,512)>1/n)lo=mid;else hi=mid;
   }
   return (lo+hi)/2;
 }
 function price(n,r,t=threshold(n)){
   return 1/n+n*phi(t)*integrate(u=>phi(t*Math.tan(u/2)),Math.asin(r),Math.PI/2,256);
 }
 return {enter,row,event,threshold,price};
})();
