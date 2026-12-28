"use strict";
// Numerical illustration only. The two rigorous brackets are proved in the paper.
function normal(x){
  if(x>=10)return 1;
  if(x<=-10)return 0;
  const h=x/768;
  let t=1+Math.exp(-x*x/2);
  for(let i=1;i<768;i++)t+=(i%2?4:2)*Math.exp(-((h*i)**2)/2);
  return Math.min(1,Math.max(0,0.5+t*h/(3*Math.sqrt(2*Math.PI))));
}
function maximum(mu){
  const a=-.31863936396437514,c=.1573106846101707,s=1-mu,w=Math.sqrt(s);
  // The positive critical point is unique by strict convexity of this sum.
  let lo=0,hi=1;
  for(let k=0;k<65;k++){
    const m=(lo+hi)/2;
    if(2*Math.exp(c*(m-c/2)/s)+Math.exp(a*(m-a/2)/s)>3)hi=m;else lo=m;
  }
  return [lo,16*normal((c-lo)/w)-24*normal(-lo/w)+8*normal((a-lo)/w)];
}
