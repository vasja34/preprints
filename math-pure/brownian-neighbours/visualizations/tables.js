"use strict";
const Albums=(()=>{
  const {PI,sqrt,acos,exp,SQRT2}=Math;
  const times=[1/64,1/25,1/8,1/4];
  function q(x){
    let t=x,y=x;
    for(let i=1;i<42;i+=1){t*=-x*x/(2*i);y+=t/(2*i+1);}
    return .5-y/sqrt(2*PI);
  }
  function row(i){
    const [x,s,t,u]=[8,4,2,1].map(bit=>Boolean(i&bit));
    return {signs:[x,s,t,u],left:(Number(x!==t)+Number(x!==u)+Number(t!==u))/2,raw:Number(s!==x)+Number(s!==t)+Number(s!==u)};
  }
  function band(k,h){
    const t=times[k],d=[SQRT2,sqrt(t),1],p=v=>Math.atan(sqrt(v/2))/PI;
    const left=(.5+p(t)+p(1)+acos(sqrt((2+t)/3))/PI)/2;
    const charges=[0,.25,p(t),p(1)];
    const n=1024;
    for(let i=0;i<=n;i+=1){
      const x=h*i/n, mass=(h/n)*(i===0||i===n?1:i%2?4:2)*exp(-x*x/4)/(3*sqrt(PI));
      charges[0]+=mass;
      d.forEach((s,j)=>{charges[j+1]-=mass*q(x/s);});
    }
    const right=charges.reduce((a,b)=>a+b,0);
    return {left,right,gap:left-right,charges};
  }
  function pairs(phase){
    const heights=Array.from({length:5},(_,i)=>Math.floor((25*i*(4-i)+phase)/100)),q=[],edges=[];
    for(let i=1;i<5;i+=1){
      if(heights[i]>heights[i-1])q.push(i);
      if(heights[i]<heights[i-1])edges.push([q.shift(),i]);
    }
    return {heights,edges};
  }
  function F(x){
    let y=exp(-x),s=y;
    for(let i=1;i<=220;i+=1){y*=x/i;s+=y/(2*i+1);}
    return s;
  }
  return {times,row,band,pairs,gain:(r,x)=>sqrt(r)*F(r*x)/F(x)};
})();
