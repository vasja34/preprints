"use strict";
const Streets=(()=>{
  const n=2520;
  function info(w){
    const a=Array(3).fill(0),b=a.slice();
    for(let i=0;i<9;i++)if((w>>i)&1){a[Math.floor(i/3)]++;b[i%3]++;}
    const k=a.indexOf(2),l=b.findIndex(v=>v%2);
    return {a,b,k,l,count:a[0]+a[1]+a[2],legal:k===-1&&l===-1};
  }
  function deck(){
    return Array.from({length:512},(_,v)=>v).filter(v=>info(v).legal);
  }
  function choose(a,b){
    const c=8-a-b,ok=c>=0&&c<=4;
    return {c,ok,total:6*a+2*b};
  }
  function area(r,s,d=n){
    return Math.max(7*r-2*s,7*s-2*r)<=5*d?2:9*Math.max(r,s)<=7*d?1:0;
  }
  const z0=1/Math.sqrt(2*Math.PI);
  function densityAt(t){
    let lo=-1,hi=1;
    for(let j=0;j<55;j++){
      const x=(lo+hi)/2;
      let term=x,integral=term;
      for(let k=1;k<=22;k++){
        term*=-x*x/(2*k);
        integral+=term/(2*k+1);
      }
      if(0.5+integral*z0<t)lo=x;else hi=x;
    }
    return z0*Math.exp(-Math.pow((lo+hi)/2,2)/2);
  }
  function price(r,s,d=n){
    const w=Math.max(r,s)/d;
    const J=(d-r-s)*z0/d;
    if(9*Math.max(r,s)<=7*d)return {J,D:0};
    const a=9*w-4,b=9*w-5,p=1.5/a,q=1-1/b;
    const D=Math.max(0,(2*w-1)*z0-(a*densityAt(p)+b*densityAt(q))/9);
    return {J,D,p,q};
  }
  function tail(w,t){return (t+(2*w-1)*Math.min(t,1-t))/4;}
  function clip(w,t){
    const p=1.5/(9*w-4),q=1-1/(9*w-5);
    return w/2*Math.min(t,p)+2/9*Math.max(0,Math.min(q,t)-p)+(1-w)/2*Math.max(0,t-q);
  }
  function profile(r,s,t,d=n){
    let low=tail(r/d,t),high=tail(1-s/d,t),value;
    if(9*r>7*d)value=clip(r/d,t);
    else if(9*s>7*d)value=0.25-clip(s/d,1-t);
    else value=tail(Math.max(2/9,r/d),t);
    const err=2*Math.max(0,value-high,low-value);
    return {low,high,value,err};
  }
  return {info,deck,choose,area,price,profile,clip,n};
})();
