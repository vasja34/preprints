"use strict";
const Switches=(()=>{
  const {sqrt,exp,log,sin,PI}=Math, A=[6,18,18,6], signs=[-3,-1,1,3];
  const base=signs.flatMap((x,i)=>Array(A[i]).fill(x));
  const deck=[[0,3,3,0],[5,0,12,1],[1,12,0,5],[0,3,3,0]].flatMap(row=>row.flatMap((n,i)=>Array(n).fill(signs[i])));
  function fraction(a,b){
    let x=a,y=b;
    while(y){const z=x%y;x=y;y=z;}
    return b===x?String(a/x):String(a/x)+"/"+String(b/x);
  }
  function trace(mode){
    const cards=mode===1?base.map(x=>-x):mode===2?base:deck;
    const total=[0],cost=[0];
    cards.forEach((v,i)=>{total.push(total[i]+v);cost.push(cost[i]+Math.abs(v-base[i]));});
    return {cards,base,total,cost};
  }
  function target(units){
    const pass=units<=112;
    return {pass,scalar:fraction(units,144),marked:pass?fraction(units,112):null,
            missing:pass?"0":fraction(units-112,144)};
  }
  function H(x){
    if(x>=8)return 1;
    let p=x, s=x;
    for(let j=1;j<=115;j+=1){
      p*=x*x/(1+2*j);s+=p;
      if(p<1e-18*s)break;
    }
    return sqrt(2/PI)*exp(-x*x/2)*s;
  }
  function branches(a){
    const l=.22982415985,t=1.33532014013;
    if(a>=t)return {tail:true,l};
    const uof=v=>sqrt(-2*log(exp(-l*l/2)-exp(-v*v/2)));
    let x=sqrt(l*l+2*log(2)),y=9;
    for(let j=0;j<60;j+=1){
      const v=(x+y)/2;
      if(H(v)-H(uof(v))<H(a))x=v;else y=v;
    }
    const v=(x+y)/2,u=uof(v);
    return {v,u,p:u/(u+v),tail:false};
  }
  const cache=new Map();
  function walk(n){
    if(cache.has(n))return cache.get(n);
    const c=n/100,a=exp(-.5*(PI/c)**2);
    function h(z){
      let v=z;
      for(let j=1;j<10;j+=1)v+=2*c/PI*(a**(j*j))*sin(j*PI*z/c)/j;
      return v;
    }
    function inv(y){
      let x=y-c,z=y+c;
      for(let i=0;i<47;i+=1){
        const m=(x+z)/2;
        if(h(m)<y)x=m;else z=m;
      }
      return (x+z)/2;
    }
    const samples=256;
    let cost=0;
    for(let j=0;j<samples;j+=1){
      const u=c*(j+.5)/samples;
      cost+=(inv(u+c)-inv(u)-c)**2/samples;
    }
    const mass=.5-((1-H(c))-(1-H(2*c))+(1-H(3*c)));
    const step=c-4*c*a/PI/(1-a**3);
    const median=1/sqrt(2*PI)-Math.max(0,mass)*Math.max(0,step);
    const out={cost,median};cache.set(n,out);
    return out;
  }
  return {trace,fraction,target,H,branches,walk};
})();
