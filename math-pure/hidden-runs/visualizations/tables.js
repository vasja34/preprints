"use strict";
const Dates=(()=>{
  function water(a,b,c) {
    const v=a+b+c, h=Math.min(v/2,v-Math.max(a,b,c));
    return {h,delta:[a,b,c].reduce((u,q)=>u+q*Math.max(0,h-q),0)};
  }
  const marked=(m,j)=>Boolean(m & (1<<j));
  const dates=m=>Array.from({length:8},(_,i)=>i).filter(i=>marked(m,i));
  const occurrences=m=>[0,1,2,3,4].filter(i=>(m & (11<<i))===(11<<i));
  const menu=new Map();
  function analyse(m){
    if(menu.has(m))return menu.get(m);
    const rows=dates(m),heads=occurrences(m);
    function optimum(withEdges) {
      let x=Array(8).fill(0);
      for(let n=0;n<480;n+=1){
        const y=x.slice();
        for(const i of rows){
          for(const j of rows){
            const k=Math.abs(i-j);
            if(k>=1&&k<=3)y[i]+=x[j]*(k===2?1:5)/24;
          }
        }
        if(withEdges){
          for(const i of heads){
            const h=water(x[i],x[i+1],x[i+3]).h;
            for(const j of [i,i+1,i+3])y[j]+=Math.max(0,h-x[j])/24;
          }
        }
        let change=0;
        for(const i of rows){
          const z=Math.max(0,x[i]+(16/17)*(1-y[i]));
          change=Math.max(change,Math.abs(x[i]-z));
          x[i]=z;
        }
        if(change<1e-13)break;
      }
      return x.reduce((a,b)=>a+b,0);
    }
    const d=optimum(false),t=optimum(true);
    const answer={d,t,gap:d-t,rows,heads};
    menu.set(m,answer);
    return answer;
  }
  function thinning(p){
    let total=0;
    for(let m=1;m<256;m+=1){
      const {rows,gap}=analyse(m);
      if(gap>0)total+=gap*p**(rows.length-1)*(1-p)**(8-rows.length)/8;
    }
    return total;
  }
  function runs(r){
    const H=(r-1)*(r*r+3),d=(2*r*r+5)/(r*r+3);
    return {H,bits:r+(r-1)*(r+1+r*r-3*r+1),d:1/d,t:1/(d+r/((r-1)*H))};
  }
  return {water,analyse,thinning,runs,marked};
})();
