"use strict";
function commonGrid(j, mask, probe, power){
  const cuts = [j];
  for(let k=j+1;k<16;k++)if(mask & (1<<(k-1)))cuts.push(k);
  cuts.push(16);
  const widths=cuts.slice(1).map((x,i)=>x-cuts[i]), n=widths.length;
  const cubes=widths.reduce((s,x)=>s+x*x*x,0), p=j/16, mass=[j,...widths].map(x=>x/16);
  const floor=4096-j**3-2*cubes, upper=4096-j**3;
  const entropy=mass.reduce((s,x)=>s-x*Math.log2(x),0);
  const col=14*n+2, forced=20*n+3, q=10**power;
  const loss=14*col/(Math.PI*Math.sqrt(q-1));
  const left=p*(1-p)-loss;
  const line=probe/64, point=probe/4;
  const lo=cuts.filter(x=>x<=point).pop()??0, hi=cuts.find(x=>x>point)??16;
  const inside=line<p, gap=inside?probe*(4*j-probe):(probe-4*lo)*(4*hi-probe);
  const scale=inside?256*j:8192;
  const a=Math.min(p/4,(1-p)/2), cap=j===8?1/16:upper/49152-(1-p)*a*a/8;
  return {cuts,widths,cubes,n,floor,upper,entropy,col,forced,loss,left,lo,hi,inside,gap,scale,q,cap};
}
function simple(n,d){
  let a=Math.abs(n), b=d;
  while(b){[a,b]=[b,a%b];}
  return d===a?String(n/a):String(n/a)+"/"+String(d/a);
}
