"use strict";
function privateCurve(b,[a1,a2,a3,a4]) {
  const loads=b?[a4,a1+a2+a4,a1+a3,a2+a3]:[a1+a2+a3,a1+a4,a2+a4,a3];
  const slopes=[...loads].sort((x,y)=>y-x);
  const curve=[0];
  for(const v of slopes)curve.push(curve.at(-1)+v);
  return {loads,slopes,curve,e:loads.reduce((s,x)=>s+x*x,0)};
}
function reward(p,j){
  return (p.curve[Math.floor(j/2)]+p.curve[Math.ceil(j/2)])/2;
}
function scanProbe(p,j) {
  const es=[1,2,3].map(k=>j+k/4).map(t=>p.slopes.reduce((s,r)=>
    s+(r>=t ? r*r+t*t : (r+t)**2/2),0));
  return {es,n:(es[0]-2*es[1]+es[2])*16-4};
}
function reduced(a,b) {
  let x=a,y=b;
  while(y) {const t=x%y;x=y;y=t;}
  return b===x?String(a/x):a/x+"/"+b/x;
}
function commonContact(fixed) {
  const w=fixed?[16,16,23,7]:[12,12,24,12];
  const t=fixed?35:36;
  const loads=privateCurve(true,w).loads;
  const x=loads.map(v=>Math.max(v,(v+t)/2)),y=loads.map((r,i)=>r+t-x[i]);
  const joint=y.reduce((s,v)=>s+v,0);
  const [a,b,c,d]=x;
  return {paid:[b+c,b+d,c+d,a+b,joint,joint].map(v=>v/6),
    value:reduced([...x,...y].reduce((s,v)=>s+v*v,0),36)};
}
function diamondRate(x,y) {
  const k=Math.max(2*x,3*y),z=Math.max(6*x-k,0);
  const note=(2*k>6*y?"The fourth cut has slack.":k+z>6*x?"The first three cuts have slack.":"All four cuts meet their requested levels.");
  return {k:reduced(k,6),z:reduced(z,6),total:reduced(2*k*k+z*z,36),prod:reduced(3*x*x+y*y,2),note};
}
