"use strict";
// Keep only maximal incidence rows at each dimension. All weights are nonnegative.
// The browser tests reconstruct this list independently from the complete census.
function maximalRows(key) {
  const one="0001 0010 0100 1000", four="1122 1212 1221 2112 2121 2211";
  const sizes=key<2 ?
    ["0000",one,"0002 0020 0200 1111 2000","1112 1121 1211 2111",four,"2222"] :
    ["0000",one,"0002 0020 0111 0200 1011 1101 1110 2000",
     "0121 0211 1021 1112 1120 1201 1210 2011 2101 2110",four,"2222"];
  return sizes.map(row=>row.split(" "));
}
function ratio(a,b) {
  let u=Math.abs(a),v=b;
  while(v){const r=u%v;u=v;v=r;}
  return b===u?String(a/u):a/u+"/"+b/u;
}
function fourthLine(key) {
  const e=["0","1","α","α²"];
  return key<2 ? ["1",e[key+2],"0"] : [e[Math.floor((key-2)/4)],e[(key-2)%4],"1"];
}
function priceFor(key,vote,s) {
  const rows=maximalRows(key);
  const w=[1,2,3,4].map(x=>1+Number(x===vote)),mass=vote?5:4;
  const norm=3*s*s+2*(20-s)*(20-s);
  const inside=key<2, best=inside?500:480;
  let failure=null;
  for(let d=0;d<=5;d++) {
    const cap=3*s*Math.min(d,2)+2*(20-s)*Math.max(0,d-2);
    for(const row of rows[d]) {
      const load=w.reduce((a,b,j)=>a+b*Number(row[j]),0);
      if(!failure && 60*load>mass*cap)failure={d,row,lhs:ratio(load,mass),rhs:ratio(cap,60)};
    }
  }
  return {w,inside,heads:ratio(s,20),feet:ratio(20-s,30),failure,
    valid:!failure,optimal:!failure&&norm===best,rho:ratio(norm,1200),
    min:ratio(best,1200),rate:ratio(1200,best),cost:ratio(1200-best,best)};
}
function graphFor(d,k) {
  const D=2*d+k,j=k?Math.floor(2*d/k):0;
  const a=k?2*d*((j+1)**2+j*(j+2))-D*j*(j+1):1;
  const b=k?4*d*(j+1)*(j+2):2;
  return [ratio(a,b),ratio(5*d-D,6*d),ratio((16*a-4*b)*d,b*D),ratio(a*D-b*d,b*D)];
}
