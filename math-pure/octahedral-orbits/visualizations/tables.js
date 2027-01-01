"use strict";
const squareTests = Object.freeze([
  {d:3, m:12, absent:[5,7], count:4},
  {d:5, m:5, absent:[2,3], count:3},
  {d:-7, m:7, absent:[3,5,6], count:2}
]);

// Projective quaternion arithmetic. After each product the four entries are
// reduced modulo p. Even the unreduced sums are smaller than 4*10^12.
function traceWitness(p,d,s) {
  const mod = x => (x % p + p) % p;
  const inv = ([a,b,c,d]) => [a,-b,-c,-d];
  const mul = ([r,x,y,z],[w,i,j,k]) => [
    r*w-x*i-y*j-z*k, r*i+x*w+y*k-z*j,
    r*j+y*w+z*i-x*k, r*k+z*w+x*j-y*i
  ].map(mod);
  const belongs = v => {
    const nz=v.filter(x=>x!==0);
    return [1,2,4].includes(nz.length) && nz.every(x=>x===nz[0] || x===p-nz[0]);
  };
  if (!Number.isSafeInteger(s) || s<1 || s>=p || mod(s*s)!==mod(d))
    throw Error("Invalid square root");
  const one=[1,0,0,0];
  const columns = {
    "3":[[0,1,0,0],[0,0,1,-1],[0,0,1-s,-1-s],[1,s,0,0],[1,1,0,1+s],[1,1,1+s,0]],
    "5":[[1,-1,-1,-1],[1,-1,-1,1],[2,s-1,-1-s,0],[1,1,-s,-1],[1,1,-1,-s],[1,1,1,s]],
    "-7":[[0,0,1,-1],[1,-1,-1,1],[2,4,-1-s,1-s],[2,2,0,1-s],[1,1,-1,-s],[2,0,1+s,0]]
  };
  const [a,b,c,t,u,v]=columns[d];
  if (columns[d].some(q=>mod(q.reduce((n,x)=>n+x*x,0))===0)) throw Error("Singular motion");
  const starts=[v,u,t,one], ends=[mul(a,v),u,t,one];
  const hit=(g,i)=>belongs(mul(inv(ends[i]),mul(g,starts[i])));
  const masks=[one,a,b,c].map(g=>starts.map((_,i)=>Number(hit(g,i))).join(""));
  if (masks.join(" ")!=="0111 1011 1101 1110") throw Error("Inconsistent deletion tests");
  // Ternary digits -1,0,1. Fix the sign of the first nonzero entry.
  let pool=[];
  for(let k=0;k<81;k++){
    const q=[1,3,9,27].map(j=>Math.floor(k/j)%3-1);
    if(q.find(x=>x!==0)===1 && belongs(q.map(mod))) pool.push(q);
  }
  const counts=[];
  for(const i of [3,2,1,0]){
    pool=pool.filter(g=>hit(g,i));
    counts.push(pool.length);
  }
  if(counts[0]!==24 || counts[3]!==0) throw Error("Incorrect global intersection");
  return {counts,masks,lift:c.map(mod)};
}

