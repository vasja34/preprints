"use strict";
// Exact grids. Every integer product used here is smaller than 2^53.
const crossings = (() => {
  const names = ["AB","BC","CD","DA","AC"];
  const objects = ["A1","A2","A3","B1","B2","B3"];
  const firstDeck = [-3,-1,0,4];
  const sum = a => a.reduce((x,y) => x+y,0);
  const count = n => Array.from(n.toString(2),Number).reduce((a,b) => a+b,0);
  const gcd = (a,b) => b ? gcd(b,a%b) : a;
  function q(x, scale=288) {
    // 288 clears the scalar, card, rank and witness denominators.
    // Network and full-matrix readings have their own denominators.
    const n = Math.round(x*scale);
    if (!Number.isSafeInteger(n) || Math.abs(x*scale-n)>1e-7 || !(scale>0)) {
      throw Error("Value outside the exact display grid.");
    }
    const g = gcd(Math.abs(n),scale);
    return (n<0 ? "−" : "")+Math.abs(n)/g+(scale===g ? "" : "/"+scale/g);
  }
  function windowRank(f,p,h) {
    const m = p**h;
    const residues = new Set();
    for (let i=0; i<m; ++i) residues.add((i*f)%m);
    let length = 0;
    while (p**length<residues.size) ++length;
    if (p**length!==residues.size) throw Error("Expected a prime power.");
    return {m, length, r:length/h, out:[...residues].sort((a,b)=>a-b)};
  }
  function reports(cards, slots, r) {
    const scores = cards.slice().sort((x,y)=>y-x);
    const alpha = slots/4;
    const a = (Math.min(slots,2)-r)/4;
    const b = Math.max(slots-2,0)/4;
    const terms = [1,2,3].map(i => {
      const p = i/4;
      const arm = u => p<=alpha ? u*p/alpha : u+(.5-u)*(p-alpha)/(1-alpha);
      const A = arm(a), B = arm(b), d = p-A-B, gap = scores[i-1]-scores[i];
      return [p,A,B,d,gap,d*gap];
    });
    return {scores,terms,a,b,alpha,price:sum(terms.map(row=>row[5]))};
  }
  function sweep(cards,r) {
    const prices = [1,2,3].map(n=>reports(cards,n,r).price);
    if (r===0) return {prices, profile:null, shape:null};
    const profile = prices.map((c,i)=>c*(i+1)*(3-i)/(4*r));
    const path = [0,...profile,0];
    const shape = path.slice(1).map((x,i)=>4*(x-path[i]));
    return {prices, profile, shape};
  }
  function loops(negative,chord,keep) {
    const m = chord?5:4, scale = 10**m;
    const cycles = [[19,"ABC"],[28,"ACD"],[15,"ABCD"]]
      .filter(([bits])=>bits<2**m && count(negative&bits)%2);
    const length = cycles.length ? Math.min(...cycles.map(([bits])=>count(bits))) : 0;
    const leading = cycles.filter(([bits])=>count(bits)===length).length;
    let numerator=0;
    for (let s=0; s<2**m; ++s) {
      if (cycles.some(([bits])=>(s&bits)===bits)) {
        numerator += keep**count(s)*(10-keep)**(m-count(s));
      }
    }
    return {scale,numerator,cycles:cycles.map(e=>e[1]),length,leading};
  }
  function cutCounts(mask) {
    const selected = objects.filter((_,i)=>mask&(1<<i));
    let within=0, across=0;
    for(let i=0;i<6;i++) for(let j=0;j<i;j++) {
      if (((mask>>i)^(mask>>j))&1) {
        if ((i<3)===(j<3)) within++;
        else across++;
      }
    }
    return {selected,within,across,i:count(mask&7),j:count((mask>>3)&7)};
  }
  return {q, names, objects, firstDeck, windowRank, reports, sweep, loops, cutCounts};
})();
