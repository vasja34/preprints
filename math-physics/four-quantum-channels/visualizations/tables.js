"use strict";
// All finite coefficients use integer numerators. Only the Gaussian display is rounded.
const ClockMath = (() => {
  const range = n => Array.from({length:n}, (_,i) => i);
  const bits = (x,k=3) => x.toString(2).padStart(k,"0");
  const digits = s => [...s].map(Number);
  const tick = (x,n) => (x+1)%n;
  const names = {I:"Identity",D:"Dephasing",M:"Mixed",U:"Uniform",F:"Fair flip",
    B:"One-in-four flip",H:"Half identity, half dephasing",T:"Transpose",X:"Chosen coin"};
  const listed = ["I","D","M","U"];
  const questions = ["ai","bj","ij","ab"];
  const addresses = [["0100","1000"],["0101","1010"],["0110","1001"],["0111","1011"],["0000","1100"],["0011","1111"],["0001","0010","1101","1110"]];
  function fraction(n,d) {
    n = BigInt(n); d = BigInt(d);
    let a = n<0n ? -n : n, b = d;
    while (b) [a,b] = [b,a%b];
    return d===a ? String(n/a) : `${n/a}/${d/a}`;
  }
  function coinRow(a,i,k,count) {
    const mask = bits(a^i,k);
    const ways = digits(mask).map(bit => bit ? count : 4-count);
    return {mask, ways, wins:ways.reduce((u,v)=>u*v,1)};
  }
  // Common denominator 4 per position, including the two extreme coins.
  function letter(name,[a,b,i,j],heads=2) {
    const keep = a===i && b===j;
    switch (name) {
      case "I": return keep ? 4 : 0;
      case "D": return keep && i===j ? 4 : 0;
      case "M": return a===b && i===j ? 2 : 0;
      case "U": return i===j ? 2 : 0;
      case "T": return a===j && b===i ? 4 : 0;
      case "H": return keep ? (i===j?4:2) : 0;
      case "F": case "B": case "X": {
        const p = name==="F"?2:name==="B"?1:heads;
        if ((i^a)!==(j^b)) return 0;
        return a===i ? 4-p : p;
      }
      default: throw new Error("Unknown table");
    }
  }
  function factors(name,q,k,heads) {
    return range(k).map(l=>letter(name,q.map(x=>x>>(k-1-l)&1),heads));
  }
  function product(name,q,k,heads) {
    return factors(name,q,k,heads).reduce((u,v)=>u*v,1);
  }
  function flags(q) {
    const [a,b,i,j] = q;
    return [a===i,b===j,i===j,a===b];
  }
  function formulas(q,m) {
    const [A,B,C,D]=flags(q);
    return [+!!(A&&B),+!!(A&&B&&C),C&&D?"1/"+m:0,C?"1/"+m:0];
  }
  const cache = new Map();
  function scan(name,k=3,heads=2) {
    const key=[name,k,heads].join("/");
    if (cache.has(key)) return cache.get(key);
    const n=2**k, total=n**4, boxes=new Map();
    let bad=0, ordinary=0, first=null, collision=null, peak=0;
    for (let index=0; index<total; index++) {
      const q=range(4).map(i=>index>>((3-i)*k)&(n-1));
      const next=q.map(w=>tick(w,n));
      const x=product(name,q,k,heads), y=product(name,next,k,heads);
      if (x!==y) {
        bad++;
        if (!first) first={q,next,x,y};
        if (q[0]===q[1] && q[2]===q[3]) ordinary++;
        peak=Math.max(peak,Math.abs(x-y));
      }
      const code=flags(q).map(Number).join("");
      if (!boxes.has(code)) boxes.set(code,{q,x});
      else if (boxes.get(code).x!==x && !collision) {
        const old=boxes.get(code);
        collision={q:old.q,x:old.x,next:q,y:x,code};
      }
    }
    const result={total,bad,ordinary,first,peak,boxCount:boxes.size,collision};
    cache.set(key,result);
    return result;
  }
  function route(n,prefix) {
    const rows=[{title:"Start",row:range(n)}];
    function apply(title,fn) {rows.push({title,row:rows.at(-1).row.map(fn)});}
    if (n===8) {
      if (prefix) apply("Toggle prefix",x=>x^(prefix*2));
      apply("Back two",x=>(x+6)%8);
      apply("Last bit to front",x=>(x>>1)+4*(x%2));
      apply("Tick",x=>tick(x,8));
      apply("Undo rotation",x=>(x*2)%8+(x>>2));
      if (prefix) apply("Restore prefix",x=>x^(prefix*2));
    } else {
      apply("Decrease last digit",x=>x%3===0 ? x+2 : x-1);
      apply("Tick",x=>tick(x,9));
    }
    return rows;
  }
  function rank(m,s,t) {
    const cells=Array(s).fill(1);
    if (m>s) cells.push(m-s);
    const h=-cells.reduce((acc,c)=>acc+(c/m)*Math.log(c/m),0);
    // Integrated exponential series for t in {0,1,2}, 2 to 9 words.
    const z=t/Math.sqrt(2*h);
    let power=z, acc=power;
    for(let j=1;j<70;j++) {
      power*= -z*z/j;
      acc+=power/(2*j+1);
    }
    return {cells,h,tail:0.5-acc/Math.sqrt(Math.PI)};
  }
  function alternative(group) {
    return addresses[group].map(q=>{
      const base=letter("M",digits(q));
      const delta=group>=4 && q[0]==="1" ? -1 : 1;
      return [q,fraction(base,4),fraction(base+delta,4)];
    });
  }
  // An entry survives only at the same output pair. For all other outputs both terms vanish.
  function stability(power) {
    const D=1n<<BigInt(power), keep=power===0 ? D : D-1n;
    const den=D**3n;
    function numerator(i,j) {
      const distance=BigInt(digits(bits(i^j)).reduce((a,b)=>a+b,0));
      return keep**distance * D**(3n-distance);
    }
    let defect=0n, pair=[0,0];
    for(const i of range(8)) for(const j of range(8)) {
      const delta=numerator(i,j)-numerator(tick(i,8),tick(j,8));
      const abs=delta<0n?-delta:delta;
      if (abs>defect) {defect=abs; pair=[i,j];}
    }
    return {pair,defect,den,inBudget:defect*4587520n<=den};
  }
  return {range,bits,digits,tick,names,listed,questions,addresses,fraction,coinRow,letter,
    factors,product,flags,formulas,scan,route,rank,alternative,stability};
})();
