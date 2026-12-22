"use strict";
/*
 * Arithmetic of the local exercises. A bit string is an integer mask in 0..15.
 * One unit of height is four integer ticks. Compare rational thresholds by
 * cross multiplication. No chart coordinate is used to compute an answer.
 */
const heightLab = (() => {
  const range = n => Array.from({length:n}, (_, i) => i);
  const bits = n => n.toString(2).padStart(4, "0");
  const gcd = (a,b) => b === 0 ? a : gcd(b, a % b);
  function frac(n,d=1) {
    if (!Number.isSafeInteger(n) || !Number.isSafeInteger(d) || d < 1)
      throw Error("Expected an integer numerator and a positive integer denominator");
    if (n === 0) return "0";
    const h = gcd(Math.abs(n),d);
    return (n < 0 ? "−" : "") + Math.abs(n)/h + (d === h ? "" : "/" + d/h);
  }
  const rank = n => {
    const i = [1,2,4,8,16].indexOf(n);
    if (i < 0) throw Error("Unexpected subgroup size");
    return i;
  };
  function plane(s,t) {
    if (![s,t].every(z => /^[01]{4}$/.test(z) && z !== "0000") || s === t)
      throw Error("Use two different nonzero strings, each containing four bits.");
    const a = parseInt(s,2), b = parseInt(t,2);
    return [0,a,b,a^b];
  }
  const U = plane("1000","0100");
  const choices = {
    A:["0100","0010"], B:["1000","0100"], apart:["0010","0001"]
  };
  function plan(word,order) {
    const sum = word === "sum";
    const first = order === "z";
    const labels = sum ? ["U + V","U ∩ V"] :
      [first ? "all z" : "all x", first ? "x at z = 0" : "z at x = 0",
       "first zero","other zero","free y + V","free x + U"];
    return {word, order, labels, names:sum ? ["F1","G1"] : ["F1","F2","G1","G2","G3","G4"],
            d:sum ? 1 : 2, m:sum ? 1 : 4};
  }
  function key(spec,vecs) {
    const V = plane(...vecs);
    const rows = U.map(x => V.map(y => x^y));
    const outputs = new Set(rows.flat());
    const overZero = U.filter((x,i) => rows[i].includes(0));
    if (outputs.size * overZero.length !== 16) throw Error("Lost a pair");
    const sum = spec.word === "sum";
    const entries = sum || spec.order === "z" ? [[...outputs],overZero] : [U,V];
    const counts = entries.map(row=>row.length);
    if (!sum) entries.push([0],[0],range(16),range(16));
    const values = entries.map(row => rank(row.length)-4);
    const total = values.reduce((a,b) => a+b,0);
    if (total !== (sum ? -4 : -12)) throw Error("The accounting total changed");
    return {V, rows, outputs:[...outputs].sort((a,b)=>a-b), overZero, counts, values, entries, total,
            height:values.slice(0,spec.d).reduce((a,b)=>a+b,0), defect:rank(outputs.size)-2};
  }

  function lifted(row) {
    // Lift modulo four before doubling. Halving acts only on the even part.
    const twice = row.map(mask => [...bits(mask)].map(v => (2*Number(v))%4));
    const half = twice.filter(t => t.every(x=>x%2===0)).map(t=>t.map(x=>x/2));
    const reduce = tuples => [...new Set(tuples.map(t=>t.map(x=>x%2).join("")))];
    const levels = [reduce(twice),reduce(half)];
    return {twice,levels,weights:levels.map(set=>rank(set.length))};
  }
  // The public schedulers get only a list of names and two strict-bit callbacks.
  function reader(spec,vecs,viaLayer=false) {
    const {entries,values} = key(spec,vecs);
    const units = viaLayer ? entries.flatMap(row => lifted(row).weights) : values;
    return (i,n,d) => {
      if (!Number.isInteger(i) || i < 0 || i >= units.length) throw Error("Unknown row");
      return 4*n < units[i]*d;
    };
  }
  function grid(spec,ask,keep,k,viaLayer=false,limit=Infinity) {
    if (!Number.isSafeInteger(k) || k < 1) throw Error("Invalid mesh");
    const ticks = viaLayer ? range(k+1) : range(2*k+1).map(i => i-k);
    const names = viaLayer ? spec.names.flatMap(n => [n+"·1",n+"·2"]) : spec.names;
    const length = names.length*ticks.length;
    const calls = [];
    for (let i=0; i<names.length; i++) {
      for (const n of ticks) {
        if (calls.length >= limit) break;
        const a = ask(i,n,k), b = keep(i,n,k);
        calls.push({index:calls.length+1,row:i,name:names[i],n,k,a,b,breaks:a&&!b});
      }
    }
    const first = calls.find(c => c.breaks);
    const scale = viaLayer ? 2 : 1;
    const interval = !first && calls.length === length ?
      [frac(-scale*spec.m,k),frac(scale*spec.d,k)] : null;
    return {calls,first,interval,length,names,ticks};
  }
  function bisect(spec,ask,keep,rounds) {
    if (!Number.isSafeInteger(rounds) || rounds < 0 || rounds > 8) throw Error("Invalid round count");
    const den = 2**rounds;
    let used = 0;
    const rows = spec.names.map((name,i) => {
      let lo = -den, hi = 0;
      const steps = [];
      for (let r=0;r<rounds;r++) {
        const mid = (lo+hi)/2, bit = ask(i,mid,den);
        steps.push({q:frac(mid,den),bit});
        if (bit) lo = mid; else hi = mid;
      }
      const reply = lo === -den ? null : keep(i,lo,den);
      if (reply !== null) used++;
      return {name,steps,lo:frac(lo,den),hi:frac(hi,den),reply};
    });
    const first = rows.find(t => t.reply === false);
    return {rows,first,source:rows.length*rounds,target:used,
            interval:first ? null : [frac(-spec.m,den),frac(spec.d,den)]};
  }

  function axes(mode) {
    const inspect = points => {
      const images = points.map(([x,y]) => mode === "diagonal" ? x^y : x);
      const image = new Set(images).size, fibre = images.filter(z => !z).length;
      return {images,image,fibre,bit:(mode === "fibre" ? fibre : image)>1};
    };
    return {N:inspect([[0,0],[0,1]]), E:inspect([[0,0],[1,0]])};
  }
  function slope(c) {
    // Record one active channel. Two independent channels are active out of four.
    const pairs = range(4).map(x => [x,(c*x)%4]);
    const counts = S => [new Set(S.map(t => t[1])).size,S.filter(t => !t[1]).length];
    const halves = S => S.filter(t => t.every(x => x%2===0)).map(t => t.map(x=>x/2));
    const reduce = S => Array.from(new Set(S.map(([x,y]) => (x%2)*2+(y%2)))).map(t=>[t>>1,t%2]);
    const coord = counts(pairs).map(n => 2*rank(n)-8);
    let current = pairs.map(t => t.map(x => 4*x));
    const rows = [];
    const layer = [-8,-8];
    for (const mod of [16,8,4,2]) {
      const residues = reduce(current), weights = counts(residues).map(n => 2*rank(n));
      rows.push({mod,current,residues,weights});
      weights.forEach((v,i) => { layer[i]+=v; });
      current = halves(current);
    }
    if (coord[0]+coord[1] !== -12 || layer[0]+layer[1] !== -12) throw Error("Wrong total");
    return {pairs,coord,rows,layer};
  }
  function scalar(p,t,s1,s2,q) {
    if (![2,3,5,7].includes(p) || !Number.isSafeInteger(t) || !t ||
        Math.abs(t)>1000000) throw Error("Use a nonzero integer from −1,000,000 to 1,000,000.");
    let a=Math.abs(t),v=0;
    while (a%p===0) {v++;a/=p;}
    const sum=-Math.min(v,1), cut=-1-sum;
    const records=[s1,s2].map(depth=>Math.min(v,depth));
    return {v,sum,cut,yes:[2*sum>q,2*cut>q],records};
  }
  return Object.freeze({range,frac,bits,rank,plane,U,choices,plan,key,lifted,reader,grid,bisect,axes,slope,scalar});
})();
