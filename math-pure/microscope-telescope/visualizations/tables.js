"use strict";
// Arithmetic is exact. Only drawing coordinates are converted to pixels.
const experiment = (() => {
  class Fraction {
    constructor(n, d = 1n) {
      n = BigInt(n); d = BigInt(d);
      if (d <= 0n) throw RangeError("Use a positive denominator.");
      let a = n < 0n ? -n : n, b = d;
      while (b) [a, b] = [b, a % b];
      this.n = n / a; this.d = d / a;
    }
    static of(x) { return x instanceof Fraction ? x : new Fraction(x); }
    static parse(text) {
      const s = text.trim();
      if (!s || s.length > 24) throw RangeError("Enter a fraction or a decimal of at most 24 characters.");
      if (/^-?\d+\/\d+$/.test(s)) return new Fraction(...s.split("/"));
      if (/^-?(?:\d+\.?\d*|\.\d+)$/.test(s)) {
        const digits = (s.split(".")[1] || "").length;
        return new Fraction(s.replace(".", ""), 10n**BigInt(digits));
      }
      throw RangeError("Use a fraction like 1/3 or a decimal like 0.25.");
    }
    plus(x) {
      x = Fraction.of(x);
      return new Fraction(this.n*x.d+x.n*this.d,this.d*x.d);
    }
    times(x) {
      x = Fraction.of(x);
      return new Fraction(this.n*x.n,this.d*x.d);
    }
    minus(x) { return this.plus(Fraction.of(x).times(-1)); }
    over(x) { return new Fraction(this.n, this.d * BigInt(x)); }
    cmp(x) {
      const y = this.minus(x).n;
      return y === 0n ? 0 : y < 0n ? -1 : 1;
    }
    approx() { return Number(this.n) / Number(this.d); }
    toString() { return this.d === 1n ? String(this.n) : this.n + "/" + this.d; }
  }
  const units = x => new Fraction(x,1536).toString();
  const range = arr => arr[0] === arr[1] ? units(arr[0]) : "[" + units(arr[0]) + ", " + units(arr[1]) + "]";
  const sum = (a,b) => [a[0]+b[0], a[1]+b[1]];
  const fixed = value => [value, value];
  // The unit here is one 1536th of one layer in one row.
  function rank(rows, type, den) {
    if (rows.includes("R")) {
      if (rows.includes("X") || rows.includes("Z")) return fixed(0);
      return fixed(rows.includes("Y") ? 768/den : 768);
    }
    if (type === "B" && rows === "XYZ") return den === 2 ? [256,384] : [0,24];
    return fixed(1536 / den**rows.length);
  }
  function read(s, type, den) {
    const rows = "R" + s.panel;
    const prefix = rows.slice(0,s.i);
    const suffix = rows.slice(s.i);
    const lost = s.k * Array.from(prefix).reduce((ans,r) => ans + 1536 - rank(r,type,den)[0],0);
    const active = s.h === s.k && s.j === rows.length+1;
    const initial = rank(rows,type,den)[0];
    const after = rank(suffix,type,den);
    const value = active ? [lost + initial - after[1], lost + initial - after[0]] : fixed(lost);
    return {prefix,suffix,active,lost,initial,after,value};
  }
  function result(s) {
    const leftA = read(s,"A",s.den), leftB = read(s,"B",s.den);
    const rightA = read(s,"A",2), rightB = read(s,"B",2);
    const ab = sum(leftA.value,rightB.value), ba = sum(leftB.value,rightA.value);
    return {leftA,leftB,rightA,rightB,ab,ba,apart: ab[1] < ba[0]};
  }
  function decode(text, tolerance) {
    const loss = Fraction.parse(text), error = Fraction.parse(tolerance);
    if (error.cmp(0) < 0) throw RangeError("Use a nonnegative error bound.");
    const touches = error.times(2).cmp(43) >= 0;
    const fits = (low,high) => loss.plus(error).cmp(low) >= 0 && loss.minus(error).cmp(high) <= 0;
    const order = touches ? "unsupported" : fits(259,387) ? "AB" : fits(192,216) ? "BA" : "reject";
    return {order,loss,error};
  }
  function masks(s) {
    const bits = Math.ceil(Math.log2(s.n)), rows = [];
    let label = "";
    for (let bit = bits-1; bit >= 0; --bit) {
      const raised = Array.from({length:s.n}, (_,j) => Boolean((j >> bit) & 1));
      let F = 0, S = 0;
      raised.forEach((up,j) => {
        const a = up ? 3 : 192, b = up ? s.d : 64*s.d;
        F += 768*s.h - a;
        S += 768*s.h - (j+1 === s.site ? b : a);
      });
      const residual = F-S;
      if (residual > 21 && residual < 64) throw RangeError("Inconsistent mask reading.");
      const digit = residual <= 21 ? "1" : "0";
      label += digit;
      rows.push({raised,F,S,residual,digit});
    }
    const position = label ? Number.parseInt(label,2)+1 : 1;
    if (position > s.n) throw RangeError("Unused binary label.");
    return {rows,label,position};
  }
  // Extremal witness for one choice of the two levels. Each table entry
  // belongs to an ordered word, before counting the orders.
  function threshold(mass, budget) {
    const p = Fraction.parse(mass), error = Fraction.parse(budget);
    const half = new Fraction(1,2), sixth = new Fraction(1,6), base = new Fraction(1,24);
    if (p.cmp(0) <= 0 || p.cmp(half) > 0) throw RangeError("Choose a mass above zero and at most 1/2.");
    if (error.cmp(0) < 0) throw RangeError("Use a nonnegative error on the whole sum.");
    const square = p.times(p), cube = square.times(p);
    const t = square.cmp(cube.plus(base)) < 0 ? square : cube.plus(base);
    const ab = cube.plus(sixth), ba = t.plus(new Fraction(1,8));
    const gap = ab.minus(ba), safe = gap.cmp(error.times(2)) > 0;
    let cells;
    if (p.times(3).cmp(1) <= 0) {
      const a = p.over(2).minus(square).over(3), c = square.minus(t).over(3);
      const high = square.plus(a).minus(c);
      cells = [[sixth.over(2)], [sixth.minus(high),high],
        [sixth.over(2).minus(a.times(4)),a.times(2).minus(c),c.times(2)],
        [sixth.minus(p.over(2)),a,c,t]];
    } else {
      const middle = half.minus(p);
      cells = Array.from({length:4},(_,i) => Array.from({length:i+1},(_,j)=>{
        let weight = new Fraction(1);
        for (let k=0; k<3; ++k) weight = weight.times(k<j ? p : k<i ? middle : half);
        return i===j ? weight.plus(base.times((-1)**(3-i))) : weight;
      }));
    }
    // Use the least common denominator to turn the weights into square counts.
    const total = cells.flat().reduce((n,f)=>n*new Fraction(n,f.d).d,1n);
    const counts = cells.map(row=>row.map(f=>String(f.n*(total/f.d))));
    return {p,error,t,ab,ba,gap,safe,counts,total,midpoint:ab.plus(ba).over(2)};
  }
  // Coordinates in the ordered basis a,b,c,d are the base-three digits
  // of a vector, starting at the units digit. Enumerate actual spans.
  function lineTest(v) {
    const add = (x,y) => {
      let code = 0;
      for (let p=1; p<81; p*=3) code += p*((Math.floor(x/p)%3+Math.floor(y/p)%3)%3);
      return code;
    };
    const span = (...rows) => rows.reduce((s,g)=>{
      const next = new Set(s);
      for (const x of s) {next.add(add(x,g)); next.add(add(add(x,g),g));}
      return next;
    },new Set([0]));
    const dim = s => [1,3,9,27,81].indexOf(s.size);
    const common = (s,t) => new Set([...s].filter(x=>t.has(x)));
    const meet = (s,t) => dim(common(s,t));
    const x = span(1,27), y = span(9,27), z = span(v,27);
    const line = span(v), plane = span(1,9), reference = span(4,36);
    const inPlane = [...common(line,plane)].sort((a,b)=>a-b);
    const sum = dim(span(1,9,v,27));
    const xz = meet(x,z), yz = meet(y,z), rz = meet(reference,z);
    const aux = meet(span(1,9,27),z);
    const valid = sum === 3 && xz===1 && yz===1 && rz===0 && aux===2;
    return {sum,xz,yz,rz,aux,inPlane,valid};
  }
  return {lineTest,Fraction,units,range,read,result,decode,masks,threshold};
})();
