"use strict";
// Pure finite model. Counts, determinants and every branch below are integral.
// Floating-point values appear only in the optional displays of logarithms.
const SmithModel = (() => {
  class InputError extends Error {}
  function requireInput(ok, message) { if (!ok) throw new InputError(message); }
  function int(raw, min, max, label) {
    raw = String(raw).replaceAll('−','-');
    const num = Number(raw);
    requireInput(/^-?\d+$/.test(String(raw).trim()) && Number.isSafeInteger(num) && min <= num && num <= max,
      `Use a whole number from ${min} to ${max} for ${label}.`);
    return num;
  }
  const range = n => Array.from({ length:n }, (_, i) => i);
  const sum = xs => xs.reduce((a, b) => a + b, 0);
  const product = xs => xs.reduce((a, b) => a * b, 1);
  const gcd = (a, b) => b ? gcd(b, a % b) : a;
  const pow = (base, n) => BigInt(base) ** BigInt(n);
  function frac(a, b) {
    const d = gcd(a, b);
    return d === b ? String(a / b) : (a / d) + "/" + (b / d);
  }

  function budget(p, q, d) {
    const n = p + q;
    const bottom = pow(p, 2*p) * pow(q, 2*q), top = pow(n, 2*n);
    const left = BigInt(d) * bottom;
    const entropy = x => -x * Math.log(x);
    const allowance = 2 * (entropy(p/n) + entropy(q/n));
    const cost = Math.log(d)/n;
    return {n, bottom, top, left, cap: top/bottom, allowance, cost,
            sign: left === top ? 0 : left < top ? 1 : -1,
            slack: left === top ? 0 : (allowance-cost)/2};
  }

  // m <= 4, |a| <= 6. Even the sum of all absolute products is <= 31104.
  // A common denominator of at most 6 * 31104^2 is safe as an integer Number.
  function assignments(block) {
    const m = block.length, used = new Set(), perm = [], weights = [];
    function visit(i, inversions, value) {
      if (i === m) {
        weights.push({perm:perm.slice(), signed:inversions%2 ? -value : value});
        return;
      }
      for (let j=0; j<m; ++j) {
        if (used.has(j) || !block[i][j]) continue;
        const count = perm.filter(k => k > j).length;
        perm.push(j); used.add(j);
        visit(i+1, inversions+count, value*block[i][j]);
        perm.pop(); used.delete(j);
      }
    }
    visit(0, 0, 1);
    return weights;
  }
  function det(block) { return sum(assignments(block).map(w => w.signed)); }

  function flag(rows, columns, side) {
    const m = rows.length, basis = [], keep = [];
    rows.forEach((r,j) => {
      if (r === side || r === 'V') basis.push(range(m).map(k => +(k === j)));
    });
    const start = basis.length;
    columns.forEach((v,i) => {
      if (basis.length === m) return;
      const block = [...basis, v];
      for (let mask=1; mask < (1 << m); ++mask) {
        const on = (_,j) => mask & (1 << j);
        if (range(m).filter(on).length !== block.length) continue;
        if (det(block.map(col => col.filter(on)))) {
          keep.push(i); basis.push(v); break;
        }
      }
    });
    const rank = basis.length;
    if (rank !== m) return {rank, keep};
    const weights = assignments(basis);
    const volume = Math.abs(det(basis));
    const total = sum(weights.map(w => Math.abs(w.signed)));
    const table = range(m).map(() => columns.map(() => 0));
    for (const {perm, signed} of weights)
      keep.forEach((ix,k) => { table[perm[start+k]][ix] += Math.abs(signed); });
    return {rank, keep, basis, volume, total, table, weights:weights.map(w => Math.abs(w.signed))};
  }
  function flags(rowInput, columnInput, p, q, d) {
    const rows = [...rowInput.toUpperCase().trim()];
    requireInput(/^[0UWV]{1,4}$/.test(rows.join('')), 'Write one to four row letters from 0, U, W, V.');
    const m = rows.length, n = p + q;
    const cols = columnInput.trim() ? columnInput.split('|').map(c => {
      const parts = c.split(',');
      requireInput(parts.length === m, 'Each column needs one entry per row.');
      return parts.map(a => int(a, -6, 6, 'each entry'));
    }) : [];
    requireInput(cols.length <= 4, 'This instrument takes at most four columns.');
    const x = flag(rows, cols, 'U'), y = flag(rows, cols, 'W');
    const z = rows.filter(s => s === '0').length;
    const c = x.keep.filter(k => y.keep.includes(k)).length;
    const full = x.rank === m && y.rank === m;
    const header = {rows, cols, x, y, c, z, full, m, n};
    if (!full) return header;
    const total = pow(d,c-z) * pow(x.volume,p) * pow(y.volume,q);
    const den = n*x.total*y.total;
    const pay = rows.map((_,j) => cols.map((_,i) => p*y.total*x.table[j][i] + q*x.total*y.table[j][i]));
    const left = rows.map(r => ({'0':n,U:q,W:p,V:0})[r]);
    const gained = cols.map((_,i) => p*x.keep.includes(i) + q*y.keep.includes(i));
    if (!pay.every((a,j) => sum(a)*n === den*left[j] && a.every((v,i) => !v || cols[i][j])) ||
        !gained.every((v,i) => sum(pay.map(a => a[i]))*n === den*v))
      throw Error('Unsupported entry or incorrect marginal');
    const eta = t => t === 0 ? 0 : -t*Math.log(t);
    const price = sum(left.map(v => eta(1-v/n))) + sum(pay.map((a,j) =>
      sum(a.map((v,i) => v ? eta(v/den) + v/den*Math.log(Math.abs(cols[i][j])) : 0))));
    return {...header, total, pay, den, left, gained, price, cost: Math.log(Number(total))/n};
  }

function reading(m, d1, d2) {
    requireInput(d1 % d2 === 0, "The second size must divide the first. Reorder or change the sizes.");
    const index = (a,b) => {
      const first = gcd(a,m) * gcd(b,m);
      return [first,a*b/first];
    };
    const a = range(4).filter(i => m*i % 4 === 0);
    const b = ['00','01','10','11'].filter((_,i) => !i || m%2 === 0);
    return {a, b, first:index(4,1), second:index(2,2), user:index(d1,d2)};
  }

  function grid(b) {
    const out = [];
    const used = new Set();
    for (let p=2; p<=b; p++) {
      if (used.has(p)) continue;
      for (let i=p*p; i<=b; i+=p) used.add(i);
      for (let u=p; u<=b; u*=p) out.push({p,u});
    }
    return out;
  }
  const powers = new Map(grid(4096).map(({p,u})=>[u,p]));
  function candidates(b,r) {
    const sets = [];
    for (let a=1; a<=b; a++) {
      if (r === 1) sets.push([a]);
      else for (let d=1; d<=a && d*a<=b; ++d)
        if (a%d === 0) sets.push([a,d]);
    }
    return sets;
  }
  const answer = (ds,u) => ds.filter(d => d%u === 0).length;
  function makeFactors(cells,x,r) {
    return range(r).map(i => product(cells.filter(({u})=>x.get(u)>i).map(a=>a.p)));
  }
  function complete(b,r,record) {
    const obs = new Map(), cells = grid(b);
    for (const token of record.split(/\s+/).filter(Boolean)) {
      requireInput(/^\d+=\d+$/.test(token), 'Each reply needs a prime power, an equals sign and a width. Try 8=1.');
      const [u,v] = token.split('=').map(Number);
      requireInput(powers.has(u), 'Choose a positive power of a prime from 2 to 4096. Six, for example, has two distinct primes.');
      requireInput(v <= r, 'A width cannot exceed the number of dials.');
      requireInput(!obs.has(u) || obs.get(u) === v, `Two replies disagree at ${u}.`);
      requireInput(u<=b || v===0, `A positive width at ${u} forces the order above ${b}.`);
      obs.set(u,v);
    }
    const x = new Map();
    for (const {p,u} of cells) {
      let h = 0;
      for (let v=u; v<=b; v*=p) h = Math.max(h,obs.get(v) || 0);
      requireInput(!obs.has(u) || obs.get(u) === h,
        `At ${u} the recorded width is ${obs.get(u)}. A deeper reply already forces at least ${h}.`);
      x.set(u,h);
    }
    let order = 1n;
    for (const {p,u} of cells) order *= pow(p,x.get(u));
    requireInput(order<=BigInt(b), `Even the least order, ${order}, exceeds the bound ${b}.`);
    const ds = makeFactors(cells,x,r), mandatory = [], missing = [];
    for (const {p,u} of cells) {
      const h = x.get(u);
      const down = h > (x.get(u*p) ?? 0);
      const up = h < (x.get(u/p) ?? r) && BigInt(p)*order <= BigInt(b);
      if (!down && !up) continue;
      mandatory.push(u);
      if (!obs.has(u)) missing.push(u);
    }
    let rival;
    if (missing.length) {
      const changed = new Map(x), u = missing[0];
      changed.set(u, x.get(u)+1);
      rival = makeFactors(cells,changed,r);
    }
    const matches = candidates(b,r).filter(a => [...obs].every(([u,w]) => answer(a,u) === w));
    if ((matches.length === 1) !== !missing.length || !matches.some(a=>String(a)===String(ds)) ||
        (rival && !matches.some(a=>String(a)===String(rival))))
      throw Error("Envelope and exhaustive readings disagree");
    return {ds, order, x, mandatory, missing, matches, rival, obs};
  }

  // Decide from what the observer has seen. Only the callback can access the group.
  function follow(b,r,count,read) {
    const cells = grid(b);
    const primes = cells.filter(a => a.p === a.u).map(a => a.p);
    let remaining = b, i = 0, u = primes[0];
    const transcript = [];
    while (primes[i] <= remaining && transcript.length < count) {
      const p = primes[i], h = read(u);
      remaining = Math.floor(remaining/(p**h));
      transcript.push({u,p,h,remaining});
      u = h ? u*p : primes[++i];
    }
    const done = !(primes[i] <= remaining);
    const next = done ? null : u;
    const record = transcript.map(a=>a.u+'='+a.h).join(' ');
    const inferred = complete(b,r,record);
    if (done && inferred.matches.length !== 1) throw Error('Stopped too soon');
    return {transcript, next, remaining, done, inferred, fixed:cells.length, maximum:primes.length};
  }

  // Exact restricted family with ranks divisible by four, in quarter units.
  function loss(n,k,shape,l,s) {
    requireInput(n%4===0, 'This experiment uses ranks divisible by four.');
    const h = shape.split(',').map(x => int(x,0,2,'each width in quarters'));
    requireInput(h.length===3, 'Supply three widths in quarters. For example, 1,1,0.');
    requireInput(h[0]>=h[1] && h[1]>=h[2], 'Widths cannot increase with depth.');
    requireInput(sum(h)<=l, 'The three prescribed widths already exceed the specified binary length.');
    requireInput(l<=s, 'The requested binary length would cost more bits than the entire target.');
    const m = n*l/4;
    const profile = h.map(t => t*n/4).filter(Boolean);
    while (sum(profile)<m) profile.push(1);
    const seen = sum(profile.slice(0,k)), first = pow(2,m), target = pow(2,n*s/4);
    const prime = grid(2*n).find(a=>a.p>n).p;
    let order = first, j = 0;
    while (order*BigInt(prime)<=target) { order *= BigInt(prime); j++; }
    const ds = range(n/2).map(i=>pow(2, profile.filter(v=>v>i).length)*(i?1n:pow(prime,j))).filter(a=>a>1n);
    if (ds.reduce((a,b)=>a*b,1n)!==order || target>pow(4,n)) throw Error("Size or cap inconsistency");
    return {h,m,profile,seen,first,target,prime,j,order,ds,depth:l-sum(h),residual:s-l};
  }
  return {InputError,int,frac,gcd,pow,range,budget,flags,reading,answer,candidates,complete,follow,loss};
})();
