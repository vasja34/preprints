"use strict";
// Every product in a grid scan is below 3q². Use BigInt for the discriminant.
const Cubic = (() => {
  const cap = 250000;
  const mod = (a, p) => ((a % p) + p) % p;
  const range = n => Array.from({length:n}, (_, i) => i);
  const polynomial = (x, a, b, p) => ((x*x % p + a)*x + b) % p;
  function integer(z, name) {
    if (!/^-?\d+$/.test(String(z).trim()) || !Number.isSafeInteger(Number(z)))
      throw Error("Use a whole number for " + name + ".");
    return Number(z);
  }
  function field(p, a, b) {
    if (p < 5 || p > 499) throw Error("Lab range • use a prime from 5 to 499.");
    for (let i=2; i*i<=p; i++) if (!(p%i)) throw Error("The modulus base must be prime.");
    if (Math.min(a,b)<0 || Math.max(a,b)>=p) throw Error("Use residues between 0 and p − 1.");
    if (!(mod(4*a**3+27*b*b,p))) throw Error("Singular reduction. The smooth cubic test does not apply.");
  }
  function inverse(x,p) {
    x=mod(x,p);
    for (let j=1;j<p;j++) if (x*j%p===1) return j;
    throw Error("A required inverse is missing.");
  }
  function geometry(p,a,b) {
    field(p,a,b);
    const points=[], byM=range(p).map(()=>[]), roots=[];
    const squares=range(p).map(()=>[]);
    for (let y=0;y<p;y++) squares[y*y%p].push(y);
    const inv=range(p).map(i=>i?inverse(2*i,p):0);
    for (let x=0;x<p;x++) {
      for (const y of squares[polynomial(x,a,b,p)]) {
        points.push({x,y});
        if (!y) { roots.push(x); continue; }
        const m = ((3*x*x+a)*inv[y])%p;
        byM[m].push({x,y,base:mod(y-m*x,p),bend:mod(3*x-m*m,p)});
      }
    }
    const useful=[], choices=[];
    for (let m=1;m<p;m++) {
      const rows=byM[m].filter(P=>P.bend);
      if (rows.length>=2) {
        useful.push(m);
        choices.push([rows[1].x,rows[0].x,m]);
      }
    }
    choices.sort((r,s)=>r[0]-s[0] || r[1]-s[1] || r[2]-s[2]);
    return {points,byM,roots,useful,choice:choices[0] || null};
  }
  function design(spec) {
    const [p,e,a,b]=["p","e","a","b"].map(k=>integer(spec[k],k));
    field(p,a,b);
    if (e<2) throw Error("Depth must be at least two.");
    const q=p**e, h=q/p;
    if (q>cap) throw Error("Lab limit • p to the power e must be at most 250000. The theorem has no depth cap.");
    const plan=geometry(p,a,b);
    const auto=String(spec.m).trim().toLowerCase()==="auto";
    const m=auto?(plan.choice?.[2]??null):mod(integer(spec.m,"slope"),q);
    const contacts=m==null?[]:plan.byM[m%p];
    const marks=new Map();
    for (const w of contacts) if (w.bend && !marks.has(w.x)) marks.set(w.x,w);
    const pair=Array.from(marks.values()).slice(0,2);
    return {p,e,a,b,q,h,auto,m,plan,contacts,pair};
  }
  function profile(q,A,B,u,v) {
    const head=new Int32Array(q).fill(-1), link=new Int32Array(q);
    for(let y=0;y<q;y++) {
      const t=y*y%q;
      link[y]=head[t]; head[t]=y;
    }
    const counts=new Int32Array(q);
    for(let x=0;x<q;x++) {
      for(let y=head[polynomial(x,A,B,q)]; y>=0; y=link[y])
        counts[mod(u*x+v*y,q)]++;
    }
    return counts;
  }
  function basis(counts,h) {
    const end=counts.length-h;
    const w=new Int32Array(end);
    for(let i=0;i<end;i++) w[i]=counts[i]-counts[end+i%h];
    return w;
  }
  function observe(D,A,B) {
    if (A<0 || B<0 || A>=D.q || B>=D.q || A%D.p!==D.a || B%D.p!==D.b)
      throw Error("The supplied lift must be in range and reduce to the given pair.");
    return basis(profile(D.q,A,B,-D.m,1),D.h);
  }
  function sparse(D, str) {
    const w=new Int32Array(D.q-D.h);
    const seen=new Set();
    if (!str.trim()) return w;
    for (const entry of str.trim().split(/\s+/)) {
      if (!/^\d+=-?\d+$/.test(entry)) throw Error("Use terms like 3=5 or 6=-5, separated by spaces.");
      const [j,c]=entry.split("=").map(s=>integer(s,"the record"));
      if(j>=w.length || seen.has(j)) throw Error("Repeated or out-of-range exponent.");
      if(Math.abs(c)>2*D.q) throw Error("The coefficient exceeds the point bound of 2q.");
      w[j]=c; seen.add(j);
    }
    return w;
  }
  function entries(w) {
    const values=[];
    w.forEach((z,i)=>{if (z) values.push(i+"="+z);});
    return values;
  }
  const width = n => n === 1 ? 0 : 32-Math.clz32(n-1);
  function label(D,i,j) {
    const l=width(D.h/D.p);
    const rotated = l===0 ? 0 : ((i>>>1) | (((i^(i>>>1))&1) << (l-1)));
    const tag=j===0?rotated:(j===1?rotated^i:i);
    return (tag<<width(D.p)) | (j^(D.p%4===1 ? D.p-1 : D.p));
  }
  function read(D,w,r) {
    let line=null, word=0;
    for(let base=r,i=0;base<D.h;base+=D.p,i++) {
      const row=range(D.p).map(j=>j===D.p-1?0:w[base+j*D.h]);
      if(!row.some(Boolean)) continue;
      if(line) throw Error("Several blocks vary above base "+r+".");
      row.forEach((v,j)=>{if (v%2) word^=label(D,i,j);});
      const total=row.reduce((a,b)=>a+b);
      const top=Math.max(...row);
      const hit=range(D.p).filter(j=>D.e%2 ? D.p*row[j]===total : row[j]===top);
      if(hit.length!==1) throw Error("No unique "+(D.e%2?"mean":"maximum")+" above base "+r+".");
      const j=hit[0];
      if(label(D,i,j)!==word) throw Error("Parity and counts disagree above base "+r+".");
      line={base,row,word,i,j,total,top,height:base+D.h*j};
    }
    if(!line) throw Error("No varying block above base "+r+".");
    return line;
  }
  function residual(A,B,M,T,step,p) {
    const [a,b,m,t,s]=[A,B,M,T,step].map(BigInt);
    const l=-m*m, j=a-2n*m*t, f=b-t*t;
    const delta=l*l*j*j-4n*j**3n-4n*l**3n*f-27n*f*f+18n*l*j*f;
    if(delta%s) throw Error("A lower digit is inconsistent.");
    return mod(Number((delta/s)%BigInt(p)),p);
  }
  // This function can access only the public design and the supplied array.
  function solve(D,w) {
    if (D.pair.length!==2) throw Error("No two ordinary abscissae.");
    const {p,e,a,b,pair,m}=D;
    const strips=pair.map(P=>read(D,w,P.base)), history=[];
    const weight=pair.map(P=>mod(-4*P.bend**3,p));
    let A=a,B=b;
    for(let i=1;i<e;i++) {
      const step=p**i;
      const z=strips.map(r=>residual(A,B,m,r.height,step,p));
      const rhs=z.map((v,j)=>mod(-v*inverse(weight[j],p),p));
      const da=mod((rhs[0]-rhs[1])*inverse(pair[0].x-pair[1].x,p),p);
      const db=mod(rhs[0]-pair[0].x*da,p);
      history.push({step,z,rhs,da,db});
      A+=step*da; B+=step*db;
    }
    const forward=observe(D,A,B);
    const mismatch=forward.findIndex((v,i)=>v!==w[i]);
    return {strips,weight,history,mismatch,pair:mismatch===-1?[A,B]:null};
  }
  return {range,mod,field,geometry,integer,design,profile,basis,observe,sparse,entries,read,solve,width,label};
})();
