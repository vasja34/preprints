"use strict";
// All coordinates in the experiments are integers. The diagonalization and lift
// work with BigInt, including elimination on a reader's own sheet. The other
// instruments use bounded integers. Square tests and floors are certified by
// comparing integers. No decision is taken from a drawing.
const Arithmetic = (() => {
  const seq = n => Array.from({length:n}, (_, i) => i);
  const mod = (n,k) => ((n%k)+k)%k;
  const divides = (m,x) => m ? x%m === 0 : x===0;
  const abs = n => n<0 ? -n:n;
  function root(n) {
    let r=0, high=n+1;
    while(high-r>1) {
      const trial = Math.floor((r+high)/2);
      if(trial*trial<=n) r=trial;
      else high=trial;
    }
    return r;
  }
  class InputError extends Error {}
  function require(test, reason) {
    if (!test) throw new InputError(reason);
  }
  const assert = (test,reason) => { if (!test) throw Error(reason); };
  const equal = (a,b) => Array.isArray(a) ? a.length===b.length && a.every((x,i)=>equal(x,b[i])) : a===b;
  const add = (x,y) => x.map((a,i)=>a+y[i]);
  const sub = (x,y) => x.map((a,i)=>a-y[i]);
  const times = (k,x) => x.map(a=>k*a);
  const columns = a => a[0].map((_,j)=>a.map(r=>r[j]));
  const dot = (x,y) => x.map((v,i)=>v*y[i]).reduce((a,b)=>a+b);
  const apply = (a,x) => a.map(r=>dot(r,x));
  const mul = (a,b) => columns(b).map(c=>apply(a,c));
  const product = (a,b) => columns(mul(a,b));
  const det = ([a,b],[c,d]) => a*d-b*c;
  const turn = ([a,b,c,d],[x,y]) => [a*x+b*y,c*x+d*y];
  const five = {names:"abcof", edges:["ao","bo","co","af","bc"], rows:[[-1,1,0,0,1],[-2,1,1,0,2]], m:3};
  const seven = {names:"ABCDXYZ", edges:["AX","BX","CY","DY","AC","BZ","DD"], rows:[[-1,0,1,0,0,0,0],[-1,-2,1,1,0,0,2]], m:1};
  function pile(names, text) {
    const s=text.replace(/\s/g,"");
    require(s.length<=48, "Use at most 48 letters per pile. Spaces do not count.");
    require(s.length>0 && [...s].every(ch=>names.includes(ch)),
      "Use a nonempty pile on "+names+". Keep the case and omit punctuation.");
    return [...names].map(ch=>[...s].filter(c=>c===ch).length);
  }
  function trays(z, left, right) {
    const {names,edges,rows}=five;
    const [Z,X,Y]=[z,left,right].map(s=>pile(names,s));
    const P=columns(edges.map(pair=>pile(names,pair)));
    const trade=[add(Z,Y),X].map(v=>apply(rows,v));
    const literal=[add(apply(P,X),Y),add(X,apply(P,Y))];
    const input=apply(rows,Z);
    const passes=[equal(...trade),equal(...literal)];
    const marked=divides(3,input[1]);
    assert(!passes.every(Boolean)||marked, "False witness");
    return {Z,X,Y,input,trade,literal,passes,marked};
  }
  function law(sheet,z,x,y) {
    const {names,m,rows}=sheet;
    const [Z,X,Y]=[z,x,y].map(s=>apply(rows,pile(names,s)));
    const [u,v]=Z,[a,b]=X,[c,d]=Y;
    if(!divides(m,v)) return {Z,X,Y,valid:false};
    const T=[a*u+b,a,a*v,b];
    const value=turn(T,Y);
    const expanded=add(times(a*c,Z),[a*d+b*c,b*d]);
    assert(equal(expanded,value)&&equal(value,turn([c*u+d,c,c*v,d],X)),"Product disagreement");
    return {Z,X,Y,valid:true,T,value,W:[-u,-1,-v,0],determinant:1-u-v};
  }

  // Track both changes of basis. Positive remainders trigger smaller pivots.
  const I = n => seq(n).map(i=>seq(n).map(j=>BigInt(i===j)));
  const exchange = (a,j,k) => { [a[j],a[k]]=[a[k],a[j]]; };
  function eliminate(A) {
    const D=A.map(r=>r.slice()), h=A.length, w=A[0].length;
    const L=I(h), R=I(w), pivots=[];
    function rows(i,j) { for(const M of [D,L]) exchange(M,i,j); }
    function cols(i,j) { for(const M of [D,R]) for(const r of M) exchange(r,i,j); }
    for (let i=0;i<Math.min(h,w);i++) {
      const j=D.findIndex((r,k)=>k>=i && r.slice(i).some(Boolean));
      if(j<0) break;
      rows(i,j);
      cols(i,D[i].findIndex((x,k)=>k>=i && x!==0n));
      sweep: for (;;) {
        if(D[i][i]<0n) for (const M of [D,L]) M[i]=times(-1n,M[i]);
        const p=D[i][i], quo=n=>(n-mod(n,p))/p;
        for(let j=i+1;j<h;j++) {
          const q=quo(D[j][i]);
          for(const M of [D,L]) M[j]=sub(M[j],times(q,M[i]));
          if(D[j][i]) {rows(i,j); continue sweep;}
        }
        for(let j=i+1;j<w;j++) {
          const q=quo(D[i][j]);
          for(const M of [D,R]) for (const r of M) r[j]-=q*r[i];
          if(D[i][j]) {cols(i,j); continue sweep;}
        }
        pivots.push(p);
        break;
      }
    }
    const rank=pivots.length;
    assert(equal(product(product(L,A),R),D) &&
      D.every((r,i)=>r.every((x,j)=>x===(i===j && i<rank ? pivots[i]:0n))),"Diagonalization failed");
    function solve(x) {
      const y=apply(L,x);
      if (y.slice(rank).some(Boolean) || pivots.some((p,i)=>y[i]%p)) return null;
      return apply(R,seq(w).map(i=>i<rank ? y[i]/pivots[i]:0n));
    }
    return {L,pivots,basis:columns(R).slice(rank),solve};
  }
  function graph({sheet,lev,rules,unit,basis}) {
    if(sheet==="ladder") {
      const letters="EFGHIJKL".slice(0,lev), chain="D"+letters;
      return ["ABCDXY"+letters, ["AX","BX","CY","DY","AC","B"+chain.at(-1),
        ...seq(lev).map(i=>"D"+chain[i])],"D","AD"];
    }
    if(sheet==="five") return [five.names,five.edges,"c","acc"];
    const items=rules.replace(/\s/g,"").split(",");
    require(items.length<=12 && items.every(s=>/^[a-zA-Z]=[a-zA-Z]{2}$/.test(s)),
      "Use 1 to 12 rules like a=ao,b=bo with exactly two children.");
    const names=items.map(s=>s[0]).join("");
    require(new Set(names).size===names.length,"Give just one rule per name.");
    const edges=items.map(s=>s.slice(2));
    require(edges.every(s=>[...s].every(c=>names.includes(c))),"Each child needs its own rule.");
    return [names,edges,unit,basis];
  }
  const gcd = (a,b) => b ? gcd(b,a%b) : abs(a);
  function prepare(options) {
    const [names,edges,e,w]=graph(options), n=names.length;
    const bag=text=>pile(names,text).map(BigInt);
    const P=columns(edges.map(bag)), id=I(n), B=id.map((r,i)=>sub(r,P[i]));
    const q0=columns([times(-1n,bag(w)),bag(e)]);
    const data={names,edges,P,B};
    for(const M of [P,columns(P)]) {
      const seen=new Set([0]);
      for(const i of seen) M[i].forEach((v,j)=>{ if(v) seen.add(j); });
      if(seen.size<n) return {...data,failure:"Every name must be reachable from every other name. A graph search stopped early."};
    }
    const reduction=eliminate(B);
    data.pivots=reduction.pivots;
    data.kernel=reduction.basis;
    if(data.kernel.length!==2||data.pivots.some(x=>x!==1n))
      return {...data,failure:"The group must be free of rank two. Look for two free positions and only unit pivots."};
    const rows=reduction.L.slice(-2), A=product(rows,q0);
    const [[a,b],[c,d]]=A, sign=a*d-b*c;
    data.sign=sign;
    if(abs(sign)!==1n) return {...data,failure:"The piles −w, e must give a basis. Their determinant must be 1 or −1."};
    const q=product([times(sign,[d,-b]),times(sign,[-c,a])],rows);
    const image=mul(q,columns(data.kernel));
    data.image=image;
    data.q=q;
    const step=eliminate(columns(image)).solve([1n,0n]);
    if(!step) return {...data,failure:"The direction w is outside the mark. This pair cannot be used in the construction."};
    const K=columns(data.kernel), U=apply(K,step);
    const heights=image.map(v=>v[1]), level=gcd(...heights);
    const V0=apply(K,eliminate([heights]).solve([level]));
    const V=level ? sub(V0,times(dot(q[0],V0),U)):U.map(()=>0n);
    const doubling=eliminate(P.map((r,i)=>sub(r,times(2n,id[i])))).basis[0].map(abs);
    const H=doubling.map(x=>x/doubling.reduce(gcd));
    assert(equal(product(q,q0),I(2)) && equal(product(q,P),q) &&
      equal(apply(P,U),U)&&equal(apply(P,V),V)&&equal(apply(q,U),[1n,0n])&&
      equal(apply(q,V),[0n,level])&&equal(apply(q,H),[0n,0n])&&
      H.every(x=>x>0n)&&equal(apply(P,H),times(2n,H)),"Faulty stationary data");
    return {...data,U,V,H,level};
  }
  // Compute AP and PA from the two child occurrences in each column.
  function openingProducts(A,names,edges) {
    const blank=()=>seq(names.length).map(()=>Array(names.length).fill(0n));
    const left=blank(), right=blank();
    for(const [i,pair] of edges.entries()) for(const child of pair) {
      const k=names.indexOf(child);
      for(let j=0;j<names.length;j++) {
        left[j][i]+=A[j][k];
        right[k][j]+=A[i][j];
      }
    }
    return [left,right];
  }
  function manufacture(options) {
    const data=prepare(options);
    if(data.failure) return data;
    const {names,edges,q,U,V,H,level:m}=data;
    if(m>2500n) return {...data,limit:"The browser stops scans above 2500 residues. Use the child-list procedure to continue."};
    const t=BigInt(options.trace), n=BigInt(options.norm), f=x=>x*x-t*x+n;
    let x=null;
    if(m) {
      data.tried=[];
      for(let j=0n;j<m;j++) {
        const v=mod(f(j),m);
        data.tried.push(v);
        if(!v) {x=j;break;}
      }
    } else {
      const rad=t*t-4n*n;
      data.rad=rad;
      if (rad>=0n) {
        const j=BigInt(root(Number(rad)));
        if(j*j===rad&&(t-j)%2n===0n) x=(t-j)/2n;
      }
    }
    if(x===null) return {...data,impossible:true};
    const a=x, b=-1n, c=f(x), d=t-x, T=[[a,b],[c,d]], j=m?c/m:0n;
    const D=columns([add(times(a-d,U),times(j,V)),times(b,U)]);
    const raw=product(D,q).map((r,i)=>r.map((z,h)=>i===h ? z+d:z));
    const min = xs=>xs.reduce((a,b)=>a<b?a:b);
    const offsets=raw.map((row,i)=>{
      const h=H[i], z=min(row);
      return z>0n ? 0n:1n+(-z)/h;
    });
    const first=offsets.reduce((a,b)=>a>b?a:b);
    const k=options.correction==="custom" ? BigInt(options.spare)
      : options.correction==="prior"&&first ? first-1n:first;
    const M=raw.map((row,i)=>row.map(value=>value+k*H[i]));
    const [left,right]=openingProducts(M,names,edges), classes=mul(q,M);
    const [X,Y]=openingProducts(raw,names,edges);
    assert(equal(X,Y)&&equal(left,right)&&equal(product(q,raw),product(T,q))&&
      equal(product(q,M),product(T,q)), "Column identity failed");
    const least=min(M.flat()), spot=M.findIndex(r=>r.includes(least));
    assert((least>0n)===(k>=first),"Minimum correction mismatch");
    return {...data,x,T,cell:[t-2n*x,-c],D,raw,offsets,first,k,M,least,spot,
      column:M[spot].indexOf(least),left:columns(left),right:columns(right),classes};
  }

  // Work with the two arrows as columns, allowing a zero starting vector.
  function board({M,h,sx,sy,tx,ty}) {
    require(M%h===0,"The jump must divide M. For M = "+M+" choose "+seq(M).map(i=>i+1).filter(i=>M%i===0).join(", ")+".");
    const p=M/h, v=[sx,sy], w=[-h*sy,h*p*p*sx], goal=[tx,ty];
    const area=det(v,w), r=det(goal,w), s=det(v,goal);
    const reaches=(u,z)=>area>0 ? !(det([u,z],w)%area||det(v,[u,z])%area) : u===0 && z===0;
    assert(area===h*((p*sx)**2+sy*sy),"Area inconsistency");
    return {M,h,p,v,w,goal,area,r,s,reaches,success:reaches(tx,ty)};
  }
  function minimum([a,b,c,d]) {
    const delta=4*(a*d-b*c)-(a+d)**2;
    if(delta<=0) return null;
    const C=Math.min(abs(b),abs(c));
    const side=z=>root(Math.floor(4*abs(z)*C/delta));
    const X=side(b), Y=side(c), costs=[];
    let best=Infinity, ties=[];
    for(let x=-X;x<=X;x++) for(let y=-Y;y<=Y;y++) if(x||y) {
      const cost=abs(c*x*x+(d-a)*x*y-b*y*y);
      if(costs.length<12) costs.push([x,y,cost]);
      if(cost<best) { best=cost; ties=[]; }
      if(cost===best) ties.push([x,y]);
    }
    let A=abs(c), B=Math.sign(c)*(d-a), F=abs(b);
    const log=[];
    for (;;) {
      const k=Math.floor((B+A)/(2*A));
      const u=B-2*k*A, v=F-k*B+k*k*A;
      log.push([A,B,F,k,u,v]);
      if(v>=A) break;
      [A,B,F]=[v,u,A];
    }
    assert(A===best,"Descent disagrees with rectangle");
    return {delta,C,X,Y,best,ties,costs,log};
  }
  function species(m,t,n,H) {
    const f=x=>x*x-t*x+n;
    const rows=[];
    for(let b=1;b<=H;b++) for(let d=0;d<m*b;d++)
      if(f(d)%(m*b)===0) rows.push([t-d,b,-f(d)/b,d]);
    return rows;
  }
  function price(m,t,n,H) {
    require(4*n>t*t,"The price theorem requires 4n − t² positive. This input falls outside it.");
    const f=x=>x*x-t*x+n;
    const bases=seq(m).filter(s=>f(s)%m===0);
    const primes=seq(H+1).filter(p=>p>=2&&seq(root(p)+1).every(q=>q<2||p%q!==0));
    const groups=bases.map(s=>{
      const keys=[];
      for(const p of primes) for(let j=0;j<p;j++) {
        const r=s+m*j;
        if(f(r)%(m*p)===0) keys.push([p,r]);
      }
      return {s,keys,c:keys.length};
    });
    const live=groups.filter(g=>g.c).sort((u,v)=>v.c-u.c||u.s-v.s);
    let cost=0;
    for(const [i,g] of live.entries()) {
      g.rank=live.filter(h=>h.c>=g.c).length;
      g.toll=Math.min(i+1,live.length-1);
      g.total=g.c+g.toll;
      cost=Math.max(cost,g.total);
    }
    return {bases,groups,live,cost,f};
  }

  // The dealer supplies the experiment's only access to the concealed move.
  // The deduction takes public data and replies. It receives no dealer handle.
  function dealer(bound,choice) {
    const hidden=choice==="A" ? [-9,-2,45,9] : choice==="B" ? [0,-1,9,0] :
      species(3,0,9,bound)[choice];
    assert(hidden && abs(hidden[1])<=bound,"Invalid deal");
    return (r,k)=>hidden[1]%k===0 && (hidden[3]-r)%(3*k)===0;
  }
  function deduction(bound,replies) {
    const consistent=species(3,0,9,bound).filter(([,b,,d])=>replies.every(
      ([r,k,yes])=>yes===(b%k===0&&(d-r)%(3*k)===0)));
    const answer=new Map();
    for(const [r,k,yes] of replies) answer.set(k+"/"+mod(r,3*k),yes);
    const cells=seq(bound).map(i=>seq(3*(i+1)).map(j=>answer.get((i+1)+"/"+j)));
    const full=cells.every(row=>row.every(v=>v!==undefined));
    let matrix=null;
    if(full) {
      const j=cells.findLastIndex(row=>row.includes(true));
      if(j>=0) {
        const beta=j+1, rho=cells[j].indexOf(true);
        matrix=[-rho,beta,-(rho*rho+9)/beta,rho];
      }
    }
    assert(consistent.length && (!full || (consistent.length===1&&equal(matrix,consistent[0]))),
      "The replies have no consistent reconstruction");
    const status=new Set(consistent.map(z=>z[1]===1?"wins":"loses"));
    return {consistent,cells,full,matrix,answer:status.size===1?[...status][0]:"unknown"};
  }
function counts(t,n,limit) {
    const delta=4*n-t*t, shells=seq(limit+1).map(()=>[]);
    const mx=root(Math.floor(4*limit/delta));
    for(let s=-mx;s<=mx;s++) {
      // 4N = (2r+ts)^2 + delta*s^2.
      const bound=root(4*limit-delta*s*s);
      for(let r=Math.ceil((-bound-t*s)/2);r<=Math.floor((bound-t*s)/2);r++) {
        shells[r*r+t*r*s+n*s*s].push([r,s]);
      }
    }
    return shells;
  }
  function readCounts(hist) {
    const excess=hist.map((value,i)=>value-(i===0?1:root(i)**2===i?2:0));
    const first=excess.findIndex(v=>v>0);
    return {excess,first,delta:first<0?null:4*first-Number(excess[first]===4)};
  }
  function windows(total) {
    const rows=[];
    for(let R=1;;R*=2) {
      const w=total(R), k=Math.floor((w-2*R)/(4*R));
      const low=Math.max(3,Math.floor(4*R*R/(k+1)**2)+1), high=k?Math.floor(4*R*R/(k*k)):null;
      assert(high===null||high>=low, "No compatible discriminant");
      rows.push([R,w,k,low,high]);
      if(low===high) return rows;
    }
  }
  function countAt(t,n,R) {
    const k=root(Math.floor(4*R*R/(4*n-t*t)));
    let w=0;
    for(let y=-k;y<=k;y++) w+=2*R+Number(t*y%2===0);
    return w;
  }
  function spectral(m,D) {
    for(let y=0;y<2*m;y++) if((y*y+D)%(4*m)===0) return y;
    return null;
  }
  function separate(a,b) {
    if(divides(b,a)) return null;
    const bound=b ? 4*a*b/gcd(a,b):4*a;
    for(let D=1;D<=bound;D++) if(spectral(a,D)!==null&&spectral(b,D)===null) return D;
    throw Error("Spectrum separator missing");
  }
  return {seq,mod,divides,abs,root,InputError,require,assert,equal,add,sub,times,
    columns,dot,apply,det,turn,five,seven,trays,law,manufacture,board,minimum,
    price,species,dealer,deduction,counts,readCounts,windows,countAt,spectral,separate};
})();
