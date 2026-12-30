"use strict";
// All ranges on the page are small enough for exact integer arithmetic in Number.
(() => {
  const fail = (condition, message) => { if (!condition) throw RangeError(message); };
  const invariant = (condition, message) => { if (!condition) throw Error(message); };
  const bound = (n, a, b, label) => fail(Number.isInteger(n) && a <= n && n <= b,
    label + " must be an integer from " + a + " through " + b + ".");
  const words = (value, empty = true, extra = false) => {
    const s = value.trim().toUpperCase();
    fail(s.length <= 12 && (empty || s.length) && (extra ? /^[ABC]*$/ : /^[AB]*$/).test(s),
      "Use " + (empty ? "zero" : "one") + " to twelve letters from " + (extra ? "A, B and C." : "A and B."));
    return s;
  };
  const delta = s => [...s].reduce((n, a) => n + (a === "A" ? 1 : a === "B" ? -1 : 0), 0);
  const name = n => n === 0 ? "C" : (n > 0 ? "A" : "B").repeat(Math.abs(n));
  function reduce(s) {
    let kept = "";
    for (const a of s) {
      if (a !== "C") kept = kept.endsWith(a) || !kept ? kept+a : kept.slice(0, -1);
    }
    return kept || "C";
  }
  function compare(x, y, z, light) {
    x = words(x,false,true); y = words(y,false,true); z = words(z,true,true);
    const on = s => light === "neutral" ? reduce(s) === "C" : light === "parity" ? delta(s)%2 === 0 : true;
    const row = s => ({s, form:reduce(s), on:on(s)});
    return {left:row(x), right:row(y), afterL:row(x+z), afterR:row(y+z), z};
  }
  function repeat(a,b,sheet) {
    bound(a,1,8,"First length"); bound(b,1,8,"Second length");
    const form = n => sheet === "pure" ? n : sheet === "one" ? 1 : 1+(n-1)%2;
    return [a,b,a+b,a*b].map(n=>({n, kept:form(n)}));
  }
  // Try actual substitutions in both directions. The length lemma bounds the search.
  function repetition(raw,h) {
    const d=words(raw,false,true), form=reduce(d);
    bound(h,1,12,"Repetitions");
    const size=form==="C"?0:form.length;
    const profile=Array.from({length:12},(_,i)=>size>0 && (i+1)%size===0);
    const reverse=x=>[...x].map(a=>a==="A"?"B":a==="B"?"A":"C").join("");
    const substitute=(p,x)=>{
      const y=reverse(x);
      return reduce([...p].map(a=>a==="A"?x:a==="B"?y:"C").join(""));
    };
    const tries=[];
    if(size && h%size===0) {
      for(const a of ["A","B"]) {
        const x=a.repeat(h/size), square=substitute(x,x), code=substitute(d,x);
        const left=substitute(d,square), right=reduce(x.repeat(h));
        invariant((left===right)===(code==="A".repeat(h)), "The cancellation check failed.");
        tries.push({x,code,left,right,ok:left===right});
      }
    }
    const hits=tries.filter(r=>r.ok);
    invariant(hits.length===+profile[h-1], "The run calculation and the witness search disagree.");
    return {d,form,size,h,profile,tries,hit:hits[0]?.x || ""};
  }
  function ground(kind, query) {
    const data=[];
    for(let i=0; i<16; i++) {
      const [a,b,c,t] = i.toString(2).padStart(4,"0").split("").map(Number);
      const tag = input => ({A:a, B:b, C:c, BB:t})[reduce(input)];
      const valid = kind==="free" || (kind==="tie" && a===b) ||
        (kind==="pin" && a===b && c===1 && t===0) ||
        (kind==="clash" && tag("AB")!==tag("C"));
      if(valid) data.push({key:[a,b,c,t],yes:query==="same" ? tag("AC")===tag("BC") : query==="other" ?
        tag("AB")===tag("BB") : tag("AB")!==tag("C")});
    }
    return data;
  }
  function wheel(text, offsets) {
    const word=text.trim();
    fail(/^[012]{2,20}$/.test(word) && word.includes("0"),"Use 2 to 20 marks from 0, 1 and 2, including a 0.");
    fail(offsets.length>0,"Select at least one column.");
    const short=word.includes("2");
    const rows=[];
    for(let i=0;i<word.length;i++) if(word[i]==="0") {
      rows.push({i,marks:offsets.map(j=>+word[(i+j)%word.length])});
    }
    const hits=[], alone=offsets.map(()=>0);
    for(const [i,a] of rows.entries()) for(const b of rows.slice(i+1)) {
      const flags=a.marks.map((x,l)=>{
        const y=b.marks[l];
        const ok=short ? (x!==y && x+y===(offsets[l]===2 ? 3 : 1)) : x!==y;
        if(ok) alone[l]++;
        return ok;
      });
      if(flags.every(Boolean)) hits.push([a.i,b.i]);
    }
    return {word,rows,alone,hits};
  }

  const handles=["L+","L−","M+","M−","R+","R−"];
  const lines=[["110","101","110","011","101","011"],["101","110","011","110","011","101"]];
  function device(d,u,v,w) {
    for (const a of [d,u,v,w]) bound(a,-12,12,"Signed position");
    fail(d!==0 && new Set([u,v,w]).size===3,"Use a nonneutral coefficient and three different settings.");
    const ends=[u+d,u-d,v+2*d,v-2*d,w+d,w-d];
    const probe = p => [0,2,4].map(i => +(ends[i]===p || ends[i+1]===p)).join("");
    const replies=ends.map(probe);
    const first=replies[2], second=first==="110"?4:first==="011"?0:-1;
    const law=replies.every(s => s.split("1").length%2===1);
    const accept=second!==-1 && replies[second]==="101";
    invariant(law===accept,"The incidence and feedback calculations disagree.");
    return {ends,probe,replies,first,second,accept};
  }
  function selection(mask, replies) {
    fail(/^[01]{6}$/.test(mask),"Choose from the six positions.");
    const selected = handles.map((_,i)=>i).filter(i=>mask[i]==="1");
    const o=selected.filter(i=>i!==2 && i!==3).length;
    const b=selected.length-o;
    const fits=lines.some(r=>selected.every(i=>r[i]===replies[i]));
    return {selected,o,b,fits,ok:o===4 || (o>=2 && b>0)};
  }
  function rival(mask) {
    // Find two realized devices with the same selected replies and opposite verdicts.
    const seen=new Map();
    for(const u of [1,-1,3,-3,5,-5]) for(const w of [1,-1,3,-3,5,-5]) {
      if(u===w) continue;
      const test=device(1,u,0,w);
      const key=test.replies.filter((_,i)=>mask[i]==="1").join(" ");
      const entry={u,w,key,law:test.accept};
      if(seen.has(key) && seen.get(key).law!==entry.law) return [seen.get(key),entry];
      seen.set(key,entry);
    }
    return null;
  }
  function scan(box) {
    let n=0;
    const totals=[0,0,0], log=[];
    for(const i of [0,...Array.from({length:36},(_,i)=>[i+1,-i-1]).flat()]) {
      const reply=box.probe(i);
      n++;
      if(reply!=="000") log.push({i,n,reply});
      if(reply.split("1").length%2===0) return {log,n,accept:false};
      for(let a=0;a<3;a++) totals[a]+=Number(reply[a]);
      if(totals.every(x=>x===2)) return {log,n,accept:true};
    }
    throw Error("No stopping certificate within the input domain.");
  }
// A narrowest witness at each depth. Infinity means even unlimited width fails.
  const memo = f => {
    const cache = new Map();
    return (...args) => {
      const key=args.join("/");
      if(!cache.has(key)) cache.set(key,f(...args));
      return cache.get(key);
    };
  };
  const slots = i => 1 << (32-Math.clz32(i));
  const width = memo((m,a,t)=>{
    if(!a || t<=0 || a+1>2**t) return Infinity;
    if(a<m) return a+1;
    let best=Infinity;
    for(let b=1;b<=a/2;b++) best=Math.min(best,width(m,b,t-1)+width(m,a-b,t-1));
    return best;
  });
  function branch(m,c,k,t,b,j) {
    bound(b,0,c-1,"Left markers"); bound(j,0,k-1,"Left places");
    const needL=width(m,b,t-1), needR=width(m,c-b,t-1);
    return {b,j,needL,needR,left:needL<=j,right:needR<=k-j};
  }
  function tree(m,a,h,d) {
    if(width(m,a,d)>h) return {code:"-", trace:[]};
    if(a<m && a+1<=Math.min(h,2**d))
      return {code:String(a),trace:[],width:a+1,depth:32-Math.clz32(a),sum:slots(a)};
    // Increasing j cannot rescue a right child. Try the first possible j per b.
    for(let b=1;b<a;b++) {
      const j=width(m,b,d-1);
      if(j+width(m,a-b,d-1)>h) continue;
      const l=tree(m,b,j,d-1), r=tree(m,a-b,h-j,d-1);
      return {code:"("+l.code+"+"+r.code+")",trace:[{a,h,d,b,j},...l.trace,...r.trace],
        width:l.width+r.width,depth:1+Math.max(l.depth,r.depth),sum:l.sum+r.sum};
    }
    throw Error("The recovered tree was lost.");
  }
  // A second recurrence minimizes slots at an upper bound on the number of blocks.
  const list = memo((m,a,n)=>{
    if(a===0) return {parts:[],sum:0};
    if(n<=0 || a>n*(m-1)) return null;
    let best=null;
    for(let i=1;i<=Math.min(a,m-1);i++) {
      const tail=list(m,a-i,n-1);
      if(tail && (!best || tail.sum+slots(i)<best.sum))
        best={parts:[i,...tail.parts],sum:tail.sum+slots(i)};
    }
    return best;
  });
  function bill(m,a,k,t,w=0,p=0) {
    const z=list(m,a,Math.min(a,k-w-a)), q=z ? z.sum+p : 0;
    const parts=z ? z.parts : [];
    return {a,w,p,parts,text:z ? parts.join("+") : "-",sum:q,used:z ? w+a+parts.length : 0,
      ok:q>0 && q<=2**t,min:w+a+Math.ceil(a/(m-1))};
  }
  function plan(m,c,k,t) {
    bound(m,2,12,"Threshold"); bound(c,m,24,"Markers"); bound(k,1,48,"Width"); bound(t,0,7,"Depth");
    const f=bill(m,c,k,t), d=bill(m,c-m+1,k,t,m+3,2*slots(m+1)), root=tree(m,c,k,t);
    invariant(f.ok===(root.code!=="-") && (!d.ok || f.ok),"The two constructions disagree.");
    if(f.ok) invariant(root.width<=k && root.depth<=t && f.sum<=root.sum && root.sum<=2**root.depth,
      "The recovered tree has an inconsistent price.");
    const region=d.ok ? "intervals" : f.ok ? "points" : "constants";
    return {m,c,k,t,f,d,root,region};
  }
  const menus={
    "AB":{label:"excess of A over B",read:delta},
    "AB,BB":{label:"side length modulo 2",read:s=>s.length%2},
    "AB,A":{label:"one state",read:()=>0},
    "A,BBB":{label:"number of B marks modulo 3",read:s=>(s.split("B").length-1)%3},
    "AAB":{label:"A count minus twice the B count",read:s=>[...s].reduce((n,a)=>n+(a==="A"?1:-2),0)}
  };
  function sides(menu,u,v) {
    fail(Object.hasOwn(menus,menu),"Select a listed packet menu.");
    u=words(u); v=words(v);
    const {label,read}=menus[menu], steps=[];
    let w="";
    for(const a of u) {
      const packet=menu.split(",").find(p=>p.includes(a)), rest=packet.replace(a,"");
      w+=rest;
      steps.push({a,packet,rest,w});
    }
    const x=read(u), y=read(v), rx=read(u+w), ry=read(v+w);
    invariant(rx===0 && (x===y)===(ry===0),"Return word failed.");
    return {menu,label,u,v,w,x,y,rx,ry,steps};
  }
  function caps(m,menu,p,u,v) {
    bound(m,2,12,"Threshold");
    fail(["AB","A,BBB"].includes(menu) && ["","A","B","AB"].includes(p),"Use the menu and permissions shown.");
    const z=sides(menu,u,v), {x,y}=z, shifts=new Set([0]);
    // Any distinguishing condition has to accept at least one of the two states.
    if(menu==="AB") {
      for(const a of [x,y]) for(const b of [0,1,-1]) {
        const h=b-a;
        if(p.includes(h<0?"B":"A")) shifts.add(h);
      }
    } else if(p.includes("B")) { shifts.add(1); shifts.add(2); }
    const read=menus[menu].read;
    const tests=[...shifts].sort((a,b)=>Math.abs(a)-Math.abs(b)||a-b).map(h=>{
      const w=menu==="AB" ? (h<0 ? "B" : "A").repeat(Math.abs(h)) : "B".repeat(h);
      const a=read(z.u+w), b=read(z.v+w);
      const home=[a===0,b===0], near=[Math.abs(a)<=1,Math.abs(b)<=1];
      return {w,a,b,home,near};
    });
    const home=tests.find(r=>r.home[0]!==r.home[1]), near=tests.find(r=>r.near[0]!==r.near[1]);
    const half=Math.floor((m+3)/2);
    return {z,m,p,tests,home,near,half,other:m+3-half,t:Math.ceil(Math.log2(m+3))};
  }
  window.SODesk=Object.freeze({words,delta,name,reduce,compare,repeat,ground,wheel,handles,lines,
    device,selection,rival,scan,slots,width,branch,plan,sides,caps,repetition});
})();
