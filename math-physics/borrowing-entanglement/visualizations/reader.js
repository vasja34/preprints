"use strict";
(() => {
  const $ = id => document.getElementById(id);
  const text = (id, v) => { $(id).textContent = v; };
  const attr = (id, key, v) => $(id).setAttribute(key, String(v));
  const {PI, sin, cos, sqrt, log, asin, min, max, abs, floor} = Math;
  const sum = xs => xs.reduce((a,b) => a+b,0);
  const norm2 = xs => sum(xs.map(x => x*x));
  const fixed = v => (Object.is(v,-0)?0:v).toFixed(6);
  const num = v => v !== 0 && abs(v)<5e-6 ? v.toExponential(3) : fixed(v);
  const pair = xs => "(" + xs.map(num).join(", ") + ")";
  const dot = (a,b) => sum(a.map((v,i) => v*b[i]));
  const distance = (a,b) => sqrt(norm2(a.map((v,i) => v-b[i])));
  const normalized = a => {
    const f = sqrt(norm2(a));
    return a.map(x => x/f);
  };
  const ordered = xs => xs.slice().sort((a,b) => b-a);
  function spectrum(n,kind) {
    const a = [];
    for(let i=1;i<=n;i++) {
      if(kind==="flat") a.push(1);
      if(kind==="harmonic") a.push(1/sqrt(i));
      if(kind==="sine") a.push(i===n?0:sin(PI*(log(i)+2)/(log(n)+2))/sqrt(i));
      if(kind==="shell") {
        const j = i>1 ? 1+floor(Math.log2(i-1)) : 0;
        a.push(j===0 ? 0 : sin(PI*j/(1+Math.log2(n))) / sqrt(2**(j-1)));
      }
    }
    return ordered(normalized(a));
  }
  function repeated(w,q) {
    // For uniform branches each sorted run consists of q equal values.
    let dist2 = 0, f = 0;
    const r = sqrt(q);
    for(let i=0;i<w.length*q;i++) {
      const a = i<w.length?w[i]:0, b = w[floor(i/q)]/r;
      dist2 += (a-b)**2;
      f += a*b;
    }
    return {f, d:sqrt(dist2)};
  }
  const make = (tag, attributes) => {
    const node = document.createElementNS("http://www.w3.org/2000/svg",tag);
    for(const [k,v] of Object.entries(attributes)) node.setAttribute(k,v);
    return node;
  };
  function drawOpening({kind}) {
    const w = spectrum(4,kind), {f,d} = repeated(w,2);
    document.querySelectorAll("[data-opening]").forEach(b =>
      b.setAttribute("aria-pressed", b.dataset.opening===kind));
    text("plot-title", (kind==="flat"?"Equal sides":"Shifted sine")+" · each column is one match");
    const top = w.concat([0,0,0,0]), bottom = w.flatMap(x => [x/sqrt(2),x/sqrt(2)]);
    text("plot-desc", "Initial sides " + top.map(fixed).join(", ") +
         ". Copied sides " + bottom.map(fixed).join(", ") + ".");
    $("bars").replaceChildren();
    [top,bottom].forEach((values,row) => values.forEach((v,i) => {
      const x = 7+i*43, h=70*v, base=row?117:89;
      const node=v>0 ?
        make("rect",{x,y:row?base:base-h,width:25,height:h,class:row?"new-stroke dark-copy":"old-fill"}) :
        make("text",{x:x+12.5,y:row?135:80,"text-anchor":"middle",class:row?"after":"before"});
      if(v===0) node.textContent="0";
      const title=make("title",{});
      title.textContent="Place "+(i+1)+" · "+fixed(v);
      node.append(title);
      $("bars").append(node);
    }));
    text("opening-f",fixed(f));
    text("opening-d",fixed(d));
    text("opening-rule",kind==="flat" ?
      "4 × 0.5 × 0.353553 ≈ 0.707107" :
      "The first three products give "+fixed(f)+". The first zero meets "+fixed(bottom[3])+".");
  }
  function drawCopies({shape,size,columns,tolerance}) {
    const n = Number(size), count = Number(columns), tol=Number(tolerance);
    const w=spectrum(n,shape);
    const a=repeated(w,2).d,b=repeated(w,3).d,d=max(a,b);
    const bound=count*asin(d/2)/PI, limit=2*sin(PI*tol/count);
    const scale = max(1,Math.ceil(10*limit)/10), px = 290/scale;
    text("copy-title",$("shape").selectedOptions[0].text+" · "+n.toLocaleString("en-US")+" places");
    const uneven=ordered(w.flatMap(x=>[x*sqrt(.75),x*.5]));
    const other=distance(w.concat(Array(n).fill(0)),uneven);
    text("biased","Separate list test · "+$("shape").selectedOptions[0].text.toLowerCase()+
      " at "+n.toLocaleString("en-US")+" places · (¾, ¼) gives distance "+fixed(other)+
      ". The Gaussian guarantee covers uniform copies only.");
    text("d2",fixed(a));
    text("d3",fixed(b));
    attr("line2","width",px*a);
    attr("line3","width",px*b);
    attr("cut","d","M"+(20+px*limit)+" 22V120");
    text("max-distance",String(scale));
    text("distances","Distance on a common scale. The dashed line is the allowed maximum "+fixed(limit)+".");
    text("copy-context",count+(count===1?" column":" columns")+" · tolerance "+tolerance);
    text("bound",fixed(bound));
    text("decision",bound<=tol+1e-13?"Within tolerance":"Still open");
    text("because",d<=limit+1e-13?"Both distances pass the joint test.":
      a<=limit+1e-13?"Two copies pass. Three copies keep the larger distance above the threshold.":
      b<=limit+1e-13?"Three copies pass. Two copies prevent a joint guarantee.":
      "Both distances exceed the threshold. The actual change could still be zero.");
  }

  // Reject empty tokens, non-decimal literals, infinities and invalid fractions.
  class InputError extends Error {
    constructor(message,field) {super(message); this.field=field;}
  }
  function parse(s,id) {
    const parts=s.split("/").map(x => x.trim());
    if(parts.length>2 || parts.some(x=>!/^[-+]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?$/.test(x)))
      throw new InputError("Use numbers or simple fractions. Check the commas.",id);
    if(parts.some(x=>!Number.isFinite(Number(x)) || (Number(x)===0 && /[1-9]/.test(x.split(/[eE]/)[0]))))
      throw new InputError("That number is outside this calculator’s range.",id);
    if(parts.length===2 && Number(parts[1])<=0)
      throw new InputError("A denominator must be positive.",id);
    const x=Number(parts[0])/Number(parts[1]??1);
    if(!Number.isFinite(x) || (x===0 && Number(parts[0])!==0))
      throw new InputError("That fraction is outside this calculator’s range.",id);
    if(x<0) throw new InputError("A negative length or area is inadmissible. No square root was taken.",id);
    return x;
  }
  function readList(s,id,sides=false) {
    const a=s.split(",").map(x=>parse(x,id));
    if(a.length>4) throw new InputError("The table displays up to four entries per list. Reduce this list to use the calculator.",id);
    const total=sides?norm2(a):sum(a);
    if(a.some(x=>x>1)||abs(total-1)>1e-13)
      throw new InputError(sides?"The squared sides must sum to one.":"Each area list must sum to one.",id);
    return a.map(x=>sides?x/sqrt(total):x/total);
  }
  function checked(errorId,outputId,fn) {
    $(errorId).closest(".instrument").querySelectorAll("input").forEach(el=>el.removeAttribute("aria-invalid"));
    try {
      fn();
      $(errorId).hidden=true;
      text(errorId,"");
      $(outputId).hidden=false;
    } catch(err) {
      if(!(err instanceof InputError)) throw err;
      $(outputId).hidden=true;
      $(errorId).hidden=false;
      text(errorId,err.message);
      attr(err.field,"aria-invalid","true");
    }
  }
  // Compare squares by cross multiplication. Normalizing a list multiplies
  // every product by the same number and therefore does not affect its rank.
  function fraction(token) {
    const decimal = raw => {
      const [base,power="0"]=raw.trim().replace(/^[+-]/,"").toLowerCase().split("e");
      const [integer,part=""]=base.split(".");
      const a=BigInt((integer||"0")+part);
      if(a===0n) return [0n,1n];
      const e=Number(power)-part.length;
      return e>=0 ? [a*10n**BigInt(e),1n] : [a,10n**BigInt(-e)];
    };
    const [top,bottom="1"]=token.split("/");
    const [a,b]=decimal(top),[c,d]=decimal(bottom);
    return [a*d,b*c];
  }
  function drawMatch(state) {
    checked("match-error","matches",()=>{
      const w=readList(state.weights,"weights",true);
      const r=readList(state["input-areas"],"input-areas"), p=readList(state.areas,"areas");
      const m=max(p.length,r.length);
      const ws=state.weights.split(",").map(fraction);
      const products=(v,raw)=>{
        const ps=raw.split(",").map(fraction);
        return w.flatMap((x,i)=>Array.from({length:m},(_,j)=>{
          const [u,q]=ws[i],[a,b]=ps[j]??[0n,1n];
          return {label:"ABCD"[i]+(j+1),value:x*sqrt(v[j]??0),slot:m*i+j,
                  top:u*u*a,bottom:q*q*b};
        }));
      };
      const record=a=>a.label+" "+num(a.value);
      const exact=(a,b)=>b.top*a.bottom-a.top*b.bottom;
      const order=(a,b)=>exact(a,b)>0n?1:exact(a,b)<0n?-1:a.slot-b.slot;
      const a=products(r,state["input-areas"]).sort(order),b=products(p,state.areas);
      text("match-request","w = ("+state.weights+") · r = ("+state["input-areas"]+") · p = ("+state.areas+")");
      text("order","Target in label order · "+b.map(record).join(", "));
      b.sort(order);
      const left=a.map(x=>x.value), right=b.map(x=>x.value);
      const rows=a.map((x,i)=>{
        const tr=document.createElement("tr");
        [i+1,record(x),record(b[i]),num((x.value-b[i].value)**2)].forEach(t=>{
          const td=document.createElement("td");
          td.textContent=String(t);
          tr.append(td);
        });
        return tr;
      });
      $("rows").replaceChildren(...rows);
      const move=b.findIndex((v,i)=>v.slot>i);
      const tie=b.findIndex((v,i)=>i>0 && exact(v,b[i-1])===0n && v.top>0n);
      let note="The target products were already in order.";
      if(move>=0) {
        const up=b[move], down=b.find(v=>v.slot===move);
        note=up.label+" moves from place "+(up.slot+1)+" to "+(move+1)+". Its square is "+
          num(up.value**2)+". The square of "+down.label+" is "+num(down.value**2)+".";
      }
      if(tie>=0) note+=" "+b[tie-1].label+" and "+b[tie].label+" tie at "+num(b[tie].value)+".";
      text("swap",note);
      const d=distance(left,right);
      text("match-answer","Overlap "+num(dot(left,right))+" · distance "+num(d)+" · squared error "+num(d*d));
    });
  }
const shifts = p => p.map(x=>x===0?0:-log(x));
  const entropy = p => dot(p,shifts(p));
  function width(prefix,share) {
    const safe=share!=null&&share>=0&&share<=1, sep=safe?320*share:0;
    attr(prefix+"-a","width",sep);
    attr(prefix+"-b","x",5+sep);
    attr(prefix+"-b","width",safe?320-sep:0);
  }
  function capped(p,h,t) {
    const D=min(t+2,510-t), clip=D/64, slope=t<254?1:-1;
    const b=h.map(v=>min(v,clip)), mean=dot(p,b);
    if(D<=1) return {D,b,mean,u:[0,0],x:p,a:p,ratio:null};
    const chi=min(1,D-1), chiPrime=D<2?slope:0;
    const phase=PI*(t+2)/512;
    const ratio=t===254?0:PI/512*cos(phase)/sin(phase);
    const rp=-((PI/512/sin(phase))**2);
    const bp=h.map(v=>v>clip?slope/64:0);
    const u=b.map(v=>2*chi*ratio*(mean-v));
    const up=b.map((v,j)=>2*((chiPrime*ratio+chi*rp)*(mean-v)+chi*ratio*(dot(p,bp)-bp[j])));
    return {D,b,mean,u,x:p.map((v,j)=>v*(1+u[j])),a:p.map((v,j)=>v*(1+u[j]+up[j])),ratio};
  }
  function drawAllocation({minor,position}) {
    checked("alloc-error","allocation-output",()=>{
      const q=parse(minor,"minor"), t=Number(position);
      if(q<=0||q>=1) throw new InputError("Use a value strictly between 0 and 1 for two positive branches. A point mass works in the matching table.","minor");
      if(q<1e-14||1-q<1e-14) throw new InputError("Use both fractions at least 10⁻¹⁴ for this display. The proof allows smaller ones.","minor");
      const p=[1-q,q], h=shifts(p), mean=dot(p,h), rms=sqrt(dot(p,h.map(x=>x*x)));
      const u=h.map(v=>.2*(mean-v)), trial=p.map((x,j)=>x*(1+u[j]));
      text("h-values","Shifts "+num(h[0])+" and "+num(h[1])+" · mean "+num(mean)+" · root mean square "+num(rms));
      text("proposal","u = "+pair(u)+". Proposed shares "+num(trial[0])+" and "+num(trial[1])+".");
      const bad=trial.some(x=>x<=0);
      text("warning",bad?"Rejected. A proposed share is not positive. The first attempt cannot be a valid allocation.":
        "Both effective shifts h + u/(2R) are "+num(mean)+". These shares describe one point only.");
      $("warning").classList.toggle("bad",bad);
      text("trial-label",bad?"First attempt rejected":"First attempt");
      const {D,b,mean:B,ratio,u:change,x,a}=capped(p,h,t);
      width("original",p[0]);
      width("trial",bad?null:trial[0]);
      width("capped",x[0]);
      text("length-readout","Solid for branch 1, hatched for branch 2. Initially "+num(p[0])+" and "+num(p[1])+". Capped shares "+num(x[0])+" and "+num(x[1])+".");
      text("cap-rule","t = "+t+" · D = "+D+" · cap "+num(D/64)+" · "+(ratio===null?"correction off":"R = "+num(ratio))+" · capped mean "+num(B));
      text("correction","Capped shifts "+num(b[0])+" and "+num(b[1])+" · u = "+pair(change));
      [x[0],x[1],a[0],a[1]].forEach((v,i)=>text(["xa","xb","da","db"][i],num(v)));
      const ok=abs(sum(x)-1)<1e-13&&abs(sum(a)-1)<1e-13&&a.every((v,j)=>v>=p[j]/2&&v<=1.5*p[j]);
      text("cap-check",ok?"Both columns sum to one. Both local shares lie between half and 1½ times their original fractions.":"Allocation failed the length checks.");
      attr("position","aria-valuetext","Log position "+t+", distance to nearer end "+D);
    });
  }
  function matrix(id,values) {
    $(id).replaceChildren(...values.map(v=>{
      const span=document.createElement("span");
      span.textContent=num(v);
      return span;
    }));
  }
  const matrixIds=["m00","m01","m10","m11"];
  function drawCells(state) {
    checked("cell-error","cell-output",()=>{
      const values=matrixIds.map(id=>parse(state[id],id));
      const [w,x,y,z]=values;
      const u=[1-(w+x),1-(y+z)],v=[1-(w+y),1-(x+z)];
      for(const [a,b] of [[0,1],[2,3],[0,2],[1,3]]) if(values[a]+values[b]>1) {
        throw new InputError("Rejected. A "+(b-a===1?"row":"column")+" exceeds one unit. Reduce either entry.",matrixIds[b]);
      }
      const total=sum(u);
      const added=total===0?[0,0,0,0]:u.flatMap(h=>v.map(k=>h*(k/total)));
      const filled=added.map((value,i)=>values[i]+value);
      matrix("existing",values);
      matrix("added",added);
      matrix("completed",filled);
      text("deficit","Missing by row "+pair(u)+" and column "+pair(v)+". Total "+num(total)+".");
      text("completion",(total===0?"Already full. Add nothing. ":"")+"Straight match "+num(filled[0])+" · crossed match "+num(filled[1])+". Each row and column now sums to one.");
    });
  }
  const triple=x=>[x,(1-x)/2,(1-x)/2];
  function root() {
    let lo=.5,hi=1;
    for(let i=0;i<54;i++) {
      const m=(lo+hi)/2;
      if(entropy(triple(m))>log(2)) lo=m;
      else hi=m;
    }
    return (lo+hi)/2;
  }
  function drawGap({major}) {
    const x=Number(major), target=triple(x), n=256;
    const w=spectrum(n,"sine"),p=entropy(target);
    const expand=list=>ordered(list.flatMap(y=>w.map(v=>v*sqrt(y))));
    const a=expand([.5,.5,0]), b=expand(target);
    const d=distance(a,b), g=PI*abs(log(2)-p)/log(n);
    text("entropy","x = "+x.toFixed(12)+" · input entropy "+fixed(log(2))+" · target entropy "+fixed(p));
    text("first","Largest product gap "+num(abs(a[0]-b[0])));
    text("gap-answer","Leading prediction "+(g<1e-13?"below 10⁻¹³":num(g))+" · measured distance "+num(d));
    attr("major","aria-valuetext","Largest target area "+x.toFixed(12));
  }

  function drawPowers({slots,bias}) {
    const n=Number(slots), delta=Number(bias), L=log(n);
    const sine=spectrum(n,"sine"), marks=[0];
    let first;
    for(let i=2;i<n;i++) {
      let a=0,b=L;
      const target=log(i);
      for(let step=0;step<55;step++) {
        const x=(a+b)/2;
        const v=x+4*log(1+x*(L-x)/(8*(L+8)));
        if(step===0 && i===2) first=v;
        if(v<target) a=x; else b=x;
      }
      marks.push((a+b)/2);
    }
    marks.push(L);
    const inverse=normalized(marks.map(x=>Math.exp(-x/2)));
    const compare=(w,r,p)=>{
      const expand=v=>ordered(v.flatMap(y=>w.map(u=>u*sqrt(y))));
      return distance(expand(r),expand(p));
    };
    const old=[9/18,8/18,1/18], fresh=[12/18,3/18,3/18];
    const a=compare(sine,old,fresh),b=compare(inverse,old,fresh);
    text("inverse-step","At i = 2 the first midpoint gives count "+num(Math.exp(first))+
      ". Keep the "+(first<log(2)?"right":"left")+" half. Final mark "+num(marks[1])+".");
    text("power-answer","At n = "+n+" · sine "+num(a)+" · inverse "+num(b)+
      ". The "+(b<a?"inverse count":"shifted sine")+" wins here.");
    const q=sqrt(1-2*delta);
    const geometric=normalized(Array.from({length:n},(_,i)=>q**i));
    const split=w=>compare(w,[.5,.5],[.5+delta,.5-delta]);
    const c=split(sine),d=split(geometric);
    text("bias-step","Bias "+delta+" · adjacent ratio "+q.toFixed(9)+
      " · one smaller copy "+(geometric[0]*sqrt(.5-delta)).toFixed(9)+
      " · next fair copy "+(geometric[1]/sqrt(2)).toFixed(9));
    text("bias-answer","Sine "+num(c)+" · tailored "+num(d)+
      " · ratio "+(c/d).toFixed(4)+" · limiting ratio "+num(sqrt(n)));
  }

  // Only commit a completed field edit or a button action to browser history.
  const render={opening:drawOpening,copy:drawCopies,match:drawMatch,alloc:drawAllocation,
                cells:drawCells,gap:drawGap,powers:drawPowers};
  const blocks=Object.keys(render);
  let state;
  function update(key) {
    for(const [id,value] of Object.entries(state[key])) {
      if(id!=="kind" && $(id).value!==value) $(id).value=value;
    }
    render[key](state[key]);
  }
  function restore(next) {
    state=structuredClone(next);
    blocks.forEach(update);
  }
  function remember() {
    if(JSON.stringify(state)!==JSON.stringify(history.state?.trial))
      history.pushState({trial:state},"",location.href);
  }
  function change(key,fields,save=true) {
    state[key]={...state[key],...fields};
    update(key);
    if(save) remember();
  }
  for(const key of blocks) for(const id of Object.keys(examples[key])) {
    if(id==="kind") continue;
    const el=$(id);
    el.autocomplete="off";
    el.addEventListener("input",()=>change(key,{[id]:el.value},false));
    el.addEventListener("change",()=>change(key,{[id]:el.value}));
    el.addEventListener("keydown",event=>{if(event.key==="Enter") remember();});
  }
  for(const b of document.querySelectorAll("button[data-reset]")) {
    const key=b.dataset.reset;
    b.onclick=()=>change(key,examples[key]);
  }
  for(const b of document.querySelectorAll("button[data-opening]"))
    b.onclick=()=>change("opening",{kind:b.dataset.opening});
  for(const b of document.querySelectorAll("button[data-match]"))
    b.onclick=()=>change("match",{...examples.match,...changes[b.dataset.match]});
  $("larger").onclick=()=>change("copy",{size:"4096"});
  $("smaller").onclick=()=>change("copy",{size:"256"});
  $("rare").onclick=()=>change("alloc",{minor:"1/1000000"});
  $("halves").onclick=()=>change("alloc",{minor:"1/2"});
  $("taper").onclick=()=>change("alloc",{position:"-0.5",minor:"1/1000"});
  $("crest").onclick=()=>change("alloc",{position:"254"});
  $("edge").onclick=()=>change("alloc",{position:"510"});
  $("filled").onclick=()=>change("cells",{m00:"1",m01:"0",m10:"0",m11:"1"});
  $("excess").onclick=()=>change("cells",{m00:"1",m01:"0",m10:"1/2",m11:"1/2"});
  $("balance").onclick=()=>change("gap",{major:String(root())});
  document.querySelector(".rail .reset").onclick=()=>{restore(examples);remember();};
  if(!history.state?.trial) history.replaceState({trial:examples},"",location.href);
  window.addEventListener("popstate",e=>{
    if(e.state?.trial) restore(e.state.trial);
    else history.replaceState({trial:state},"",location.href);
  });
  restore(history.state.trial);
  document.documentElement.classList.add("ready");
})();
