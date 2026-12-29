"use strict";
(() => {
  const get = id => document.getElementById(id);
  const fields = [...document.querySelectorAll(".live input, .live select")];
  const snapshot = () => Object.fromEntries(fields.map(field => [field.id, field.value]));
  const defaults = snapshot();
  function put(id, text, error = false) {
    get(id).textContent = text;
    get(id).dataset.error = String(error);
  }
  function restore(state) {
    for (const f of fields) f.value = state[f.id] ?? defaults[f.id];
    draw();
  }
  function keep() {
    const state = snapshot();
    if (JSON.stringify(history.state) !== JSON.stringify(state))
      history.pushState(state, "", location.href);
  }
  function change(state) {
    restore({...snapshot(), ...state});
    keep();
  }
  function integer(id, lo, hi) {
    const raw = get(id).value;
    if (!/^-?\d+$/.test(raw) || +raw < lo || +raw > hi) return NaN;
    return +raw;
  }
  function drawing(id, description, markup) {
    const svg = get(id);
    svg.setAttribute("aria-label", description);
    svg.innerHTML = markup;
  }
  const blue = "#244D88", plum = "#71426E", teal = "#196E70", ink = "#192b36";
  const light = "#97dbff", rose = "#f3b6e0", mint = "#8fecd7";
  const sum = xs => xs.reduce((a,b) => a+b, 0);
  const list = n => Array.from({length:n}, (_,i) => i);
  const gcd = (a,b) => b ? gcd(b, a%b) : a;
  function ratio(a, b = 1) {
    const g = gcd(Math.abs(a), b);
    return b === g ? String(a/g) : `${a/g}/${b/g}`;
  }
  const label = (x,y,str,anchor="middle",color=ink,size=14) =>
    `<text x="${x}" y="${y}" text-anchor="${anchor}" fill="${color}" font-size="${size}">${str}</text>`;
  function table(id, caption, headings, rows) {
    const headers = headings.map(h => `<th scope="col">${h}</th>`).join("");
    const body = rows.map(([first,...cells]) =>
      `<tr><th scope="row">${first}</th>${cells.map(c => `<td>${c}</td>`).join("")}</tr>`).join("");
    get(id).innerHTML = `<table><caption>${caption}</caption><thead><tr>${headers}</tr></thead><tbody>${body}</tbody></table>`;
  }
  function trays() {
    const a = +get("first").value;
    const x = [119,290];
    const row = (size, origin) => {
      const step = Math.min(22,154/size), w = step-1.4;
      let code = label(origin,18,`${size} slots`,"middle",light,16);
      for (let k=1; k<=3; k++) {
        const cy=52*k;
        for (let i=0; i<size; i++) {
          const cx=origin+(i-size/2+.5)*step;
          code += `<rect x="${cx-w/2}" y="${cy-12}" width="${w}" height="24" rx="2" fill="none" stroke="#9abdc7"/>`;
          if (i >= k*a) continue;
          if (i < size/2)
            code += `<circle cx="${cx}" cy="${cy}" r="${Math.min(5,w/2.3)}" fill="${light}"/>`;
          else
            code += `<path d="M${cx-3} ${cy-5}l6 10m0 -10l-6 10" stroke="#ffc5ad" stroke-width="2"/>`;
        }
      }
      code += `<path d="M${origin} 28V182" stroke="${rose}" stroke-width="2" stroke-dasharray="4 4"/>`;
      return code+label(origin,204,size===4*a ? `${a} past halfway` : "Half empty","middle",size===4*a?"#ffc5ad":mint);
    };
    const title = `Counts ${a}, ${2*a}, ${3*a} at dial settings 2, 1, 0. A tray of ${4*a} fails. A tray of ${6*a} fits.`;
    drawing("trays", title, [2,1,0].map((n,i)=>label(8,57+52*i,`${n}`,"start",mint,16)).join("") +
      row(4*a, x[0]) + row(6*a, x[1]));
    put("answer", `Start with ${a}. You need ${2*a}, then ${3*a} marks. Leave ${3*a} slots empty. The smallest tray that fits has ${6*a} slots. Its starting fraction is ${a===1?"1/6":`${a}/${6*a} = 1/6`}.${a===1?"":" The fraction has stayed the same."}`);
    get("double").textContent = a===1 ? "Try two marks" : "Back to one mark";
  }

  function tickets() {
    const n=integer("num",0,1000), d=integer("den",1,1000);
    if (isNaN(n+d) || 8*n>d) {
      const message=isNaN(n+d) ? "Use two whole numbers in range. This input is outside the calculator." :
        `Impossible at u = ${ratio(n,d)}. The second average would have to reach ${ratio(2*n,d)}, above 1/4. The required triple at (1, −2, −2) is ${ratio(d-8*n,4*d)}.`;
      drawing("ticketBars", "No ticket plot for this input.", "");
      put("weights", message, true);
      return null;
    }
    const nums=[2*n,d-8*n,6*n], g=gcd(nums[0],gcd(nums[1],nums[2]));
    let text="", names=[];
    nums.forEach((part,i)=>{
      const y=37+57*i, x=80+191*part/d, color=[blue,plum,teal][i], d0=2*(i+1);
      names.push(`${d0} slots with probability ${ratio(part,d)}`);
      text += label(2,y+5,`${d0} slots`,"start")+label(350,y+5,ratio(part,d),"end",color,15);
      text += `<path d="M80 ${y}H271" stroke="#dae0e3" stroke-width="6"/><path d="M80 ${y}H${x}" stroke="${color}" stroke-width="6"/>`;
      if(i===0) text += `<rect x="${x-5}" y="${y-5}" width="10" height="10" fill="${color}"/>`;
      else if(i===1) text += `<path d="M${x} ${y-7}l7 7 -7 7 -7 -7Z" fill="${color}"/>`;
      else text += `<circle cx="${x}" cy="${y}" r="6" fill="${color}"/>`;
    });
    drawing("ticketBars",names.join(". "),text+label(80,181,0)+label(271,181,1));
    put("weights", `For u = ${ratio(n,d)}, size 6 tickets contribute ${ratio(2*n,d)} at 1 on average. Still missing there is ${ratio(d-8*n,4*d)}. Ticket counts out of ${d/g} by size are ${nums[0]/g} for 2, ${nums[1]/g} for 4 and ${nums[2]/g} for 6. Minimum chance of six or more = ${ratio(6*n,d)}.`);
    return {n,d,nums};
  }

  function readings(tickets) {
    const cuts=["cCut","aCut","bCut"].map(id=>integer(id,-3,3));
    if(!tickets || cuts.some(isNaN)) {
      get("cutTable").replaceChildren();
      return put("countAnswer",tickets ? "Use integer cuts from −3 to 3." :
        "First supply a valid ticket fraction in experiment 2.",true);
    }
    const {nums,d,n}=tickets;
    const rows=nums.map((p,i)=>{
      const size=2*i+2;
      const losses=cuts.map(c=>list(size).filter(j=>j+.5-size/2<c).length);
      const left=Math.max(0,size-sum(losses));
      return [size,losses.join(" + "),left,ratio(p*left,size*d),p*left*(12/size)];
    });
    const mean=sum(rows.map(r=>r.pop()));
    function q(x) {
      if(x<0) return 4*d-q(-x);
      return [2*d,d,4*n][x]??0;
    }
    const target=cuts.some(x=>sum(cuts)-x>=0) ? 0 : sum(cuts.map(q))-8*d+q(-sum(cuts));
    if(mean!==3*target) throw Error("The ticket law failed the target check.");
    table("cutTable",`Exact ticket calculation at u = ${ratio(n,d)}`,["Size","Losses","Left","Share"],rows);
    put("countAnswer",`At (${cuts.join(", ")}), the average joint fraction is ${ratio(mean,12*d)}. The direct formula gives ${ratio(target,4*d)}. Each ticket contributes its probability times the fraction left.`);
  }
  function chain() {
    const n=integer("target",1,10), h=+get("pitch").value, eps=integer("tol",0,10000);
    if(isNaN(n+eps)) {
      get("chainTable").replaceChildren();
      return put("gridAnswer","Use N from 1 to 10 and a whole number of millionths from 0 to 10,000.",true);
    }
    let a=1;
    const rows=[];
    function step(p,q) {
      const t=i=>ratio((n-i)*h,2);
      rows.push([`${p} + ${q} = ${p+q}`,t(p+q),t(2*n-p),t(2*n-q)]);
      a=p+q;
    }
    for(const bit of n.toString(2).slice(1)){
      step(a,a);
      if(bit==="1") step(1,a);
    }
    const j=rows.length, q=qBounds[(n-1)*h], next=qBounds[n*h];
    const lower=Math.max(0,2*n*(q[0]-j*next[1]-6*(j+1)*eps*1000));
    const upper=Math.min(1e9,2*n*q[1]-2*(n-1)*next[0]);
    const show=v=>(v/1e9).toFixed(9);
    table("chainTable",`Binary ${n.toString(2)} · triples at spacing ${h/2}`,
      ["Addition","C","A","B"],rows.length?rows:[["None","—","—","—"]]);
    put("gridAnswer",`N = ${n}, ε = ${eps} millionths. Start from at least ${show(q[0])}. Subtract ${j} × ${show(next[1])} and ${show(6*(j+1)*eps*1000)} for tolerance. The least chance of dimension ≥ ${2*n} lies in [${show(lower)}, ${show(upper)}]. ${lower===0?"This test does not detect a positive tail.":"A positive tail is forced."}`);
  }

  function frontier() {
    const h=+get("sample").value, move=integer("move",0,10);
    if(isNaN(move)) {
      get("lawTable").replaceChildren();
      drawing("front","No selection.","");
      return put("windowAnswer","Choose a whole number from 0 to 10.",true);
    }
    const [r,s,t]=[1,2,3].map(i=>normalTail[h*i]);
    const x=.5-r,y=r-s,z=s-t, low=Math.max(0,y+z-x,2*z-y);
    const p=move/10,v=move===10 ? z : low+p*(z-low);
    const A=v=>4*(y+z)-2*v, B=v=>6*v;
    const fmt=x=>Math.max(0,x).toFixed(6);
    const weights=[2*t,2*(x-y-z+v),4*(y-2*z+v),...Array(3).fill(4*(z-v)),B(v)];
    if(Math.abs(sum(weights)-1)>1e-12 || weights.some(a=>a< -1e-12)) throw Error("Invalid window law");
    const name=`At h = ${h/2}, step ${move}, a ≈ ${fmt(A(v))} and b ≈ ${fmt(B(v))}.`;
    const qx=310-p*218,qy=177-p*143;
    drawing("front",name+` Left endpoint at (${fmt(A(z))}, ${fmt(B(z))}), right endpoint at (${fmt(A(low))}, ${fmt(B(low))}).`,
      `<path d="M72 16V194H346" fill="none" stroke="${ink}"/><path d="M92 34H72M310 177H72M92 34V194M310 177V194" stroke="#8d99a0" fill="none" stroke-dasharray="3 4"/>
      <path d="M92 34L310 177" stroke="${blue}" stroke-width="3"/><path d="M${qx} 194V${qy}H72" stroke="${teal}" stroke-dasharray="6 3" stroke-width="2" fill="none"/>
      <circle cx="${qx}" cy="${qy}" r="7" fill="#fff" stroke="${plum}" stroke-width="4"/>`+
      label(81,18,"b","middle",ink,15)+label(343,187,"a")+
      label(63,39,fmt(B(z)),"end",ink,12)+label(63,182,fmt(B(low)),"end",ink,12)+
      label(92,213,fmt(A(z)),"middle",ink,12)+label(310,213,fmt(A(low)),"middle",ink,12));
    put("windowAnswer",name+` The exceptional pattern has probability ≈ ${fmt(12*(z-v))}. Minimum cap for these three cuts = ${h===1?6:4}.`);
    const names=["No shift","Half shift","Quarter shift","Central A changed","Central B changed","Central C changed","Sixth shift"];
    table("lawTable","One mixture at this point · rounded",["Ticket type","Size","Chance"],
      weights.map((w,i)=>[names[i],[2,2,4,4,4,4,6][i],fmt(w)]));
  }

  // At fixed cell width, changing the count also changes the radius.
  function phasesAt(m, cuts) {
    const active=[...new Set(cuts.filter(x=>Math.abs(x)<4*m && x%4)
      .map(x=>Math.floor(Math.abs(x)/4)))];
    const total=4**active.length, rows=new Map();
    let sumRaw=0, sumClipped=0;
    for(let i=0;i<total;i++) {
      const points=list(m).map(j=>8*j+1);
      active.forEach((j,k)=>{points[j]+=2*(Math.floor(i/4**k)%4);});
      const counts=cuts.map(x=>sum(points.map(y=>Number(y>=2*x)+Number(-y>=2*x))));
      const key=counts.join(", "), raw=sum(counts)-4*m;
      sumRaw+=raw;
      sumClipped+=Math.max(raw,0);
      if(!rows.has(key)) rows.set(key,{raw,frequency:0});
      rows.get(key).frequency++;
    }
    return {rows,total,sumRaw,sumClipped,excess:sumClipped-Math.max(sumRaw,0)};
  }
  function phases() {
    const cuts=["posC","posA","posB"].map(id=>integer(id,-48,48)), m=+get("cells").value;
    if(cuts.some(isNaN)) {
      get("phaseTable").replaceChildren();
      return put("phaseAnswer","Use whole numbers of quarter cells from −48 to 48.",true);
    }
    const {rows,total,sumRaw,sumClipped,excess}=phasesAt(m,cuts);
    const next=phasesAt(m+3,cuts);
    if(excess*next.excess!==0) throw Error("Overlapping positive losses.");
    table("phaseTable",`m = ${m}, radius 1 · quarters (${cuts.join(", ")}) · ${total===1?"one certain outcome":`${total} equally likely cases`}`,
      ["C, A, B","Chance","Raw","Clipped"],
      [...rows].map(([key,r])=>[key,ratio(r.frequency,total),r.raw,Math.max(r.raw,0)]));
    put("phaseAnswer",`m = ${m}, quarter-cell inputs (${cuts.join(", ")}). Mean after clipping = ${ratio(sumClipped,total)}. Clipping the mean gives ${ratio(Math.max(sumRaw,0),total)}. Excess = ${ratio(excess,total)} in counts, ${ratio(excess,2*m*total)} as a fraction of the space. At m = ${m+3} and radius ${ratio(m+3,m)} the excess is ${ratio(next.excess,next.total)} in counts.`);
  }

  function budget() {
    const d=integer("cap",6,1000000);
    if(isNaN(d)) {
      get("budgetTable").replaceChildren();
      return put("capAnswer","Enter a whole cap between 6 and 1,000,000.",true);
    }
    const m=3*Math.floor(d/6), k=Math.floor(Math.sqrt(m/3)), j=m-3*(k-1);
    const h=6*Math.sqrt(3/(2*Math.PI))*Math.exp(-1.5);
    const fixed=d*d*h/(3*(m*m-4));
    const mixed=d*d*h*(63*k+1)/(192*k*j*(j-2));
    // Cancel the common factors before comparing. Both integers fit in 53 bits.
    const gap=64*k*j*(j-2)-(63*k+1)*(m*m-4);
    const verdict=gap>0 ? "Mixing gives the smaller guarantee." : gap<0 ?
      "The single resolution gives the smaller guarantee." : "The two guarantees agree.";
    table("budgetTable",`D = ${d} · scaled guarantees, rounded`,["Rule","Sizes","D² bound","Limit"],
      [["Fixed",2*m,fixed.toFixed(6),(4*h/3).toFixed(6)],
       ["Mixed",k===1 ? 2*m : `${2*j} to ${2*m}`,mixed.toFixed(6),(21*h/16).toFixed(6)]]);
    put("capAnswer",`m = ${m}, k = ${k}, j = ${j}. ${verdict} Before scaling, the smaller bound is approximately ${(Math.min(fixed,mixed)/(d*d)).toExponential(5)}.`);
  }

  // Illustration only. x = w² removes the square root at the origin.
  function integral(f,b) {
    const step=b/512;
    let v=f(0)+f(b);
    for(let i=1;i<512;i++) v+=(i%2?4:2)*f(i*step);
    return v*step/3;
  }
  const area=w=>integral(y=>y*y*Math.exp(-(y**4)/4),w);
  const areaTotal=area(3);
  function level(share) {
    let lo=0, hi=3;
    for(let i=0;i<38;i++) {
      const w=(lo+hi)/2;
      if(area(w)<areaTotal*share) lo=w;
      else hi=w;
    }
    return ((lo+hi)/2)**2;
  }
  const tail=x=>.5-integral(y=>Math.exp(-y*y/2),x)/Math.sqrt(2*Math.PI);
  function design() {
    const n=integer("levels",2,32), t=integer("transfer",0,80)/100;
    if(isNaN(n+t)) {
      drawing("massBars","No design.","");
      get("levelTable").replaceChildren();
      return put("designAnswer","Use 2 to 32 intervals and a whole percentage from 0 to 80.",true);
    }
    const v=list(n).map(i=>i===0?0:level(t+(1-t)*i/n));
    const masses=list(n).map(i=>(i===0?t:0)+(1-t)/n);
    const costs=v.map((x,i)=> i===n-1 ? tail(x) : tail(x)-2*tail(v[i+1])+tail(2*v[i+1]-x));
    const b=sum(costs), fixed=x=>x.toFixed(6);
    const high=masses[0], y=a=>174-141*a/high;
    let svg=label(5,16,`Largest share ≈ ${fixed(high)}`,"start");
    masses.forEach((a,i)=>{
      const x=18+318*i/n+1;
      svg+=`<rect x="${x}" y="${y(a)}" width="${318/n-2}" height="${174-y(a)}" fill="${i===0 && t>0?plum:blue}"/>`;
    });
    svg+=`<path d="M16 174H338" stroke="${ink}"/><path d="M14 ${y(1/n)}H340" stroke="white" stroke-width="3"/><path d="M14 ${y(1/n)}H340" stroke="${ink}" stroke-width="1.5" stroke-dasharray="5 4"/>`;
    const desc=`First share ${fixed(high)}, ${n===2?"second share":"remaining "+(n-1)+" shares each"} ${fixed(masses[1])}.`;
    drawing("massBars",desc,svg+label(18+159/n,191,1)+label(336-159/n,191,n));
    table("levelTable",`n = ${n}, moved ${Math.round(t*100)}% · last cell ends at infinity`,["Cell","Left cut","Area share","Term of B"],
      v.map((x,i)=>[i+1,fixed(x),fixed(masses[i]),fixed(costs[i])]));
    put("designAnswer",`n = ${n}, moved ${Math.round(t*100)}%. B ≈ ${fixed(b)}. Scaled cost nB ≈ ${fixed(n*b)}. Squared discrepancy of shares times n = ${+((n-1)*t*t).toFixed(4)}.`);
  }
  function draw() {
    trays();
    readings(tickets());
    chain();
    frontier();
    phases();
    budget();
    design();
  }
  for(const button of document.querySelectorAll("[data-section]")) {
    button.onclick=()=>{
      const ids=fields.filter(f=>f.closest("section").id===button.dataset.section);
      change(Object.fromEntries(ids.map(f=>[f.id,defaults[f.id]])));
    };
  }
  get("double").onclick=()=>change({first:get("first").value==="1"?2:1});
  get("changed").onclick=()=>change({num:1,den:16});
  get("reject").onclick=()=>change({num:1,den:6});
  get("other").onclick=()=>change({cCut:0,aCut:-2,bCut:-1});
  get("noisy").onclick=()=>change({tol:1000});
  get("regular").onclick=()=>change({move:10});
  get("separate").onclick=()=>change({posB:-5});
  get("larger").onclick=()=>change({cap:600000});
  get("moveMass").onclick=()=>change({transfer:25});
  for (const field of fields) {
    field.addEventListener("input", draw);
    field.addEventListener("change", () => { draw(); keep(); });
  }
  for (const button of document.querySelectorAll("[data-reset]"))
    button.addEventListener("click", () => change(defaults));
  window.addEventListener("popstate", e => {
    if (e.state) restore(e.state);
    else history.replaceState(snapshot(), "", location.href);
  });
  addEventListener("pageshow", () => restore(history.state ?? defaults));
  if (history.state) restore(history.state);
  else {
    restore(defaults);
    history.replaceState(defaults, "", location.href);
  }
  document.documentElement.classList.add("ready");
})();
