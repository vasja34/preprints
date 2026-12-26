"use strict";
(() => {
  const get = id => document.getElementById(id);
  const root = Math.SQRT2;
  const fmt = x => x.toFixed(6).replace(/\.?0+$/, "");
  const short = x => x.toFixed(6).replace(/(\.\d\d)0+$/, "$1").replace(/(\.\d{2,}?)0+$/, "$1");
  const set = (id, text) => {get(id).textContent = text;};
  const attr = (id, key, value) => get(id).setAttribute(key, value);
  const choices = [...get("choices").querySelectorAll("button")];
  const val = point => point[0] + point[1] * root;
  function label([a,b]) {
    if (!b) return String(a);
    return (b === 1 ? "" : String(b))+"√2"+(a ? (a > 0 ? " + " : " − ")+Math.abs(a) : "");
  }
  const initial = initialClockState;
  let state = history.state?.clock ?? {...initial};

  function generate(n,d) {
    let p=1, q=1;
    while (3*(p+q)-2 <= n && (!d || (p+q)**2 <= d)) [p,q]=[p+2*q,p+q];
    const edges = [[[0,0],[1,0],"Unit"]], nodes = [[[0,0],0],[[1,0],1]];
    let x = [0,0];
    for (let i=1; i<q; ++i) {
      const end = [x[0],i], k = Math.floor(val(end));
      edges.push([x,end,"Diagonal"]);
      x = [end[0]-k,i];
      for (let m=0; m<k; ++m) edges.push([[x[0]+m,i],[x[0]+m+1,i],"Unit"]);
      nodes.push([x,edges.length-1]);
    }
    nodes.sort((u,v)=>val(u[0])-val(v[0]));
    let gap=[0,0], local=0;
    const eps = d ? 1/d : 0;
    for (let i=1; i<nodes.length; ++i) {
      const [l,a] = nodes[i-1], [r,b] = nodes[i], width=[r[0]-l[0],r[1]-l[1]];
      if (val(width)>val(gap)) gap=width;
      local=Math.max(local,val(width)+Math.max(a,b)*eps);
    }
    return {p,q,edges,gap,local,eps};
  }
  function prediction() {
    const {choice,gap,ratio} = state;
    attr("marker","visibility",choice?"visible":"hidden");
    set("markerLabel",choice?"C · 0.2426":"Which side of A?");
    set("answer",choice ? (choice==="before"?"Yes. ":"Look at the two steps back. ") +
      "3√2 − 4 ≈ 0.2426, before A. The difference A − C is 3 − 2√2, positive because 9 > 8." :
      "Choose a side. Compare the total of three diagonals with four whole ticks.");
    for (const id of ["before","after"]) attr(id,"aria-pressed",choice===id);
    const rational = ratio==="rational", cx=rational?439:417;
    get("ratio").value=ratio;
    set("farName",rational?"Y(1+3/2)":"Y(1+√2)");
    set("distance",rational?"3b/2":"√2 × b");
    attr("far","d","M52 33H"+cx); attr("reflector","cx",cx); attr("farName","x",cx);
    set("armReply",rational ? "The return lasts 3/2 ticks. The correction sin(4πt)/(8π) repeats twice and three times. It passes both comparisons exactly at every start." :
       "The ratio is 2√2 b ÷ (2b) = √2. The correction sin(4πt)/(8π) is detected by an exact diagonal test from zero.");
    choices.forEach((btn,i)=>btn.setAttribute("aria-pressed",i===gap));
    attr("tie","visibility",gap<0?"hidden":"visible");
    set("feedback",gap<0?"The rounded landing times are 0.2426, 0.4142, 0.6569 and 0.8284." :
      ([0,2].includes(gap)?"Yes. ":"That gap is only 3 − 2√2 ≈ 0.171573. ")+
      "Both 0 to C and A to D measure 3√2 − 4 ≈ 0.242641. A pause of 0.21 fits in either one.");
  }
  function experiment() {
    const n = state.budget, d = state.denominator;
    const {p,q,edges,gap,local,eps} = generate(n,d);
    get("budget").value=n; set("budgetValue",n); get("tolerance").value=d; get("clock").value=state.display;
    set("pair","(p, q) = ("+p+", "+q+") · "+edges.length+(edges.length===1?" query":" queries")+" · cap "+(3*q-2));
    const next=p+q, cap=3*next-2, precision = d ? next**2+"/"+d+(next**2>d?" > 1":" ≤ 1"):"0 ≤ 1";
    set("cutoff","Keep q = "+q+". The next pair ("+(p+2*q)+", "+next+") fails. Budget test "+cap+(cap>n?" > ":" ≤ ")+n+". Precision test "+precision+".");
    set("coarse","Coarse ceiling · 3 × "+q+" × "+fmt(eps)+" + 2/"+q+" ≈ "+short(3*q*eps+2/q)+".");
    set("exact","Largest gap · "+label(gap)+" ≈ "+fmt(val(gap))+". Refined ceiling ≈ "+short(local)+".");
    const rate = state.display==="fast"?.02:0;
    const residual = arm => rate*(arm==="Unit"?1:root);
    const fail = edges.findIndex(e=>residual(e[2])>eps);
    set("decision",fail<0?"Pass. All increments meet the tolerance. The refined ceiling applies.":
      "Rejected at query "+(fail+1)+". The residual "+fmt(residual(edges[fail][2]))+" exceeds "+fmt(eps)+". No certificate. Remaining rows show the planned comparisons.");
    const i = Math.min(edges.length, Math.max(1,state.index));
    get("row").max = edges.length; get("row").value=i;
    get("prev").disabled=i<=1;get("next").disabled=i>=edges.length;
    const [a,b,arm] = edges[i-1];
    const clock = x => (1+rate)*val(x)+(rate?0:3);
    set("reading","Query "+i+" of "+edges.length+" · "+arm+". From "+label(a)+" to "+label(b)+". Readings ≈ "+
        fmt(clock(a))+" and "+fmt(clock(b))+". Residual ≈ "+fmt(residual(arm))+"."+
        (val(a)>1?" This start is beyond the first tick.":""));
    const body=get("rows");
    body.replaceChildren();
    edges.forEach(([s,t,h],j)=>{
      const row=body.insertRow();
      row.setAttribute("aria-current",j===i-1);
      for(const text of [j+1,h,label(s),label(t),fmt(residual(h))]) row.insertCell().textContent=String(text);
    });
  }
  const beta=root-1;
  const wave = t=>Math.cos(2*Math.PI*(t-(t>1?1:0)-.5)/beta);
  function drawWave(id,a,b) {
    attr(id,"d",Array.from({length:201},(_,i)=>{
      const t=a+(b-a)*i/200;
      return (i?"L":"M")+(18+200*t).toFixed(2)+" "+(70-41*wave(t)).toFixed(2);
    }).join(" "));
  }
  function windowTest() {
    const s=state.launch/100, late=s>1, t=s+(state.arm===1?1:root);
    get("launch").value=Math.min(state.launch,100);
    get("launch").disabled=late;get("arm").disabled=late;get("arm").value=state.arm;
    set("start",s.toFixed(2));
    attr("depart","cx",18+200*s); attr("depart","cy",70-41*wave(s));
    attr("return","x",13+200*t); attr("return","y",65-41*wave(t));
    set("waveResult",late?"Unit trip from 1.10 to 2.10. Residual ≈ "+fmt(beta/(4*Math.PI)*(wave(t)-wave(s)))+
      ". The late start exposes the hidden error.":"From "+s.toFixed(2)+" to about "+fmt(t)+". Exact residual 0. The two corrections coincide.");
  }
  function show() {prediction();experiment();windowTest();}
  function update(part) {
    state={...state,...part};
    history.pushState({...history.state,clock:state},"",location.href);
    show();
  }
  function bind(id,event,fn) {get(id).addEventListener(event,()=>update(fn(get(id))));}
  for (const id of ["before","after"]) bind(id,"click",()=>({choice:id}));
  choices.forEach((el,i)=>{el.onclick=()=>update({gap:i});});
  bind("reset","click",()=>initial);
  bind("restore","click",()=>({budget:13,denominator:100,index:8,display:"ideal"}));
  bind("ratio","change",el=>({ratio:el.value}));
  bind("budget","input",el=>({budget:+el.value,index:1}));
  bind("tolerance","change",el=>({denominator:+el.value,index:1}));
  bind("clock","change",el=>({display:el.value,index:1}));
  bind("row","input",el=>({index:+el.value}));
  bind("next","click",()=>({index:+get("row").value+1}));
  bind("prev","click",()=>({index:+get("row").value-1}));
  bind("arm","change",el=>({arm:+el.value}));
  bind("launch","input",el=>({launch:+el.value}));
  bind("late","click",()=>({launch:110,arm:1}));
  bind("early","click",()=>({launch:50,arm:1}));
  function save() {history.replaceState({...history.state,clock:state},"",location.href);}
  window.addEventListener("popstate", event=>{
    state=event.state?.clock ?? state;
    if (!event.state?.clock) save();
    show();
  });
  window.addEventListener("hashchange",save);
  drawWave("wave1",0,1);drawWave("wave2",1,1+root);
  show();save();
  document.documentElement.classList.add("ready");
})();
