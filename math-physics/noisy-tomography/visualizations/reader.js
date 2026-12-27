"use strict";
(() => {
  const byId = id => document.getElementById(id);
  const set = (id, text) => { byId(id).textContent = text; };
  const attr = (id, key, value) => byId(id).setAttribute(key, value);
  const notice = (id, text, bad=false) => {
    set(id, text);
    byId(id).classList.toggle("warning", bad);
  };
  const fmt = (x, digits=7) => String(Number(x.toPrecision(digits)));
  const tuple = xs => "(" + xs.map(x => fmt(x, 8)).join(", ") + ")";
  const start = () => ({
    t:1, flipped:false, raw:[...labData.triples[0]], j:0, lam:1, iter:0,
    rows:labData.reports.map(row => row.map(String)), index:1, audit:false,
    factor:2, epsilon:"0.03125", equal:false, g:1, units:"raw", penalty:"1"
  });
  let s = start();

  // Raw data are parsed once per render. Keep integers through every decision.
  function rational(value, limit=6) {
    const match = /^([+-]?)(\d+)(?:(\/|\.)(\d+))?$/.exec(value.trim());
    if (!match || match[2].length > limit || (match[4] || "").length > limit) return null;
    const [, sign, whole, sep, part] = match;
    const n = BigInt(whole + (sep === "." ? part : "")) * (sign === "-" ? -1n : 1n);
    const d = sep === "/" ? BigInt(part) : 10n ** BigInt((part || "").length);
    return d ? [n,d] : null;
  }
  const ratio = (n,d) => Number(n)/Number(d);
  function fraction(n,d) {
    let a = n < 0n ? -n : n, b = d;
    while (b) [a,b] = [b,a%b];
    return d === a ? String(n/a) : String(n/a) + "/" + String(d/a);
  }
  const compare = (x,y) => x[0]*y[1]-x[1]*y[0];
  function common() {
    const qs = s.raw.map(x => rational(x));
    if (qs.some(q => !q || q[0] > 100n*q[1] || q[0] < -100n*q[1])) return null;
    const d = qs.reduce((a,q) => a*q[1],1n);
    return [d,...qs.map(([a,b]) => a*(d/b))];
  }

  function showSwap() {
    const {t, flipped} = s, top = 3*t;
    const den = flipped ? [t, 2*t] : [2*t, t];
    byId("scale").value = t;
    set("scaleValue", t);
    set("sMeter", "S = " + top);
    const label = d => fmt(top - 1/d,5);
    ["A","B"].forEach((letter,i) => {
      set("read"+letter, letter+"  "+label(den[i]));
      set("gap"+letter, fraction(1n,BigInt(den[i])));
      set("fit"+letter, den[i]);
    });
    set("sumTest", den.join(" + ")+" = S = "+top+"   ✓");
    set("swapDesc", "Subtract "+den.map(label).join(" and ")+" (rounded) from "+top+
        ". The exact reciprocals are "+den.join(" and ")+".");
    set("gain", "Each change of "+fraction(1n,BigInt(2*t))+" moves a fitted answer by "+t+
        ". Gain ×"+2*t*t+". Window decimals are rounded.");
  }

  // m and h represent the dial position m/h. P, Q, T have denominator h.
  function test(data,m,k) {
    const [d,p,q,r] = data;
    const h = d*k, P = 2n*m-(p+r)*k, Q = 2n*m-(q+r)*k, T = m-r*k;
    const D = P*Q-T*T, sum = (P+Q-T)*h;
    const ok = P>0n && D>0n;
    return {m,h,P,Q,T,D,ok,sum,left:ok && sum*h <= m*D};
  }
  function bisect(data,j) {
    const [d,p,q,r] = data;
    const width = d + [p,q,r].reduce((a,b) => a>b ? a:b,0n);
    let low=0n, k=1n, last=null;
    for (let i=0; i<j; i++) {
      k *= 2n;
      low *= 2n;
      last = test(data,low+width,k);
      if (!last.left) low += width;
    }
    const top = test(data,low+width,k);
    return {low,top,last,U:ratio(width,d)};
  }
  function shortcut([d,p,q,r]) {
    const x = r-p, y = r-q;
    if (x<=0n || y<=0n) {
      notice("shortcut","A gap is zero or negative. No perpendicular fit. Use the dial.",true);
      return;
    }
    const pass = d*d*(x+y) === r*x*y;
    const text = fraction(d,x)+" + "+fraction(d,y)+" = "+fraction(d*(x+y),x*y);
    notice("shortcut",text+(pass ? ". Sum equals S. The fit has c = 0." :
        " ≠ "+fraction(r,d)+". The fit needs a nonzero c."),!pass);
  }
  function showDial(data) {
    s.raw.forEach((x,i) => { byId("raw"+i).value = x; });
    set("depth", "Step "+s.j+" / 64");
    byId("dialResult").hidden = !data;
    byId("prev").disabled = !data || !s.j;
    byId("next").disabled = !data || s.j === 64;
    byId("forty").disabled = !data;
    if (!data) {
      notice("shortcut","Incomplete or invalid triple. Check the range, fraction and denominator.",true);
      return;
    }
    shortcut(data);
    const {low,top,last,U} = bisect(data,s.j);
    if (last) {
      const {m,h,P,Q,T,D,left,ok,sum} = last;
      set("midpoint","Midpoint m = "+fraction(m,h));
      set("entries","P = "+fraction(P,h)+" · Q = "+fraction(Q,h)+" · T = "+fraction(T,h)+" · D = "+fraction(D,h*h));
      const result = !ok ? (P<=0n ? "P ≤ 0" : "D ≤ 0") :
        "Sum "+fraction(sum,D)+(sum*h === m*D ? " = m" : left ? " < m" : " > m");
      notice("decision",result+(left ? ". Keep left." : ". Move right."),!ok);
      attr("retained","d",left ? "M8 14H180" : "M180 14H352");
      attr("halves","aria-label",left ? "Left half retained" : "Right half retained");
    } else {
      set("midpoint","Predict the first move. Start at m = "+fraction(top.m,2n*top.h)+".");
      set("entries","");
      notice("decision","The whole starting interval is available.");
    }
    byId("halves").toggleAttribute("hidden",!last);
    const {m,h,P,Q,T,D} = top;
    set("bracket","Current interval ("+fraction(low,h)+", "+fraction(m,h)+"].");
    const trial = [Q,-T,P].map(v => ratio(v*h,D));
    set("trial","Upper trial (a, c, b) ≈ "+tuple(trial)+".");
    set("precision","Frobenius error bound before rounding ≈ "+
        fmt(Math.sqrt(8/2**s.j)*U*U,5)+". The decisions and endpoints use integers.");
  }

  function force([a,c,b],[A,B,S],lambda) {
    const diff = a+b+2*c-S;
    return [b+lambda*(a-A+diff), -c+lambda*diff, a+lambda*(b-B+diff)];
  }
  function move(X,y,l) {
    const eta = 1/(1+6*l);
    const [a,c,b] = force(X,y,l).map((v,i) => X[i]-eta*v);
    const m = (a+b)/2, half = (a-b)/2, h = Math.hypot(half,c);
    const root = u => u<0 ? 2*eta/(Math.hypot(u,2*Math.sqrt(eta))-u) :
                             (Math.hypot(u,2*Math.sqrt(eta))+u)/2;
    const up = root(m+h), down = root(m-h);
    // Difference quotient of the positive root, also valid at h = 0.
    const beta = up*down/(up*down+eta), mean = (up+down)/2;
    return {X:[mean+beta*half,beta*c,mean-beta*half],
            before:[m-h,m+h], after:[down,up]};
  }
  function showIteration(data) {
    byId("lam").value = s.lam;
    ["one","more","longer"].forEach(id => { byId(id).disabled = !data || s.iter>=5000; });
    byId("backStep").disabled = !data || !s.iter;
    ["table","residual","pure","eig"].forEach(id => {byId(id).hidden=!data;});
    if (!data) { notice("record","Enter a valid triple at the dial first.",true); return; }
    const [d,...nums] = data, y = nums.map(n=>ratio(n,d));
    notice("record","Record ("+s.raw.join(", ")+") · η = 1/"+(1+6*s.lam)+
           " · step "+s.iter+" · gain "+(s.lam===1 ? "unbounded" : "≤ "+fraction(BigInt(s.lam),BigInt(s.lam-1))));
    let step = {X:[1,0,1]};
    for (let i=0; i<s.iter; i++) step = move(step.X,y,s.lam);
    set("eig",s.iter ? "Last eigenvalues "+tuple(step.before)+" → "+tuple(step.after) :
        "Start with the identity. Predict the two eigenvalues after the first move.");
    const [a,c,b] = step.X, det=a*b-c*c;
    if (!(det > 0) || !Number.isFinite(det)) {
      set("table","Positivity check failed. No numerical answer.");
      set("residual",""); set("pure",""); return;
    }
    set("table","(a, c, b) ≈ "+tuple(step.X)+" · determinant ≈ "+fmt(det));
    const [p,q,r] = force(step.X,y,s.lam);
    const err = Math.hypot(p-b/det, Math.SQRT2*(q+c/det), r-a/det);
    set("residual","Predicted windows ≈ "+tuple([a,b,a+b+2*c])+
          ". Stationarity residual norm ≈ "+fmt(err,4)+".");
    const half=(a-b)/2, m=Math.hypot(1,half,c);
    set("pure","After pure correction ≈ "+tuple([m+half,c,m-half])+".");
  }

// Only the post-decode audit below consumes a hidden energy.
  function decode(values) {
    if (values.some(v => !/^-?\d{1,3}$/.test(v) || +v < -31 || +v > 531)) return null;
    const all = values.map((v,i) => ({k:labData.order[i], v:+v, high:+v>190})).sort((a,b)=>a.k-b.k);
    const end = (all.length-1)/2;
    for (let n=1; n<=end; n++) {
      const block = all.filter(x=>Math.abs(x.k)<=n);
      const hit = block.find((p,i)=>p.high && i+1<block.length && !block[i+1].high);
      if (hit) {
        const k = hit.k, a = k<0?9n:16n, b = k<0?16n:9n;
        return {all,k,n,estimate:fraction(2n*a**BigInt(Math.abs(k)),b**BigInt(Math.abs(k)))};
      }
    }
    return {all};
  }
  function area(x,y) {
    const N = 512, h = (y-x)/N;
    let sum = 0;
    for (let i=0;i<=N;i++) {
      const z = x+i*h;
      sum += (i===0 || i===N ? 1 : i%2 ? 4 : 2)*Math.exp(-z*z/2);
    }
    return h*sum/(3*Math.sqrt(2*Math.PI));
  }
  function audit(answers) {
    if (answers.some(row=>!row)) {
      notice("audit","Complete all rows with valid readings to check the errors.",true); return;
    }
    const truth = [9/4,4/9,97/36];
    const errors = answers.flatMap((row,i) => row.all.map(({k,v}) => {
      const z = (4/3)**k / Math.sqrt(truth[i]);
      return Math.abs(v/1000 - (0.5-area(0,z)));
    }));
    const err = Math.max(...errors);
    const note = Math.abs(err-1/32)<1e-9 ? "Too close to decide numerically." :
        err>1/32 ? "These reports violate the error promise for this signal." :
                   "These reports agree with the error promise for this signal.";
    notice("audit","Hidden energies (9/4, 4/9, 97/36). Largest error across all 13 positions ≈ "+
        fmt(err,6)+". "+note+" The Python check encloses the original reports exactly.",err>=1/32-1e-9);
  }
  function showRanks() {
    byId("which").value = s.index;
    const values=s.rows[s.index];
    labData.order.forEach((k,i)=>{
      byId("slot"+i).hidden=i>=values.length;
      byId("report"+i).value=values[i]??"";
    });
    const answers=s.rows.map(decode), result=answers[s.index];
    const list=byId("sorted");
    list.replaceChildren();
    if (result) {
      for (const {k,v,high} of result.all) {
        const item = document.createElement("li");
        if (!high) item.classList.add("low");
        if (k===result.k || k===result.k+1) item.classList.add("marked");
        const index = document.createElement("span"), value=document.createElement("strong");
        index.textContent="k "+k; value.textContent=v;
        item.append(index,value,high?"H":"L");
        list.append(item);
      }
    }
    if (result?.estimate) {
      notice("crossing","Crossing at k = "+result.k+" in the first "+(2*result.n+1)+
          " reports. Estimate "+result.estimate+".");
    } else {
      notice("crossing",result ? "No H to L crossing yet. Request a larger block. This fixed worksheet stops here." :
          "Use whole thousandths in the indicated range.",true);
    }
    const success=answers.every(a=>a?.estimate);
    set("estimates","Decoded (A, B, S) = ("+answers.map(a=>a?.estimate??"pending").join(", ")+").");
    byId("send").disabled=!success;
    set("reveal",s.audit ? "Cover signal" : "Check hidden signal");
    attr("reveal","aria-expanded",s.audit);
    byId("audit").hidden=!s.audit;
    if (s.audit) audit(answers); else set("audit","");
  }
  function showNoise() {
    const f=s.factor, x=Math.sqrt(2*Math.log(f)/(f*f-1)), right=f*x;
    const gap=area(x,right);
    byId("factor").value=f;
    byId("epsilon").value=s.equal ? "Δ(f)/2" : s.epsilon;
    byId("epsilon").disabled=s.equal;
    attr("equal","aria-pressed",s.equal);
    set("equal",s.equal ? "Use decimal error" : "Set exact equality");
    set("cutoff","x ≈ "+fmt(x)+" · fx ≈ "+fmt(right)+" · Δ ≈ "+fmt(gap,10));
    // Curve and highlighted area use the same horizontal transform.
    const u=z=>14+104*z;
    function path(a,b) {
      const commands=[];
      for (let i=0;i<=150;i++) {
        const z=a+(b-a)*i/150;
        commands.push(u(z).toFixed(3)+" "+(142-120*Math.exp(-z*z/2)).toFixed(3));
      }
      return commands.join("L");
    }
    attr("curve","d","M"+path(0,3.15));
    attr("area","d","M"+u(x)+" 142L"+path(x,right)+"L"+u(right)+" 142Z");
    attr("loX","x",u(x)-7);attr("hiX","x",u(right)+9);
    set("curveDesc","Thresholds "+fmt(x,4)+" to "+fmt(right,4)+" enclose area "+fmt(gap,5)+".");
    const eps=Number(s.epsilon);
    if (s.equal) notice("boundary","2ε = Δ exactly. No universal finite deterministic calibration.",true);
    else if (!/^(?:\d+\.?\d*|\.\d+)$/.test(s.epsilon) || eps<0 || eps>1)
      notice("boundary","Enter a decimal between 0 and 1.",true);
    else if (eps===0 && /[1-9]/.test(s.epsilon))
      notice("boundary","Positive decimal outside the numerical range. No decision.",true);
    else if (Math.abs(2*eps-gap)<1e-8)
      notice("boundary","Too close for this numerical comparison. Use the exact equality control for contact.",true);
    else if (eps===0) notice("boundary","Zero error. One exact rank suffices for a nonzero arrow.");
    else if (2*eps<gap) notice("boundary","2ε ≈ "+fmt(2*eps,10)+" < Δ. A finite search works for each input.");
    else notice("boundary","2ε ≈ "+fmt(2*eps,10)+" > Δ. No universal finite deterministic calibration.",true);
  }
  function bounds() {
    const row = labData.thresholds.find(([g,units])=>Number(g)===s.g && units===s.units);
    return row.slice(2).map(x=>rational(x,24));
  }
  function showUnits() {
    byId("modes").value=s.g;
    byId("unitsChoice").value=s.units;
    byId("penalty").value=s.penalty;
    const [lo,hi]=bounds(), penalty=rational(s.penalty,18);
    const exact=s.g===1 && s.units==="raw";
    set("band",exact ? "Critical penalty γ = 1 exactly." :
        "γ ≈ "+fmt(ratio(...lo),8)+". Exact range ["+fraction(...lo)+", "+fraction(...hi)+").");
    if (!penalty || penalty[0] < 0n)
      notice("testPenalty","Enter a nonnegative decimal or fraction, up to 18 digits per part.",true);
    else if (exact && compare(penalty,lo)===0n)
      notice("testPenalty","Critical. Convex with a unique fit. The two-record gain is unbounded.");
    else if (compare(penalty,lo)<0n)
      notice("testPenalty","Below critical. The objective is nonconvex.",true);
    else if (compare(penalty,hi)>=0n || exact)
      notice("testPenalty","Above critical. The fit is unique and the prediction gain is finite.");
    else notice("testPenalty","Inside the enclosure. Refine the interval before deciding equality.",true);
  }
  function render() {
    const data=common();
    showSwap();showDial(data);showIteration(data);showRanks();showNoise();showUnits();
  }
  // A fragment jump can create an entry with null state. Copy the current
  // snapshot into that entry before the reader changes another control.
  function remember(push) {
    const method=push ? "pushState" : "replaceState";
    history[method]({tomography:s},"",location.href);
  }
  function apply(changes,push=true) {
    s={...s,...changes};
    render();
    remember(push);
  }
  function bind(id,fn) {
    byId(id).addEventListener("click",()=>apply(fn()));
  }
  function select(id,fn) {
    byId(id).addEventListener("change",e=>apply(fn(e.target.value)));
  }
  function edit(id,fn) {
    const field=byId(id);
    let fresh=true;
    window.addEventListener("popstate",()=>{fresh=true;});
    field.addEventListener("input",()=>{
      const caret=field.selectionStart;
      apply(fn(field.value),fresh);
      field.setSelectionRange(caret,caret);
      fresh=false;
    });
    field.addEventListener("blur",()=>{fresh=true;});
  }
  let moving=false;
  byId("scale").addEventListener("input",e=>{
    apply({t:Number(e.target.value)},!moving); moving=true;
  });
  byId("scale").addEventListener("change",()=>{moving=false;});
  bind("ten",()=>({t:10}));
  bind("flip",()=>({flipped:!s.flipped}));
  bind("restart",()=>({t:1,flipped:false}));
  const resetSolvers = raw=>({raw,j:0,iter:0});
  document.querySelectorAll("[data-raw]").forEach(b=>{
    b.addEventListener("click",()=>apply(resetSolvers([...labData.triples[+b.dataset.raw]])));
  });
  s.raw.forEach((_,i)=>edit("raw"+i,value=>{
    const raw=s.raw.slice(); raw[i]=value; return resetSolvers(raw);
  }));
  bind("next",()=>({j:Math.min(64,s.j+1)}));
  bind("prev",()=>({j:Math.max(0,s.j-1)}));
  bind("rewind",()=>({j:0}));
  bind("forty",()=>({j:40}));
  select("lam",v=>({lam:+v,iter:0}));
  for (const [id,count] of [["backStep",-1],["one",1],["more",25],["longer",500]]) {
    bind(id,()=>({iter:Math.max(0,Math.min(5000,s.iter+count))}));
  }
  bind("defaultIter",()=>({lam:1,iter:0}));
  select("which",v=>({index:+v,audit:false}));
  function updateRow(row) {
    const rows=s.rows.slice(); rows[s.index]=row;
    return {rows,audit:false};
  }
  labData.order.forEach((_,i)=>edit("report"+i,v=>{
    const row=s.rows[s.index].slice(); row[i]=v; return updateRow(row);
  }));
  bind("eraseCross",()=>updateRow(s.rows[s.index].map(()=>"100")));
  bind("originalRanks",()=>({rows:start().rows,index:1,audit:false}));
  bind("reveal",()=>({audit:!s.audit}));
  byId("send").addEventListener("click",()=>{
    const answers=s.rows.map(decode);
    if (!answers.every(a=>a?.estimate)) return;
    apply({...resetSolvers(answers.map(a=>a.estimate)),lam:1});
    location.hash="dial";
    byId("dial").focus({preventScroll:true});
    byId("dial").scrollIntoView();
  });
  select("factor",v=>({factor:+v}));
  edit("epsilon",v=>({epsilon:v}));
  bind("equal",()=>({equal:!s.equal}));
  bind("tooLoud",()=>({epsilon:"0.09",equal:false}));
  bind("noiseReset",()=>({factor:2,epsilon:start().epsilon,equal:false}));
  select("modes",v=>({g:+v}));
  select("unitsChoice",v=>({units:v}));
  bind("changeUnits",()=>({units:s.units==="raw"?"unit":"raw"}));
  edit("penalty",v=>({penalty:v}));
  bind("safe",()=>({penalty:String(Math.floor(ratio(...bounds()[1]))+1)}));
  bind("resetUnit",()=>({g:1,units:"raw",penalty:"1"}));
  document.querySelector(".rail .reset").addEventListener("click",()=>apply(start()));
  window.addEventListener("popstate",e=>{
    moving=false;
    if (e.state?.tomography) { s=e.state.tomography; render(); }
    else remember(false);
  });
  if (history.state?.tomography) s=history.state.tomography;
  render();
  remember(false);
  document.documentElement.classList.add("ready");
})();
