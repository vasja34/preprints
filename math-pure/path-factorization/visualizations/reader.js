"use strict";
(() => {
  const get = id => document.getElementById(id);
  const text = (id,v) => {get(id).textContent=v;};
  const decimal = (a,b) => {
    let digits = Math.trunc(a/b)+".";
    for (let r=a%b; r;) {
      r *= 10;
      digits += Math.trunc(r/b);
      r %= b;
    }
    return digits;
  };
  const fmt = i => (i>0?"+":"")+i+"/8";
  let current;
  function draw(s) {
    current=s;
    const [name,left,right,comment]=examples[s.mode];
    const masked = s.mode==="masked";
    get("mode").value=s.mode;
    text("snapshot",name+" · At the first filling by rank");
    text("answer","All edges arrive at 1. "+comment);
    text("rankTime",left);
    text("oneTime",right);
    get("oneFace").setAttribute("fill",masked?"none":"#326957");
    text("faceLabel",masked?"hole":"filled");
    text("drawing-desc",name+". "+comment);
    const bits=s.rule.split("").map(Number);
    bits.forEach((x,i)=>{
      text("b"+i,x);
      text("print"+i,x);
      get("b"+i).setAttribute("aria-pressed",String(x===1));
    });
    function counts(label,i,j) {
      const a=bits[i]+bits[j], b=bits.reduce((p,q)=>p+q)-a;
      text(label.toLowerCase()+"Count","D = 1 occurs in "+a+"/4 with "+label+" = 0 and "+b+"/4 with "+label+" = 1.");
      return a===b;
    }
    const cu=counts("U",0,1),cv=counts("V",0,2);
    const reason=cu&&cv?"keeps both edges. "+(bits.every(x=>x===bits[0])?"Only S is recorded.":"This is masked parity up to a relabeling.") :
      "changes the independence test with "+(cu?"V":cv?"U":"both U and V")+". The equal-edge calculation no longer applies.";
    text("truth",s.rule+" "+reason);
    for(const id of ["k","m","yy","ey","ep"]) get(id).value=s[id];
    const k=(s.k/100).toFixed(2), w=2**s.m;
    text("kv",k);
    text("mv",s.m);
    text("extra","k = "+k+", m = "+s.m+". "+(s.k<=42?"Erase 1/"+w+" of the heads cases. Out of "+(8*w)+" outcomes, 4 lose the answer and "+(4*w-4)+" keep it.":"The full reveal branch is independent of m."));
    const bracket=(50-s.k)*s.m-50;
    text("lower",s.k>42?"The paper uses the other construction here.":
      bracket<=0?"Second erasure gives no positive certificate from this estimate.":
      "Second erasure gives a gain of at least "+decimal(12*bracket,25*200*w)+". "+
      (12*bracket*10000>=25*200*w?"This covers the 1/10000 threshold.":"This falls short of the 1/10000 threshold."));
    text("upper",s.k<42?"The uniform full reveal estimate starts at 0.42.":"Full reveal gives a gain of at least 0.0024.");
    const y=s.yy+s.ey,p=8+s.ep,keep=2*y>=p;
    text("yv",s.yy+"/8");
    text("eyv",fmt(s.ey));
    text("epv",fmt(s.ep));
    text("readings","y/p = "+s.yy+"/8. Reported overlap "+y+"/8. Reported rank "+p+"/8.");
    text("decision","2 × "+y+"/8 "+(keep?"≥":"<")+" "+p+"/8. "+(keep?"Keep this probe.":"Try the next probe."));
    text("contract",s.yy>=6?"At or above 3/4. Every allowed error keeps this probe.":
      s.yy<=2?"At or below 1/4. Every allowed error misses this probe.":"Between the two thresholds. The near and far guarantees are silent.");
  }
  function update(delta,record=true) {
    const state={...current,...delta};
    if(record) history.pushState(state,"",location.href);
    draw(state);
  }
  get("mode").onchange=e=>update({mode:e.target.value});
  for(let i=0;i<4;i++)get("b"+i).onclick=()=>{
    const r=[...current.rule];
    r[i]=String(1-Number(r[i]));
    update({rule:r.join("")});
  };
  for(const id of ["k","m","yy","ey","ep"]) {
    get(id).oninput=e=>update({[id]:e.target.valueAsNumber},false);
    get(id).onchange=e=>update({[id]:e.target.valueAsNumber});
  }
  const runs={six:{k:42,m:6},seven:{k:42,m:7},reveal:{k:47},near:{yy:6,ey:-1,ep:1},
    far:{yy:2,ey:1,ep:-1},tie:{yy:4,ey:0,ep:0},parity:{rule:"0110"},
    break:{rule:"0111"},reset:initialReadings};
  for(const [id,delta] of Object.entries(runs))(id==="reset"?document.querySelector(".rail .reset"):get(id)).onclick=()=>update(delta);
  function restore(s){
    if(!s?.rule) history.replaceState(current??initialReadings,"",location.href);
    draw(history.state);
  }
  restore(history.state);
  addEventListener("popstate",e=>restore(e.state));
  document.documentElement.classList.add("ready");
})();
