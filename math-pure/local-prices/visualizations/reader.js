"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"key":0,"vote":0,"s":8,"d":5,"k":3};
  const version="local-prices-1";
  const valid=s=>s && s.v===version && ([s.key,s.vote,s.s,s.d,s.k].every(Number.isInteger)&&s.key>=0&&s.key<18&&s.vote>=0&&s.vote<=4&&s.s>=8&&s.s<=14&&s.d>0&&s.d<=25&&s.k>=0&&s.k<=s.d);
  let current, committed;
  
  function render(state) {
    current=state;
    const {key,vote,s,d,k}=state;
    const r=priceFor(key,vote,s);
    const [a,b,c]=fourthLine(key);
    get("line").value=key;get("height").value=s;
    get("rank").value=d;get("extra").max=d;get("extra").value=k;
    text("index",(key+1)+" of 18");
    text("l4","Coordinates ("+[a,b,c].join(", ")+") in the basis u, v, w.");
    text("lines",r.inside?"Room A · Same line. Dropping the u coordinate leaves a nonzero multiple of v.":"Room B · Different lines. The w coordinate survives.");
    text("heights",r.heads+" twice, "+r.feet+" three times");
    text("ballot",r.w.join(" · ")+" votes in observer order");
    ["equal","v1","v2","v3","v4"].forEach((id,j)=>get(id).setAttribute("aria-pressed",String(vote===j)));
    text("result",r.optimal?"Pass · Lowest possible squared cost":r.valid?"Pass · There is a cheaper choice":"Fail · An unpaid dimension");
    const f=r.failure;
    text("why",f?"Dimension "+f.d+" with intersections ("+f.row.split("").join(", ")+") needs "+f.lhs+". The first "+f.d+" heights pay "+f.rhs+".":"All 12,278 subspaces are covered. Your squared sum divided by two is "+r.rho+".");
    text("hint",r.inside?"Try equal votes and a total of 1 on the first two heights.":"Try five identical heights. Which observer should receive the extra vote?");
    text("price",(r.inside?"A":"B")+" · Best ρ = "+r.min+" · Exponent R = "+r.rate+" · Cost R − 1 = "+r.cost);
    text("gap","Gain in the logarithmic exponent over four independent tails = "+(r.inside?"8/5":"3/2")+".");
    text("person",d);text("ambient",k+" extra, D = "+(2*d+k));
    const [lo,high,q,diff]=graphFor(d,k);
    text("qvalue","Minimum ρ = "+lo+" · Maximum ρ = "+high);
    text("qgap","Excess over d/D = "+diff+".");
    text("gcost","At yes rate "+ratio(d,2*d+k)+" the smallest sum on twelve ordered edges is "+q+".");
  }
  function update(change,save=true) {
    const next={...current,...change,v:version};
    if(!valid(next))return;
    if(save&&JSON.stringify(next)!==JSON.stringify(committed)){
      history.pushState(next,"",location.href);committed=next;
    }
    render(next);
  }
  function slider(id,key=id){
    get(id).oninput=e=>update({[key]:e.target.valueAsNumber},false);
    get(id).onchange=e=>update({[key]:e.target.valueAsNumber});
  }
  function restore(state){
    const data=valid(state)?state:committed??{...initial,v:version};
    if(!valid(state))history.replaceState(data,"",location.href);
    committed=data;render(data);
  }
  slider("line","key");slider("height","s");slider("extra","k");
  const resize=(e,save)=>{const d=e.target.valueAsNumber;update({d,k:Math.min(current.k,d)},save);};
  get("rank").oninput=e=>resize(e,false);
  get("rank").onchange=e=>resize(e,true);
  const actions={inside:{key:0},outside:{key:2},equal:{vote:0},v1:{vote:1},v2:{vote:2},v3:{vote:3},v4:{vote:4},tilt:{s:10},flat:{s:8},five:{d:2,k:1},thirteen:{d:5,k:3},edge:{d:5,k:0}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
