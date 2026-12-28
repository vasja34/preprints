"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"turns":12,"base":2,"level":1,"early":1,"late":1,"pad":3,"seen":11,"hole":3,"probe":2,"shared":0,"middle":2,"changed":0,"pieces":1,"period":13,"firstPay":1,"factor":2};
  const version="cycle8b";
  const valid=s=>s && s.v===version && (Object.entries(bounds).every(([k,[a,b]])=>Number.isInteger(s[k])&&s[k]>=a&&s[k]<=b));
  let current, committed;
  const bounds={"turns":[1,24],"base":[2,3],"level":[1,6],"early":[1,8],"late":[1,8],"pad":[3,9],"seen":[0,24],"hole":[1,7],"probe":[1,9],"shared":[0,5],"middle":[1,5],"changed":[0,1],"pieces":[1,24],"period":[2,100],"firstPay":[1,3],"factor":[2,6]};

  function render(state) {
    current=state;
    for(const k of Object.keys(initial)){get(k).value=state[k];text(k+"Val",state[k]);}

const {turns:m,base:p,level:k,early:u,late:v,pad,seen,hole,probe,shared,middle,changed,pieces,period,firstPay,factor:z}=state;
const q=Intervals.q, {copies,miss,carry}=Intervals.read(m,p,k),M=2**pad;
text("rankRow","One loop at each time. At depth "+k+" there are "+k+" units at each stage and "+carry+" surviving.");
const timing=get("timing");timing.querySelector("b").style.width=(100*u/(u+v))+"%";timing.querySelector("em").style.width=(100*v/(u+v))+"%";
text("barsRow","Long bars "+carry+". Short bars "+miss+" on each side. Total lifetime "+k*(u+v)+".");
text("costRow","New cost "+(k<=copies?2*Math.min(u,v):0)+". The prime "+p+" contributes at "+copies+" depths.");
text("allRow",m===1?"All lengths and endpoints agree. Total cost 0.":"All primes together give "+(2*Math.min(u,v))+" log("+m+") ≈ "+(2*Math.min(u,v)*Math.log(m)).toFixed(4)+".");
text("signSetup","Turns "+m+", prime "+p+", depth "+k+". "+M+" slots.");
text("signsResult","Agreement with the old coordinate covered "+q(M*k/2-carry,M*k)+". Rational value "+q(M/2-1,M)+". Variance increase "+q(4*miss,M*k)+".");
text("continuous","Probability of exceeding the absolute sum threshold "+q(M*k-carry,2*M*k)+".");
const estimate=M*k*(12-seen);
text("reply","Survival from the model "+carry+". From the 24 trials "+q(estimate,24)+"."+(estimate<0||estimate>24*k?" This sample lies outside the feasible range.":""));
const [x,y]=Intervals.hidden(hole,probe);
text("pairResult","Compare "+(2**(hole-1))+" and "+(2**(hole+1))+" with two copies of "+(2**hole)+". Products both "+4**hole+".");
text("diffResult","Survival before common additions "+x+" versus "+y+". Difference "+(x-y)+".");
text("inversePrice","Least price per system "+2*hole+" log 2. Current price "+(2*hole+shared)+" log 2.");
text("extras",shared===0?"There is no common torsion.":"The common additions leave all differences unchanged.");
const [adj,corner,between]=Intervals.middle(middle);
text("cornerResult","Each adjacent entry "+adj+". Corner "+corner+". Middle bar "+between+".");
text("explainDiff",between<0?"Impossible as a diagram. Transport the two positive diagrams.":"This one entry is nonnegative. Try depth 2.");
text("residualResult",changed?"Determinant 1. No exceptional layer.":"Determinant 2. One half of a direction is lost.");
const slots=Intervals.width(6*pieces);
text("normalizeResult",6*pieces+" segments. "+slots+" slots for the reduced incidence with one root removed. The gap between sign agreement rates is "+q(1,2*slots)+". Contracting the known copies gives 1/64.");
text("binaryResult","In the other construction "+period+" has binary digits "+period.toString(2)+". Use "+Intervals.digits(period)+" edges.");
const a=z**(firstPay-1);
text("scheduleResult","Attainable scores "+[1,2,3].map(j=>j<firstPay?0:a).join(", ")+". Paid time "+q(1,a)+". Score 1.");
text("separateResult","With forbidden restarts "+q(3*z-2,z)+". The largest score at each step requires bringing back a lost coordinate.");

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
  Object.keys(initial).forEach(k=>slider(k));

  const actions={"twelve":{"turns":12,"base":2,"level":1,"early":1,"late":1},"third":{"turns":12,"base":2,"level":3},"eighteen":{"turns":18,"base":3,"level":2},"one":{"turns":1},"unequal":{"turns":12,"base":2,"level":1,"early":5,"late":2},"lights":{"turns":12,"base":2,"level":3,"pad":3,"seen":11},"fullpad":{"pad":4},"miss":{"seen":10},"reveal":{"hole":3,"probe":3,"shared":0},"past":{"hole":3,"probe":4},"costly":{"hole":3,"probe":3,"shared":3},"failed":{"middle":2},"nextstep":{"middle":3},"intact":{"changed":0,"pieces":1},"swap":{"changed":1},"splitmore":{"pieces":8},"later":{"firstPay":3},"compare":{"factor":5}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
