"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"prefix":0,"one":2,"two":0,"three":1,"pulse":2,"base":2,"position":6,"level":2,"log":8,"divisor":1,"stretch":1,"globalStop":0,"s2":1,"s3":1,"s5":1,"massA":3,"massB":3,"massC":3,"massD":3,"alpha":6,"trials":3,"cut":8,"gain":16};
  const version="finite1";
  const valid=s=>s && s.v===version && (Object.entries(bounds).every(([k,[a,b]])=>Number.isInteger(s[k])&&s[k]>=a&&s[k]<=b));
  let current, committed;
  const bounds={"prefix":[0,3],"one":[0,2],"two":[0,2],"three":[0,2],"pulse":[0,2],"base":[2,3],"position":[-72,72],"level":[1,7],"log":[0,40],"divisor":[1,2],"stretch":[1,2],"globalStop":[0,6],"s2":[0,6],"s3":[0,6],"s5":[0,6],"massA":[0,12],"massB":[0,12],"massC":[0,12],"massD":[0,12],"alpha":[1,7],"trials":[0,12],"cut":[1,16],"gain":[1,256]};

  function render(state) {
    current=state;
    for(const k of Object.keys(initial)){get(k).value=state[k];text(k+"Val",state[k]);}

const q=Signals.fraction,{prefix,pulse,position,level,log,globalStop,s2,s3,s5,massA,massB,massC,massD,alpha,trials,cut,gain}=state;
const m=Signals.meter(state);
text("atfirst","Shared prefix "+m.labels+". Light so far "+m.light+".");
text("arrayA","A at position "+(prefix+1)+" has brightness "+q(pulse,2)+", then darkness. Total "+m.a+".");
text("arrayB","B skips that position, then stays lit. Total "+m.b+".");
text("sameI",m.a===m.b?"Same reading, different endings.":"Different readings. Try another flash.");
const {total,full}=Signals.bands(position);
get("evenBar").style.width=total[0]*25+"%";
get("oddBar").style.width=total[1]*25+"%";
text("bandAt","v = "+q(position,12)+". Even weight "+q(total[0],4)+", odd weight "+q(total[1],4)+".");
text("coverAt","Centres with full weight · "+full.join(", "));
text("bandWhy",full.length===2?"These two centres use different blocks. Neither interferes with the other.":"The selected block keeps its witness unchanged.");
const u=Signals.piece(state);
text("hatAt","z = "+q(log,8)+". Chosen j = "+u.j+", weight "+u.height+". Scale "+u.b+".");
text("scaleAt","Mass "+u.t+", depth "+u.k+". Movement at most "+u.travel+".");
text("boundAt",level>1?"Initial extra length at prime two ≥ "+u.bound+".":"The coefficient is one, a unit at prime two.");
text("guarantee",level>1?"Surviving length ≥ "+u.saved+".":"No positive contribution at prime two.");
text("atPrime","Primes 2, 3, 5, 7, 11, 13, 17.");
text("stages","Counts "+Signals.visits(state).join(", ")+".");
const forever=[2,3,5].filter((_,i)=>[s2,s3,s5][i]===0);
text("localConclusion",globalStop?"Stops at level "+globalStop+". The mark has a finite preparation.":forever.length?"The following primes keep receiving pieces · "+forever.join(", "):"Each fixed prime settles. The fresh stream keeps changing primes.");
const box=Signals.divide([massA,massB,massC,massD]);
if(box.total<=12){
  text("load","Atomic mass "+q(box.total,12)+". Continuous part "+q(12-box.total,12)+".");
  text("splitSeed","Send to the first side · "+box.labels+". Side weights "+q(box.bill,12)+" and "+q(box.total-box.bill,12)+".");
  text("optimum","Smallest worst error "+q(box.risk,12)+".");
}else{
  text("load","Atomic mass "+q(box.total,12)+" exceeds one.");
  text("splitSeed","Reduce the weights to at most twelve units.");
  text("optimum","No probability law.");
}
text("chanceNow","Success per trial "+q(alpha,8)+". Probability of still waiting after "+trials+" trials · "+q((8-alpha)**trials,8**trials)+".");
text("costNow","Mean readings "+q(8,alpha)+".");
const scale=2**cut;
text("testHere","Tail "+q(1,scale)+". With this gain the test gives "+q(Math.min(gain,scale),scale)+".");
text("sameGain","With m = i the test gives "+q(cut,scale)+".");
text("lateGain","At fixed i = "+cut+" the first gain giving one is "+scale+".");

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

  const actions={"basic":{"prefix":0,"one":2,"two":0,"three":1,"pulse":2,"base":2},"shift":{"prefix":3,"one":2,"two":0,"three":1,"pulse":2,"base":2},"tern":{"prefix":0,"pulse":2,"base":3},"match":{"prefix":0,"pulse":1,"base":3},"doubleBand":{"position":6},"slant":{"position":10},"negative":{"position":-12},"signal":{"level":2,"log":8,"divisor":1,"stretch":1},"less":{"level":2,"log":8,"divisor":2,"stretch":1},"backUp":{"level":2,"log":8,"divisor":2,"stretch":2},"absence":{"level":1,"log":8,"divisor":1,"stretch":1},"travel":{"globalStop":0,"s2":1,"s3":1,"s5":1},"persistent":{"globalStop":0,"s2":0,"s3":1,"s5":1},"halt":{"globalStop":3,"s2":0,"s3":1,"s5":1},"fair":{"massA":3,"massB":3,"massC":3,"massD":3},"thirds":{"massA":4,"massB":4,"massC":4,"massD":0},"hybrid":{"massA":3,"massB":1,"massC":1,"massD":1},"full":{"massA":0,"massB":0,"massC":0,"massD":0},"normal":{"alpha":6,"trials":3},"slow":{"alpha":4,"trials":3},"near":{"alpha":7,"trials":3},"diagonal":{"cut":8,"gain":8},"moreGain":{"cut":8,"gain":256},"later":{"cut":16,"gain":16}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
