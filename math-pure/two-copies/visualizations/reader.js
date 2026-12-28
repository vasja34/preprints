"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"d":7,"sites":2,"l0":1,"l1":0,"l2":1,"l3":0,"l4":0,"trial":2,"exp":8,"many":100};
  const version="copies-reading-1";
  const valid=s=>s && s.v===version && ([2,7].includes(s.d)&&validInt(s.sites,1,100)&&validInt(s.trial,1,100)&&validInt(s.exp,4,20)&&validInt(s.many,2,100)&&lengths.every(key=>validInt(s[key],0,4)));
  let current, committed;
  const validInt=(v,a,b)=>Number.isInteger(v)&&v>=a&&v<=b;
  const lengths=["l0","l1","l2","l3","l4"];
  const sliders=["sites","trial","many","exp",...lengths];
  function render(state) {
    current=state;
    for(const v of sliders)get(v).value=state[v];
    const {d,sites,trial,many,exp}=state;
    for(const v of [2,7])get("degree"+v).setAttribute("aria-pressed",String(v===d));
    text("nval",sites);
    text("which",d===7?"Six positions, seven versions. The second assembly shares the version.":"Each of two roots appears in three positions. Both rules are fair.");
    const m=Copies.view(d,sites);
    text("comparison","Pair prediction "+m.m0+". Shared assembly reads "+m.m+". Excess "+m.gap+".");
    text("span","Four-product span "+m.left+" and "+m.right+".");
    text("qall","Fresh choices · "+sites+" matching · "+m.r);
    text("kall","Shared version · "+sites+" matching · "+m.s);
    const a=lengths.map((id,i)=>{text("v"+i,state[id]);return state[id];});
    const z=Copies.weights(d,a);
    text("bars","At heights 1 to 5 we have "+z.col.join(", ")+".");
    const top=Math.max(...z.col,1);
    get("marks").replaceChildren(...z.col.map(c=>{const e=document.createElement("i");e.style.height=String(91*c/top)+"px";return e;}));
    text("sum","Total length "+z.n+". Sum of squares "+z.loss+". Degree "+d+".");
    text("pred",z.rate?"Prediction "+z.rate+".":"An empty list has no normalized reading.");
    text("tval",trial);
    const [a1,b1]=Copies.toy(trial);
    text("first","Rule A · "+a1);
    text("other","Rule B · "+b1);
    text("verdict",trial===1?"One trial always matches itself.":trial===2?"Equal readings, both above the fair prediction.":"The two rules now differ.");
    text("mval",many);
    text("eval","10 to the power −"+exp);
    const value=Copies.cost(many,exp);
    text("amount","Approximate radius before the trivial bound · "+value.toPrecision(5));
    text("gain",value>=1?"The bound adds no precision.":"The bound is approximately "+(100*value).toPrecision(4)+" percentage points.");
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
  for(const v of sliders)slider(v);
  const actions={degree2:{d:2},degree7:{d:7},third:{sites:3},hundred:{sites:100},flat:{l0:4,l1:0,l2:0,l3:0,l4:0},long:{l0:0,l1:0,l2:0,l3:1,l4:0},none:{l0:0,l1:0,l2:0,l3:0,l4:0},equal:{trial:2},apart:{trial:3},rough:{many:100,exp:8},small:{many:100,exp:12}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
