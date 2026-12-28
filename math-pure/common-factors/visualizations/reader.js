"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"j":8,"mask":2048,"probe":40,"power":8};
  const version="grid9";
  const valid=s=>s && s.v===version && ([s.j,s.mask,s.probe,s.power].every(Number.isInteger) && s.j>0 && s.j<16 && s.mask>=0 && s.mask<32768 && s.probe>=0 && s.probe<=64 && s.power>=1 && s.power<=12);
  let current, committed;
  
  function render(state) {
    current=state;
    const {j,mask,probe,power}=state;
    const x=commonGrid(j,mask,probe,power);
    for(const [k,v] of [["start",j],["where",probe],["power",power]])get(k).value=v;
    for(let k=2;k<=15;k++){
      get("cut"+k).hidden=k<=j;
      get("cut"+k).setAttribute("aria-pressed",String(x.cuts.includes(k)));
    }
    const stack=get("stack");
    stack.replaceChildren();
    for(const item of [j,...x.widths]){
      const b=document.createElement("span");b.style.flexGrow=String(item);
      b.textContent=String(item);stack.append(b);
    }
    text("mass",j+"/16");
    text("sizes","Upper widths in sixteenths · "+x.widths.join(", ")+" · "+x.col+" columns suffice");
    text("units","Cubic charge "+x.cubes+" · uniform error ≤ "+simple(Math.max(...x.widths),16));
    text("cov","Covariance ≥ "+simple(x.floor,49152)+" · ceiling "+simple(x.upper,49152));
    const beat=x.floor/49152>x.cap+1e-13;
    text("verdict",(j===8?"Ordinary ceiling 1/16. ":"Ordinary upper bound ≈ "+x.cap.toFixed(7)+". ")+(beat?"This guarantee beats it.":"The guarantee is inconclusive."));
    text("probe",simple(probe,64));
    text("window",x.gap===0?"Shared line at "+simple(probe,64):"Between "+simple(x.lo,16)+" and "+simple(x.hi,16));
    text("strict",x.gap===0?"One-sided mismatch is zero.":"One-sided mismatch "+(x.inside?"= ":"≥ ")+simple(x.gap,x.scale));
    text("paid","Exact line set · "+x.forced+" columns suffice");
    text("bits","Shared label · "+x.entropy.toFixed(5)+" bits");
    text("list","Bin masses in sixteenths · "+[j,...x.widths].join(", "));
    text("copies",x.q.toLocaleString("en-US"));
    text("cost","Width "+x.col+" · upper bound on lost rank ≈ "+x.loss.toFixed(6));
    text("reason","Required gain ≥ "+(Math.floor(x.left*1e6)/1e6).toFixed(6)+" · available at most 0.125. "+(x.left>0.125?"Contradiction.":"This test is inconclusive."));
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
  for(let k=2;k<=15;k++){
  const item=document.createElement("button");
  item.id="cut"+k;item.type="button";item.textContent=k+"/16";
  item.onclick=()=>update({mask:current.mask^(1<<(k-1))});
  get("cuts").append(item);
}
slider("start","j");slider("where","probe");slider("power");
  const actions={one:{j:8,mask:0}, two:{j:8,mask:2048},unequal:{j:8,mask:8192},fine:{j:8,mask:32512},middle:{j:8,mask:2048,probe:40},boundary:{j:8,mask:2048,probe:48}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
