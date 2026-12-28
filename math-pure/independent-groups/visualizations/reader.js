"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"row":5,"hidden":4,"mask":1,"chart":1,"cut":4,"length":1000,"order":3,"percent":50};
  const version="ig2";
  const valid=s=>s && s.v===version && (Object.entries(bounds).every(([k,[a,b]])=>Number.isInteger(s[k])&&s[k]>=a&&s[k]<=b));
  let current, committed;
  const bounds={"row":[0,7],"hidden":[1,4],"mask":[1,255],"chart":[0,1],"cut":[1,15],"length":[4,10000],"order":[2,4],"percent":[0,100]};

  function render(state) {
    current=state;
    for(const k of Object.keys(initial)){get(k).value=state[k];text(k+"Val",state[k]);}

 const {mask,chart,row,hidden,cut,length:n,order:k,percent}=state;
 const reorder=[0,4,2,6,1,5,3,7], ans=Answers.row(reorder[row],4);
 text("shown",ans.map((v,j)=>j===hidden-1?"?":v).join("   "));
 text("solved","Missing digit "+ans[hidden-1]+" · completed row "+ans.join(""));
 text("reject","The alternative "+ans.map((v,j)=>j===hidden-1?1-v:v).join("")+" has odd parity and is absent.");
 for(const j of reorder){
   const el=get("coin"+j),on=!!(mask&(1<<j));
   el.setAttribute("aria-pressed",String(on));el.disabled=mask===(1<<j);
   el.querySelector("b").textContent=on?"IN":"OUT";
 }
 const m=chart?7:4,obs=Answers.event(mask,m),s=obs.count;
 text("chance",m+" questions · yes on "+s+" of 8 rows");
 text("bias","Ones by column · "+obs.total.join(", "));
 text("energy","Sum of squared biases · "+obs.energy+" / "+s*s+" ≈ "+(obs.energy/s**2).toFixed(4)+" ≤ "+(8/s-1).toFixed(4));
 text("info","Sum of marginal divergences ≈ "+obs.information.toFixed(4)+" bits");
 text("limit","Upper bound ≈ "+(m*Math.log2(8/s)/3).toFixed(4)+" bits from the log of the eight-row bound.");
 const h=cut/16,w=(1-h)/4;
 text("missed","One miss · "+(16-cut)+"/64");
 text("shared","One group · "+(h+4*w).toFixed(4));
 text("triples","Weighted triples ≈ "+(4*(h+3*w)/3).toFixed(4));
 text("charge","Extra payment · "+cut+"/48");
 const t=Answers.threshold(n),rho=percent/100,v=1/Math.sqrt(k);
 text("allowed",(k*percent*percent<=10000?"Passes":"Fails")+" the angle test · "+k+" × "+rho.toFixed(2)+"² = "+(k*rho*rho).toFixed(4));
 text("threshold","Main threshold ≈ "+t.toFixed(5)+" · reference threshold ≈ "+(t*rho/(1+Math.sqrt(1-rho*rho))).toFixed(5));
 text("optimum","At 1/√"+k+" the price is approximately "+Answers.price(n,v,t).toFixed(6));
 text("actual","Price at your angle ≈ "+Answers.price(n,rho,t).toFixed(6));
 text("endpoint","Endpoint 1/"+n+" ≈ "+(1/n).toFixed(6));const average=(s*obs.information+(s<8?(8-s)*Answers.event(255-mask,m).information:0))/8;
 text("mean","Mean over yes and no ≈ "+average.toFixed(4)+" bits summed over the questions. A two-answer message gives at most 1 bit here.");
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

 for(const i of [0,4,2,6,1,5,3,7]){
   let el=document.createElement('button');el.id="coin"+i;el.type="button";
   el.textContent=Answers.enter(i).join("");el.append(document.createElement("b"));
   el.onclick=()=>update({mask:current.mask^(1<<i)});
   get("selections").append(el);
 }
  const actions={"blank":{"hidden":1},"flip":{"row":3},"missing":{"row":0,"hidden":4},"one":{"mask":1},"four":{"mask":85},"even":{"mask":105},"all":{"mask":255},"half":{"cut":8},"small":{"cut":1},"perfect":{"percent":100},"free":{"percent":0},"critical":{"length":10000,"order":4,"percent":50}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
