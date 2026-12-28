"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"corners":[514,576,576,648,576,648,648,729],"mask":7,"pay":100,"mu":0.99,"power":100,"halves":4};
  const version="box-one";
  const valid=s=>s && s.v===version && (Array.isArray(s.corners)&&s.corners.length===8&&s.corners.every(n=>Number.isInteger(n)&&0<=n&&n<=4096)&&
    Number.isInteger(s.mask)&&s.mask>=0&&s.mask<=7&&s.pay>=0&&s.pay<=100&&s.mu>=.98&&s.mu<1&&s.power>=55&&s.power<=200&&s.halves>=1&&s.halves<=16);
  let current, committed;
  const fmt=x=>String(+x.toPrecision(6)).replace("-","−");
  const renderCorners=arr=>{
    let plus=0,minus=0;
    arr.forEach((n,i)=>{
      const add=[1,2,4,7].includes(i);
      if(add)plus+=n;else minus+=n;
      text("n"+i,(add?"+":"−")+n);
      get("v"+i).value=n;
    });
    const net=plus-minus;
    text("positive","Add "+plus);text("negative","Subtract "+minus);
    const verdict=net<0?"Impossible for a probability law.":net===0?"This box is empty. Check the others.":"This box passes. Check the others.";
    text("answer",plus+" − "+minus+" = "+fmt(net)+". "+verdict);
    text("handtext","Mass "+fmt(net)+"/4096. "+verdict);
    text("drawing-desc","Four positive corners total "+plus+". Four negative corners total "+minus+". "+verdict);
    for (const id of ["example","patch","flat"])get(id).setAttribute("aria-pressed",String(actions[id].corners.every((n,i)=>n===arr[i])));
  };
  function render(state) {
    current=state;
    const {mask,corners,pay,mu,power,halves}=state;
    renderCorners(corners);
    const inside=[4,2,1].map((bit,i)=>get("xyz"[i]).checked=!!(mask&bit));
    const k=inside.filter(Boolean).length;
    const capacity=8>>k;
    text("placement",k+" interior "+(k===1?"axis":"axes")+" · "+(1<<k)+" free "+(k===0?"corner":"corners"));
    text("price","Best change "+capacity+"/32768");
    get("pay").value=pay;text("payv",pay+"%");
    const part=pay/100;
    text("cells","HHH now "+fmt(part-1)+". LHH now "+fmt(4-part*(inside[0]?0.5:1))+". Units of 1/4096.");
    text("done",(part===1?"The cell is filled.":"A negative mass remains.")+" Every pair is unchanged.");
    text("spent","Largest change "+fmt(part*capacity)+(part*capacity===1?" unit":" units")+" of 1/32768.");
    get("retain").value=Math.round(mu*1e6);
    text("lambda",mu===1023/1024?"1023/1024":String(mu));
    const [m,b]=maximum(mu), diff=1-b*b*b/2048;
    text("maxb","Near m = "+fmt(m)+", b ≈ "+fmt(b)+". The smallest density ratio is about "+fmt(diff)+".");
    text("sign",Math.abs(diff)<0.00001?"Too close to decide by this calculation.":diff>0?"Positive throughout. The model passes.":"Negative near this centre. The model fails.");
    get("power").value=power;get("halves").value=halves;
    text("aval",power/100);text("hval",halves);
    const width=2**(halves*power/100);
    text("distance","At λ = 1/"+2**halves+" the two scales are "+fmt(width)+" and "+fmt(2**(halves/2))+".");
    text("accuracy","Leading value of log error "+fmt(-1.5*width*width)+".");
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
  for(let i=0;i<8;i++)get("v"+i).onchange=event=>{
    const n=event.target.valueAsNumber;
    if(!Number.isInteger(n)||n<0||n>4096){
      event.target.value=current.corners[i];
      text("handtext","Entry rejected. Choose an integer from 0 to 4096. The previous readings are unchanged.");
      return;
    }
    const values=current.corners.slice();values[i]=n;update({corners:values});
  };
  for(const id of "xyz")get(id).onchange=()=>update({mask:[..."xyz"].reduce((s,c)=>s*2+Number(get(c).checked),0)});
  for(const key of ["pay","power","halves"])slider(key);
  get("retain").oninput=e=>update({mu:e.target.valueAsNumber/1e6},false);
  get("retain").onchange=e=>update({mu:e.target.valueAsNumber/1e6});
  const actions={example:{corners:initial.corners},patch:{corners:[514,576,576,648,576,648,648,730]},
    flat:{corners:[512,576,576,648,576,648,648,729]},easy:{mu:.99},difficult:{mu:1023/1024},critical:{mu:.99672049752}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
