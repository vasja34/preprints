"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"choices":3,"scale":16,"block":5,"unit":5,"power":5,"large":3,"degree":16,"edges":2,"secret":2,"asked":[],"shares":["1/3","1/3","1/3"]};
  const version="width2";
  const valid=s=>s && s.v===version && (Object.entries(bounds).every(([k,[a,b]])=>Number.isInteger(s[k])&&s[k]>=a&&s[k]<=b) && Number.isInteger(s.secret)&&s.secret>=0&&s.secret<s.choices&&Array.isArray(s.shares)&&s.shares.length===s.choices&&s.shares.every(t=>typeof t==="string"&&t.length<=48)&&Array.isArray(s.asked)&&s.asked.length<s.choices&&new Set(s.asked).size===s.asked.length&&s.asked.every((i,j)=>Number.isInteger(i)&&i>=0&&i<s.choices&&(i!==s.secret||j===s.asked.length-1)));
  let current, committed;
  const bounds={"choices":[2,12],"scale":[8,64],"block":[1,32],"unit":[1,8],"power":[1,32],"large":[0,12],"degree":[16,31],"edges":[0,2]};

  function render(state) {
    current=state;
    for(const k of Object.keys(bounds)){get(k).value=state[k];text(k+"Val",state[k]);}
const {choices,scale,block,unit,power,large,degree,edges}=state;
const F=Prices.frac;
text("budget",choices+" boxes × 1/2 = "+F(choices,2)+" units. "+(choices===2?"One unit suffices.":"There is only one unit."));
text("best","Equal shares "+F(1,choices)+". Worst error "+F(choices-1,choices)+" for a law, versus 1/2 for separate predictions.");
const x=Prices.scan(scale,block,unit,power);
text("bought","Purchased powers "+x.xs.join(", ")+". Total width "+x.price+". "+x.why);
text("gapvalue","Step "+power+(x.here.asked?" was measured.":" was skipped.")+" Its actual loss is "+x.here.raw+", the completion gives "+x.here.guess+".");
text("gaperr","Normalized error "+x.here.err+". Maximum "+x.worst+(x.where?" at step "+x.where:" over the entire curve")+". Allowed 1/"+scale+".");
const end=x.curve.at(-1).x;
const point=(p,k)=>[20+380*p.x/end,159-140*p[k]].join(",");
for(const k of ["truth","est"])get("line"+k).setAttribute("points",x.curve.map(p=>point(p,k)).join(" "));
get("paidKnots").replaceChildren(...x.curve.filter(p=>p.asked).map(p=>{
const c=document.createElementNS("http://www.w3.org/2000/svg","circle");c.setAttribute("cx",20+380*p.x/end);c.setAttribute("cy",159-140*p.truth);c.setAttribute("r","4");c.setAttribute("fill","#0c394d");return c;}));
get("pointer").setAttribute("x",18+380*power/end);
text("lastTick",end);
const g=Prices.grid(16),base=g.reduce((a,b)=>a+b),m=Prices.premium(large,degree);
text("firstbuy","Small factor, fixed plan "+g.join(", ")+". Width "+base+".");
text("spend","Each omitted factor needs "+m.q+". Omitting all would use "+m.all+". Omit "+m.skip+", buy "+(large-m.skip)+".");
text("premium","Separate "+base+" · Consistent "+(base+m.extra)+" · Extra "+m.extra);
const z=Prices.rank(edges);
text("links",z.edge+". The graph has "+z.components+(z.components===1?" component.":" components."));
text("force","Rank 3 − "+z.components+" = "+z.rank+". Normalized rank "+F(z.rank,3)+".");
get("charged").textContent=degree===16&&large===3?"A third demand does not fit.":"Check whether the demands fit.";

const alive=BoxGame.survivors(state), left=alive.length, result=BoxGame.score(state);
for(let i=0;i<12;i+=1){
  get("box"+i).hidden=get("secret").options[i].hidden=i>=choices;
  if(i>=choices)continue;
  const field=get("share"+i);
  if(field.value!==state.shares[i])field.value=state.shares[i];
  get("ask"+i).disabled=left===1||state.asked.includes(i);
  text("reply"+i,state.asked.includes(i)?"Rank "+Number(state.secret!==i):alive.includes(i)?(left===1?"Forced":"Possible"):"Excluded");
}
get("secret").value=String(state.secret);
text("transcript","Spent width "+state.asked.length+". Possible boxes "+alive.join(", ")+".");
text("totalShare",result.note);
text("myRisk",result.error);
text("bestNow","Best law error "+F(left-1,left)+". Best separate error "+(left===1?"0":"1/2")+".");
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
  Object.keys(bounds).filter(k=>k!=="choices").forEach(k=>slider(k));
get("choices").oninput=e=>update(BoxGame.fresh(e.target.valueAsNumber),false);
get("choices").onchange=e=>update(BoxGame.fresh(e.target.valueAsNumber));
get("secret").onchange=e=>update({secret:Number(e.target.value),asked:[]});
get("halves").onclick=()=>update({shares:current.shares.map(()=>"1/2")});
get("shareBest").onclick=()=>update({shares:BoxGame.split(current)});
get("wipe").onclick=()=>update({asked:[]});
for(let i=0;i<12;i+=1){
  const edit=(e,save)=>update({shares:current.shares.map((v,j)=>j===i?e.target.value:v)},save);
  get("share"+i).oninput=e=>edit(e,false);
  get("share"+i).onchange=e=>edit(e,true);
  get("ask"+i).onclick=()=>{if(!current.asked.includes(i)&&BoxGame.survivors(current).length>1)update({asked:[...current.asked,i]});};
}
  const actions={"two":{"choices":2,"secret":1,"asked":[],"shares":["1/2","1/2"]},"three":{"choices":3,"secret":2,"asked":[],"shares":["1/3","1/3","1/3"]},"sample":{"scale":16,"block":5,"unit":5,"power":5},"flat":{"scale":16,"block":16,"unit":8,"power":16},"longer":{"scale":16,"block":6,"unit":5,"power":5},"free":{"large":2,"degree":16},"third":{"large":3,"degree":16},"cheap":{"large":3,"degree":24},"connected":{"edges":2},"isolated":{"edges":1},"ones":{"edges":0}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
