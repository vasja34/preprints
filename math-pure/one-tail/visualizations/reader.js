"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"d":30,"field":7,"repair":0,"m":28,"p":3,"n":4};
  const version="one-tail-1";
  const valid=s=>s && s.v===version && ([s.d,s.m,s.p,s.n].every(Number.isInteger) && s.d>=0&&s.d<=44 && [0,7].includes(s.field) && [0,1,2].includes(s.repair) && s.m>=1 && s.m<=100 && s.p>=0 && s.p<=6 && s.n>=4 && s.n<=32 && s.n%4===0);
  let current, committed;
  
  function render(state) {
    current=state;
    const {d,field,repair,m,p,n}=state;
    const row=angleTable(d), raw=field?row[13]:row[12], base=field?990:1080;
    get("rotation").value=d; text("degrees",d+"°");
    [...get("bar").children].forEach((el,i)=>{
      const x=row[1+i*2]+row[2+i*2];el.style.flex=x;el.textContent=x;
    });
    text("overlap","Both pass in "+row[9]+" of 720.");
    text("sum","At least one passes in "+row[10]+" of 720.");
    text("twice","Repeated test · 360 + "+row[6]+" = "+row[11]+" cases.");
    text("ledger","Directed loss "+d+"/360. Entropy budget used "+(Math.sin(d*Math.PI/180)**2).toFixed(6)+".");
    text("output",(field?"Modulo seven":"Rationals")+" · total "+raw+" against "+base+" for separate inputs.");
    text("residual","Per output coordinate the difference is "+(raw-base)+"/2160.");
    const a=3-Number(repair===1),b=2-Number(repair===2);
    text("classes","Left counts are "+a+" and "+b+". Total "+(a+b)+" of 8.");
    text("verdict",["The left side has one extra word.","Both groups are fair. The label is independent of the group.","Overall balance hides dependence on the group."][repair]);
    const calc=gridTest(m);
    get("mesh").value=m; get("power").value=p; get("word").value=n;
    text("size",m);text("occ",10**p); text("words",n);
    text("cost","Rounding "+calc.a.toFixed(5)+". Charge for "+m*m+" cells "+calc.b.toFixed(5)+".");
    text("bound","Error per output at most "+calc.bound.toFixed(6)+" (rounded, capped at one).");
    const t=scaleFor(n);
    text("threshold","Sufficient level "+t.t.toFixed(3)+". Use integer "+t.level+".");
    text("precision","At this integer the independent prediction is below 10 to the power −"+t.exponent+".");
    for(const [id,on] of Object.entries({rational:!field,seven:field===7,none:!repair,right:repair===1,wrong:repair===2,zero:d===0,thirty:d===30}))
       get(id).setAttribute("aria-pressed",String(on));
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
  slider("rotation","d");slider("mesh","m");slider("power","p");slider("word","n");
  const actions={zero:{d:0},thirty:{d:30},rational:{field:0},seven:{field:7},none:{repair:0},right:{repair:1},wrong:{repair:2},best:{m:leastGrid()}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
