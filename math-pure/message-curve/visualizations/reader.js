"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"w1":2,"w2":2,"w3":4,"w4":2,"budget":2,"gap":7,"fix":0,"x":2,"y":2};
  const version="message-curve-1";
  const valid=s=>s && s.v===version && (["w1","w2","w3","w4"].every(k=>Number.isInteger(s[k])&&s[k]>=0&&s[k]<=4)&&
    [s.budget,s.gap,s.fix,s.x,s.y].every(Number.isInteger)&&s.budget>=0&&s.budget<=8&&s.gap>=0&&s.gap<=12&&
    s.fix>=0&&s.fix<=1&&s.x>=1&&s.x<=6&&s.y>=1&&s.y<=6);
  let current, committed;
  
  function render(state) {
    current=state;
    const {w1,w2,w3,w4,budget,gap,fix,x,y}=state;
    for(const id of ["w1","w2","w3","w4","budget","gap","x","y"])get(id).value=state[id];
    for(const id of ["w1","w2","w3","w4","x","y"])text(id+"val",state[id]);
    const w=[w1,w2,w3,w4];
    const lists=[false,true].map(b=>privateCurve(b,w));
    const top=Math.max(1,lists[0].curve[4]);
    const units=budget===2?" bit":" bits";
    text("bill",budget/2+units);
    text("price","At "+budget/2+units+", A earns "+reward(lists[0],budget)+" and B earns "+reward(lists[1],budget)+".");
    for(const [i,p] of lists.entries()){
      const letter="AB"[i];
      text("loads"+letter,letter+" · "+p.loads.join(" · ")+" in bit order");
      text("slopes"+letter,letter+" · "+p.slopes.join(" → ")+" in order of disclosure");
      get("curve"+letter).setAttribute("points",p.curve.map((y,x)=>(24+x*90)+","+(170-143*y/top)).join(" "));
      const row=scanProbe(p,gap);
      text("values"+letter,letter+" · "+row.es.join("  /  "));
      text("count"+letter,letter+" has "+row.n+" above "+(gap+0.5)+".");
    }
    text("plot-caption","The curves end at "+lists[0].curve[4]+". Solid for A, dashed for B.");
    get("budgetLine").setAttribute("x1",24+45*budget);
    get("budgetLine").setAttribute("x2",24+45*budget);
    text("old","Squared sums · A = "+lists[0].e+" and B = "+lists[1].e);
    text("interval",gap+" to "+(gap+1));
    text("arguments","Read the three energies at "+[1,2,3].map(j=>gap+j/4).join(", ")+".");
    for(const [j,id] of ["weights","thresholds"].entries())get(id).setAttribute("aria-pressed",String(j===fix));
    const c=commonContact(fix);
    text("basis",fix?"Keep all six thresholds · Change B’s weights":"Keep the weights · Allow the thresholds to move");
    text("inputs","B’s weights including the combined new weight are "+(fix?"(16, 16, 23, 7, 35) / 6.":"(2, 2, 4, 2, 6)."));
    text("receipts","B pays "+c.paid.join(", ")+".");
    text("compare",fix?"Exponents at this cut · A = 250, B = "+c.value+". The B event is rarer on the exponential scale.":"Energies at these weights · A = 250, B = "+c.value+". These belong to different cuts.");
    const v=diamondRate(x,y);
    text("marks","Two heights of "+v.k+" and a third of "+v.z+".");
    text("nonrate","Joint exponent "+v.total+" · Product prediction "+v.prod+".");
    text("active",v.note);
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
  for(const id of ["w1","w2","w3","w4","budget","gap","x","y"])slider(id);
  const actions={start:{w1:2,w2:2,w3:4,w4:2,budget:2,gap:7},same:{w1:1,w2:1,w3:1,w4:1,budget:2,gap:2},last:{w1:0,w2:0,w3:0,w4:4,budget:2,gap:3},at5:{gap:5},at7:{gap:7},weights:{fix:0},thresholds:{fix:1},symmetric:{x:2,y:2},expensive:{x:2,y:5}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
