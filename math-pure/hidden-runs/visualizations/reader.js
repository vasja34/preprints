"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"mask":11,"word":6,"x":1,"y":1,"z":1,"prob":10,"r":3};
  const version="calendar-1";
  const valid=s=>s && s.v===version && (["mask","word","x","y","z","prob","r"].every((k,i)=>Number.isInteger(s[k])&&s[k]>=[0,0,0,0,0,1,3][i]&&s[k]<=[255,7,8,8,8,100,24][i]));
  let current, committed;
  
  function render(state) {
    current=state;
    for(const k of ["word","x","y","z","prob","r"])get(k).value=state[k];
    const [a,b,c]=[2,1,0].map(j=>(state.word>>j)&1);
    text("wordval",""+a+b+c);
    text("block","First two reports · "+b+c+"  and  "+a+c);
    text("linear","Final report in D · "+a+b);
    text("parity","Final report in T · "+(a^b)+c+"   (common bit "+c+")");
    const {d,t,gap,heads,rows}=Dates.analyse(state.mask),f=v=>v.toFixed(7);
    const active=j=>Dates.marked(state.mask,j);
    for(let j=0;j<8;j+=1){
      const k=get("day"+j);k.setAttribute("aria-pressed",String(active(j)));
      k.querySelector("span").textContent=active(j)?"In":"Out";
    }
    let parts="";
    for(let i=0;i<5;i+=1){
      const y=50+i*32;
      parts+='<text x="16" y="'+(y+5)+'">W'+i+'</text><line x1="'+(65+47*i)+'" x2="'+(206+47*i)+'" y1="'+y+'" y2="'+y+'" stroke="'+(heads.includes(i)?"#126f64":"#a1afbf")+'" stroke-width="3"/>';
      for(const j of [i,i+1,i+3]){
        const x=65+j*47;
        parts+='<circle cx="'+x+'" cy="'+y+'" r="10" stroke="#225370" fill="'+(active(j)?(heads.includes(i)?"#126f64":"#315f8b"):"#fff")+'"/>';
      }
    }
    get("strips").innerHTML=parts;
    text("dates",rows.length?rows.join(", "):"Empty");
    text("occurrences",heads.length?"Complete words · "+heads.join(", "):"No complete word. Exact recoding.");
    text("prices","D  "+f(d)+"    ·    T  "+f(t));
    text("gap","Difference "+f(gap));
    text("cap","Count bounds ["+f(heads.length*5/(16*144*9.5))+", "+f(heads.length/16)+"].");
    const w=Dates.water(state.x,state.y,state.z);
    for(const k of ["x","y","z"])text(k+"val",state[k]);
    text("level","Water level "+w.h.toFixed(2));
    text("delta","Local correction "+w.delta.toFixed(2)+" before normalization.");
    text("scaled","Added square cost "+f(w.delta/24)+".");
    const p=state.prob/100, v=Dates.thinning(p), lead=5/8*(636/275-1200/527);
    text("pval",p.toFixed(2));
    text("mean","Expected gap per expected date "+v.toFixed(9));
    text("divided","Divide by p² · "+f(v/p**2));
    text("leading","Eight-date limiting coefficient "+f(lead)+".");
    const u=Dates.runs(state.r);
    text("rval",state.r);text("ledger",u.bits+" independent input bits. "+u.H+" reported bits on a date.");
    text("runD","D  "+f(u.d));text("runT","T  "+f(u.t));text("runGap","Difference "+(u.d-u.t).toFixed(9));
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
  for(const k of ["word","x","y","z","prob","r"])slider(k);
  for(let i=0;i<8;i+=1)get("day"+i).onclick=()=>update({mask:current.mask^(1<<i)});
  const actions={"one":{"word":6},"two":{"word":5},"early":{"mask":7},"moved":{"mask":11},"reversed":{"mask":13},"overlap":{"mask":31},"empty":{"mask":0},"all":{"mask":255},"balanced":{"x":1,"y":1,"z":1},"heavy":{"x":5,"y":1,"z":1},"missing":{"x":5,"y":1,"z":0},"low":{"prob":1},"mid":{"prob":20},"full":{"prob":100},"small":{"r":3},"large":{"r":12}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
