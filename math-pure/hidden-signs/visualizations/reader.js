"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"odd":1,"bits":0,"ticket":0,"link":0,"marks":448,"goal":1,"width":8};
  const version="signs-1";
  const valid=s=>s && s.v===version && (["odd","bits","ticket","link","marks","goal","width"].every((k,i)=>Number.isInteger(s[k]) && s[k]>=(i===6?2:0) && s[k]<=[1,15,47,3,511,5,46][i]));
  let current, committed;
  
  function render(state) {
    current=state;
    
    const {odd,bits,ticket,link,marks,goal,width}=state;
    const a=Network.trial(bits,odd);
    for(const k of ["ticket","link","width","goal"])get(k).value=state[k];
    ["D","A","B","C"].forEach((x,i)=>{
       const b=get("flip"+x); b.textContent=x+"  "+(a.h[i]?"−":"+");
       b.classList.toggle("neg",Boolean(a.h[i]));
       b.setAttribute("aria-pressed",String(Boolean(a.h[i])));
    });
    get("oddOn").setAttribute("aria-pressed",String(Boolean(odd)));
    get("oddOff").setAttribute("aria-pressed",String(!odd));
    text("demands","DA "+(odd?"−":"+")+" · AB + · BC + · CD +");
    text("miss",a.mismatched.length?a.mismatched.length+" failed · "+a.mismatched.join(", "):"All links satisfied");
    text("cost",odd?"Best randomized repair · TV 1/4 · Thresholds 1/128":"Both optimum errors are zero.");
    const bag=Network.draws(odd), d=bag[ticket];
    text("ticketN",(ticket+1)+" of 48");text("linkname",Network.labels[link]);text("columns","Colours in order D A B C");
    d.rows.forEach((r,j)=>text("row"+(j+1),"Row "+(j+1)+" · "+r.join("  ")));
    text("mask",Network.labels[link]+"  "+d.q[link]+" · "+(Number(d.q[link][0])^Number(d.q[link][1])^Number(d.q[link][2])?"odd":"even"));
    const totals=Array(8).fill(0);
    for(const row of bag)totals[parseInt(row.q[link],2)]+=1;
    text("freq","Across 48 draws · "+totals.map((v,i)=>v?Network.words(i,3)+" × "+v:"").filter(Boolean).join(" · "));
    const b=Network.board(marks);
    b.marks.forEach((m,i)=>{
      const button=get("cell"+i);button.textContent=m>0?"+":"−";button.classList.toggle("neg",m<0);
      const v=document.createElement("span");v.textContent=b.paths[i].sum;button.append(v);
      button.setAttribute("aria-label","Row "+(Math.floor(i/3)+1)+", column "+(1+i%3)+", "+(m<0?"negative":"positive")+", sum "+b.paths[i].sum);
      button.setAttribute("aria-pressed",String(m<0));
    });
    const c=b.paths[4];text("centre","Centre · Horizontal "+c.h+" minus vertical "+c.v+" gives "+c.sum);
    text("respond","Best response by row · "+[0,3,6].map(j=>b.paths.slice(j,j+3).map(x=>x.sum<0?"−":x.sum>0?"+":"±").join(" ")).join(" / ")+" · ± means either sign.");
    text("bias","Same signs "+b.same+"/36 · Best reply "+b.reply+"/36");
    text("energy","Sum of squared totals "+b.energy+" of 72");
    const limits=Network.bounds(width), t=Network.interval(goal), digits=8;
    text("want",+(0.5-t.e).toFixed(6));text("widthN",width);
    text("answer",t.lo===t.hi?"Exact minimum · "+t.lo+" rows":"Possible minima · "+t.lo+" or "+t.hi+" rows");
    text("gapB","Lower bound ≈ "+limits.lower.toFixed(digits)+" · allowance "+t.e);
    text("gapU","Board gap ≈ "+limits.upper.toFixed(digits));
    text("result",limits.lower>t.e?"Excluded by the inverse bound.":limits.upper<t.e?"Sufficient with room to remove short cycles.":"Open between these two tests.");
    text("selector","Board selector · "+(2**(width-1)).toLocaleString("en-US")+" states");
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
  ["ticket","link","width","goal"].forEach(k=>slider(k));
["D","A","B","C"].forEach((x,i)=>get("flip"+x).onclick=()=>update({bits:current.bits^(1<<i)}));
for(let i=0;i<9;i+=1)get("cell"+i).onclick=()=>update({marks:current.marks^(1<<i)});
get("reverseRows").onclick=()=>update({ticket:current.ticket^1});
  const actions={oddOn:{odd:1},oddOff:{odd:0},startDraw:{ticket:0},endDraw:{ticket:47},marks:{marks:448},vertical:{marks:292},clearMarks:{marks:0},checker:{marks:170},easy:{goal:1,width:7},tight:{goal:2,width:13},hard:{goal:3,width:22},more:{goal:5,width:46}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
