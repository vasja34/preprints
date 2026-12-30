"use strict";
(() => {
  const el = id => document.getElementById(id);
  const say = (id,s) => {el(id).textContent=s};
  const indices = n => Array.from({length:n},(_,i)=>i);
  const letters="TCAG", ids=Object.keys(bioTables).map(Number);
  const reps=ids.filter(i=>i!==11&&i!==28);
  const gaps="CE CK CM CQ DM DW EF FK FQ HM HW IW MY NW".split(" ");
  const initial={guess:0,closed:[],goal:"promise",maskText:"1 2 4 16 20 48",source:"1",mask:"1",address:"8",moves:[],code:"1",prefix:"TG",record:"0011",site:"2"};
  let s=history.state?.comparisons || initial;
  const word=i=>letters[i>>4]+letters[(i>>2)&3]+letters[i&3];
  const unique=a=>[...new Set(a)];
  function census(edges) {
    if(!edges.length)return [1];
    const [[a,b],...rest]=edges;
    const out=census(rest);
    census(rest.filter(e=>!e.includes(a)&&!e.includes(b))).forEach((v,i)=>{out[i+1]=(out[i+1]||0)+v});
    return out;
  }
  function local(){
    const cross=s.closed.includes("CE"), fail=cross&&s.guess===1;
    say("cross",cross?"Hide inequality":"Add inequality");
    for(const [k,i] of [["one",1],["two",2]])el(k).setAttribute("aria-pressed",String(i===s.guess));
    say("answer",(fail?"One group fails. ":s.guess?"Your grouping fits. ":"")+
      (cross?"TGC and GAA differ. Only two groups survive here.":"Both one group and two groups fit the local replies."));
    const open=gaps.filter(e=>!s.closed.includes(e));
    for(const btn of el("gapButtons").children)btn.setAttribute("aria-pressed",String(!open.includes(btn.textContent)));
    say("gapsLeft","Open gaps · "+(open.join(" ")||"none"));
    const h=census(open);
    el("counts").replaceChildren(...indices(5).map(i=>{
      const div=document.createElement("div"),text=document.createElement("span"),meter=document.createElement("meter"),value=document.createElement("strong");
      text.textContent=i+(i===1?" merger":" mergers");
      value.textContent=h[i]||0;
      meter.max=114;meter.value=h[i]||0;meter.setAttribute("aria-label",text.textContent);
      div.append(text,meter,value);return div;
    }));
    const n=h.reduce((a,b)=>a+b);
    const size=letter=>[...bioTables[1]].filter(x=>x===letter).length;
    const unknown=open.reduce((sum,[a,b])=>sum+size(a)*size(b),0);
    say("pairCount",(2016-unknown)+" of 2016 pairs settled · "+unknown+" undecided");
    say("total",n+(n===1?" partition":" partitions")+" · "+s.closed.length+" extra comparison"+(s.closed.length===1?"":"s")+" · "+open.length+" gaps left");
  }
  function fixed(){
    const groups=lists[s.goal],tokens=s.maskText.trim().split(/[\s,]+/).filter(Boolean);
    say("submitted",el("goal").selectedOptions[0].text+" · masks "+(s.maskText.trim()||"none"));
    say("obligations",groups.map(g=>"["+g.join(" ")+"]").join(" "));
    if(tokens.some(t=>!/^\d+$/.test(t)||+t<1||+t>63)){
      say("covered","Enter whole masks from 1 to 63 separated by spaces or commas.");return;
    }
    const choice=unique(tokens.map(Number)), rest=groups.filter(g=>!g.some(x=>choice.includes(x)));
    say("covered",choice.length+" distinct rows · "+(groups.length-rest.length)+" of "+groups.length+
      " lists covered. "+(rest.length?"First miss ["+rest[0].join(" ")+"]":choice.length===groups.length?"Minimum reached.":"Complete, with extra rows."));
  }
  const pairs=m=>indices(64).filter(x=>x<(x^m));
  const row=(id,m)=>pairs(m).map(x=>Number(bioTables[id][x]===bioTables[id][x^m])).join("");
  function run(){
    let live=reps;
    const steps=s.moves.map(m=>{
      const r=row(s.source,m);
      live=live.filter(i=>row(i,m)===r);
      const line=document.createElement("li");
      line.textContent="Mask "+m+" → "+live.join(", ");
      return line;
    });
    el("history").replaceChildren(...steps);
    const next=strategy[live.join(" ")];
    el("advice").disabled=!next;
    el("read").disabled=live.length===1||s.moves.includes(+s.mask);
    el("advice").onclick=()=>change({moves:[...s.moves,next],mask:String(next)});
    const last=s.moves.at(-1);
    say("round",s.moves.length+(s.moves.length===1?" row paid · ":" rows paid · ")+live.length+" left. "+
      (live.length===1?"Identified representative "+live[0]+".":next?"Strategy suggests mask "+next+".":"Choose another mask by hand.")+
      (live.length>1&&s.moves.includes(+s.mask)?" Selected mask "+s.mask+" has already been read.":""));
    say("survive","Source "+s.source+" · surviving IDs "+live.join(", "));
    const r=last&&row(s.source,last);
    say("bits",r?"Last paid mask "+last+" · "+r.match(/.{8}/g).join(" ")+" · "+r.replaceAll("0","").length+" agreements":"Read a row to reveal its 32 indexed marks.");
    const j=+s.address-1,x=last&&pairs(last)[j];
    say("pair",last?"Mark "+(j+1)+" · "+word(x)+(r[j]==="1"?" = ":" ≠ ")+word(x^last)+" in output.":"No marks observed yet.");
    const m=+s.mask, hard=[1,4,6,10,25],single=hard.filter(i=>hard.filter(k=>row(k,m)===row(i,m)).length===1);
    say("hardFive","Five witnesses on selected mask "+m+" · "+(single.length?"only ID "+single[0]+" differs from the majority.":"all five agree."));
  }
  function partner(){
    const input=unique(s.prefix.toUpperCase().split(/[\s,]+/).filter(Boolean));
    const body=el("matrix").tBodies[0];body.replaceChildren();
    say("directed","");
    if(!input.length||input.some(t=>!/^[TCAG]{2}$/.test(t))){
      say("profile","Enter two-letter DNA prefixes such as TT AT.");return;
    }
    const q=bioTables[s.code];
    const lines=input.map(t=>{
      const j=letters.indexOf(t[0])*16+letters.indexOf(t[1])*4;
      const a=q.slice(j,j+4),tr=body.insertRow();
      for(const v of [t,...a])tr.insertCell().textContent=v;
      return a;
    });
    const raw=indices(4).map(i=>lines.map(w=>w[i]).join(""));
    const directed=raw.map((v,i)=>"("+v+", "+raw[i^2]+")");
    say("profile","Entry "+s.code+" · "+input.join(" ")+" · "+unique(raw).length+" raw types → "+unique(directed).length+" paired types");
    say("directed",directed.map((v,i)=>letters[i]+" → "+v).join("\n"));
  }
  function loss(){
    const bins=new Map();
    for(const i of indices(64)){
      const w=word(i),key=[...w].map((x,j)=>+s.site===j||+s.site===3?s.record[letters.indexOf(x)]:x).join("");
      if(!bins.has(key))bins.set(key,[]);
      bins.get(key).push(i);
    }
    const bad=[];let errors=0;
    for(const [k,v] of bins){
      const labels=v.map(i=>bioTables[1][i]);
      const wrong=v.length-Math.max(...labels.map(a=>labels.filter(b=>a===b).length));
      errors+=wrong;
      if(wrong)bad.push(k+" groups "+v.map((i,j)=>word(i)+" ("+labels[j]+")").join(", ")+" · "+wrong+" wrong.");
    }
    say("errors","Entry 1 · "+s.record+" · "+el("site").selectedOptions[0].text+" · "+errors+" errors in 64 addresses");
    say("conflict",bad.length?"First conflicting record "+bad[0]+" Conflicting records in all · "+bad.length:"Every visible record fixes one output.");
  }
  const fields=["goal","maskText","source","mask","address","code","prefix","record","site"];
  function change(patch,replay=false){
    s={...s,...patch};
    for(const k of fields)el(k).value=s[k];
    local();fixed();run();partner();loss();
    history[replay?"replaceState":"pushState"]({comparisons:s},"");
  }
  for(const [key,options] of [["source",ids],["mask",indices(63).map(i=>i+1)],["address",indices(32).map(i=>i+1)],["code",ids]]){
    for(const v of options)el(key).add(new Option(String(v),String(v)));
  }
  const closeGap=e=>change({closed:s.closed.includes(e)?s.closed.filter(v=>v!==e):[...s.closed,e]});
  for(const e of gaps){
    const b=document.createElement("button");b.textContent=e;b.onclick=()=>closeGap(e);el("gapButtons").append(b);
  }
  for(const k of ["source","goal","address","mask","code","site","record"])el(k).onchange=()=>change({[k]:el(k).value,...(k==="source"?{moves:[]}:{}),maskText:el("maskText").value,prefix:el("prefix").value});
  const act=(key,fn)=>{el(key).onclick=fn};
  act("one",()=>change({guess:1}));act("two",()=>change({guess:2}));act("cross",()=>closeGap("CE"));
  act("noGap",()=>change({closed:gaps}));act("allGap",()=>change({closed:[]}));
  act("least",()=>change({maskText:lists[s.goal].map(a=>a[0]).join(" ")}));
  act("testSet",()=>change({maskText:el("maskText").value}));
  act("read",()=>change({moves:[...s.moves,+s.mask]}));act("restart",()=>change({moves:[]}));
  act("apply",()=>change({prefix:el("prefix").value}));act("double",()=>change({code:"4",prefix:"TT AT"}));
  for(const [key,b] of [["prefix","apply"],["maskText","testSet"]])el(key).onkeydown=e=>{if(e.key==="Enter"){e.preventDefault();el(b).click()}};
  document.querySelector(".reset").onclick=()=>change(initial);
  window.addEventListener("popstate",e=>change(e.state?.comparisons||s,true));
  window.addEventListener("hashchange",()=>change(history.state?.comparisons||s,true));
  change(s,true);
  const toggle=document.querySelector(".rail .labels");
  toggle.title=toggle.getAttribute("aria-label");toggle.removeAttribute("aria-label");
  document.documentElement.classList.add("ready");
})();
