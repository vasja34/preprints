"use strict";
(() => {
  const $ = id => document.getElementById(id);
  const range = n => Array.from({length:n},(_,i)=>i);
  const cards=range(8), masks=cards.slice(1);
  const bit=(n,i)=>(n>>i)&1;
  const word=(n,m=1)=>range(3).map(i=>m*bit(n,i)).join("");
  const rows=n=>range(3).map(i=>word(n>>(i*3)));
  const cols=n=>range(3).map(i=>range(3).map(j=>2*bit(n,i+3*j)).join(""));
  const dot=(a,b)=>range(3).reduce((s,i)=>s^(bit(a,i)&bit(b,i)),0);
  const act=(n,x)=>range(3).map(i=>dot(n>>(i*3),x)).join("");
  const double=(n,x)=>act(n,x).replaceAll("1","2");
  const family=gs=>gs.reduce((b,g)=>b.concat(b.map(x=>x^g)),[0]);
  const names=n=>n===-1?"Unavailable":n===0?"None":range(5).filter(i=>bit(n,i)).map(i=>"ABCDE"[i]).join(", ");
  const list=family(strips), left=family(eightA), right=family(eightB);
  const pair=l=>l===7?[3,6]:masks.filter(x=>!dot(l,x)).slice(0,2);
  const repair=(y,l,v)=>range(3).reduce((t,i)=>t^(bit(v,i)?l<<(3*i):0),y);
  const repairs=(y,l)=>cards.filter(v=>list.includes(repair(y,l,v)));
  const text=(k,s)=>$(k).textContent=s;
  const initial=()=>({target:320,mask:7,repair:5,selection:26,eight:7,triple:false});
  let state=initial();
  history.replaceState({experiment:state},"");
  window.addEventListener("popstate",event=>{
    if (event.state && event.state.experiment) {
      state=event.state.experiment;
      draw(false);
    }
  });
  const draw=(save=true)=>{
    if (save) history.pushState({experiment:state},"");
    const {target:y,mask:l,repair:v,selection:n,eight:e,triple}=state;
    for(const id of ["target","mask","repair","eight"]) $(id).value=String(state[id]);
    const z=repair(y,l,v), i=list.indexOf(z), p=pair(l);
    $("matrix").innerHTML=[y,z^y,z].map((m,j)=>"<div>"+["Proposed","Change","Trial"][j]+cols(m).map(x=>"<b>"+x+"</b>").join("")+"</div>").join("");
    const card=p.map(x=>word(x)+" gives "+double(z,x)).join(" and ");
    const different=[1,2,4].find(x=>act(y,x)!==act(z,x));
    const permitted=i===-1?"This trial is outside the allowed list.":(i?"Permitted by "+names(i)+".":"Permitted by the empty choice.");
    const changed=different?" Card "+word(different)+" gets "+double(z,different)+" instead of "+double(y,different)+".":" All three columns agree.";
    text("answer",card+" for both matrices. "+permitted+changed+(repairs(y,l).length?"":" No repair works on this plane."));
    $("solve").disabled=!repairs(y,l).length;
    $("copy").disabled=i<0;
    $("strips").querySelectorAll("button").forEach((b,j)=>b.setAttribute("aria-pressed",String(!!bit(n,j))));
    const a=list[n], ok=p.every(x=>act(y,x)===act(a,x));
    text("built",names(n)+" · Rows "+rows(a).join(", ")+" · Doubled columns "+cols(a).join(", ")+". "+(ok?"Both cards match.":"At least one card fails.")+(a===y?" The triple matches.":" The triple fails."));
    const answers=masks.map(m=>repairs(y,m));
    $("rows").innerHTML=masks.map((m,j)=>{
      const a=answers[j];
      return "<tr>"+[word(m),pair(m).map(x=>word(x)).join(", "),a.length,a.length?names(list.indexOf(repair(y,m,a[0]))):"Impossible"].map(t=>"<td>"+t+"</td>").join("")+"</tr>";
    }).join("");
    text("summary",rows(y).join(" ")+" passes on "+answers.filter(x=>x.length).length+" of 7 planes. "+(list.includes(y)?"It belongs to the list.":"It lies outside the list."));
    const test=triple?[1,2,4]:pair(e);
    const projections=arr=>new Set(arr.map(m=>test.map(x=>act(m,x)).join(" ")));
    const L=projections(left), R=projections(right), common=[...L].filter(x=>R.has(x)).length;
    $("basis").setAttribute("aria-pressed",String(triple));
    text("basis",triple?"Use a pair":"Use all three cards");
    $("eight").disabled=triple;
    text("compare","Cards "+test.map(x=>word(x)).join(", ")+" · "+L.size+" outputs on the first list, "+R.size+" on the second, "+common+" in common. "+(L.size===common && common===R.size?"Both sets agree.":"The sets differ. Only the first list contains 000 000 110."));
  };
  for (const k of ["mask","repair","eight"]) {
    for (const m of (k==="repair"?cards:masks)) $(k).add(new Option(word(m,k==="repair"?2:1),String(m)));
  }
  for (const k of ["target","mask","repair","eight"]) $(k).onchange=()=>{state[k]=Number($(k).value);draw();};
  strips.forEach((s,i)=>{
    const b=document.createElement("button");b.type="button";
    b.textContent="ABCDE"[i]+"\n"+rows(s).join("\n");
    b.onclick=()=>{state.selection^=1<<i;draw();};$("strips").append(b);
  });
  $("solve").onclick=()=>{state.repair=repairs(state.target,state.mask)[0];draw();};
  $("rotate").onclick=()=>{state.mask=state.mask%7+1;draw();};
  $("copy").onclick=()=>{state.selection=list.indexOf(repair(state.target,state.mask,state.repair));draw();};
  $("clear").onclick=()=>{state.selection=0;draw();};
  $("basis").onclick=()=>{state.triple=!state.triple;draw();};
  $("restart").onclick=()=>{state.eight=7;state.triple=false;draw();};
  $("reset").onclick=()=>{state=initial();draw();};
  draw(false);
  document.documentElement.classList.add("ready");
})();
