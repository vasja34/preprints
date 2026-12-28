"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"edges":19,"budget":6,"t1":2,"t2":2,"t3":2,"t4":2,"dial":7,"n":8,"h":3,"k":2,"share":8};
  const version="dimension-tables-1";
  const valid=s=>s && s.v===version && (inside(s.edges,0,63)&&inside(s.budget,0,12)&&[s.t1,s.t2,s.t3,s.t4].every(z=>inside(z,0,6))&&inside(s.dial,0,19)&&inside(s.n,4,32)&&inside(s.h,2,s.n-2)&&inside(s.k,1,s.n)&&inside(s.share,0,12));
  let current, committed;
    const inside=(x,a,b)=>Number.isInteger(x)&&x>=a&&x<=b;
  const number=(x,digits=4)=>Number.isInteger(x)?String(x):x.toFixed(digits);
  const range=(id,x,label,high)=>{
    const e=get(id);
    if(high!==undefined)e.max=high;
    e.value=x;
    e.setAttribute("aria-valuetext",String(label));
    e.setAttribute("aria-describedby",id+"Read");
    text(id+"Read",label);
  };
  function putRows(id, entries){
    const out=document.createDocumentFragment();
    for(const values of entries){
      const tr=document.createElement("tr");
      values.forEach((value,j)=>{
        const cell=document.createElement(j?"td":"th");
        if(!j) cell.scope="row";
        cell.textContent=String(value);
        tr.append(cell);
      });
      out.append(tr);
    }
    get(id).replaceChildren(out);
  }
  function strip(id,entries){
    const out=document.createDocumentFragment();
    for(const [label,x,shade] of entries){
      const box=document.createElement("div"),bar=document.createElement("span"),title=document.createElement("b");
      box.className=shade;
      title.textContent=label;
      bar.style.width=Math.max(0,Math.min(1,x))*100+"%";
      bar.setAttribute("aria-hidden","true");
      box.append(title,bar);out.append(box);
    }
    get(id).replaceChildren(out);
  }
  const {edges,counts,plan,profile,curve,size,names,q,sum}=Schedules;
  function paint(mask){
    const seen=counts(mask),total=sum(seen),num=total/2;
    for(const item of document.querySelectorAll("[data-edge]")){
      const j=Number(item.dataset.edge),active=(mask>>j)&1;
      const rect=item.querySelector("rect"),label=item.querySelector("text");
      rect.setAttribute("fill",active?"#a9d5fc":"#1c4256");
      rect.setAttribute("stroke",active?"#a9d5fc":"#8cabb9");
      rect.setAttribute("stroke-dasharray",active?"none":"4 3");
      label.setAttribute("fill",active?"#0d2e42":"#d3e0e5");
      label.textContent=(active?"✓ ":"")+edges[j];
    }
    edges.forEach((e,j)=>get("e"+e).setAttribute("aria-pressed",String(Boolean((mask>>j)&1))));
    seen.forEach((z,i)=>text("seen"+i,z));
    text("hits",num+(num===1?" edge":" edges")+" × 2 names = "+total+" gains");
    text("picture-name","Edge slips for four pupils");
    text("drawing-desc","Checked edges are sent. Current gains in pupil order are "+seen.join(", ")+".");
    const need=seen.every(x=>x>=2)?"Each pupil gets two or more.":"At least one pupil gets fewer than two.";
    text("selection",seen.join(" + ")+" = "+total+". "+need+" "+(num>3?"Over budget by "+(num-3)+".":"Cost "+num+" of 3."));
  }
  function pointer(state){
    const p=[state.t1,state.t2,state.t3,state.t4];
    range("budget",state.budget,q(state.budget,2));
    p.forEach((x,i)=>range("t"+(i+1),x,q(x,2)));
    const r=plan(p,state.budget);
    const c=r.fail||r.worst;
    const ticketSum=2*size(c.s)-c.need;
    text("cutStatus",(r.fail?"Reject. ":"All 16 inequalities hold. ")+(c.s?"Group {"+names(c.s)+"}":"Empty group")+" needs "+size(c.s)+" − "+q(ticketSum,2)+" = "+q(c.need,2)+", against "+q(state.budget,2)+".");
    text("cutHint",r.fail?"The largest requirement is "+q(r.worst.need,2)+". No original message could meet these tickets at this budget.":"Largest requirement "+q(r.worst.need,2)+". A replacement can be built. The table alone does not certify the original message.");
    get("schedule").hidden=Boolean(r.fail);
    get("noPlan").hidden=!r.fail;
    get("dial").disabled=Boolean(r.fail);
    if(r.fail){
      for(const id of ["steps","choices","delivered","band"]) get(id).replaceChildren();
      for(const id of ["stop","cost","position"]) text(id,"");
      return;
    }
    putRows("steps",r.steps.map(z=>[z.i+1,q(p[z.i],2),z.newCount,q(z.time,12)]));
    text("stop",(r.steps.length?"":"No entries. ")+r.stop);
    putRows("choices",r.parts.map(z=>[names(z.s),q(z.ticks,12),size(z.s),q(z.ticks*size(z.s),12)]));
    text("cost","Expected cost "+q(r.cost,12)+" of "+q(state.budget,2)+". "+r.parts.length+(r.parts.length===1?" positive interval.":" positive intervals."));
    putRows("delivered",p.map((x,i)=>[i+1,q(6-x,6),number(curve(1-x/6)),q(r.gain[i],36)]));
    range("dial",state.dial,q(state.dial,20));
    const chosen=r.parts.find(z=>z.from*20<=state.dial*12&&state.dial*12<z.to*20);
    text("position","At "+q(state.dial,20)+" send "+(chosen.s?"the answers of {"+names(chosen.s)+"}":"a blank")+". This draw costs "+size(chosen.s)+".");
    const bands=r.parts.map(z=>{
      const b=document.createElement("span");
      b.style.flexGrow=z.ticks;
      b.textContent=String(r.parts.indexOf(z)+1);
      if(z===chosen)b.className="pointed";
      return b;
    });
    get("band").replaceChildren(...bands);
    get("band").style.setProperty("--pointer",state.dial*5+"%");
  }
  function roomView(s){
    const {n,h,k,share}=s,r=profile(n,h,k,share);
    range("n",n,n);
    range("h",h,h,n-2);
    range("k",k,k,n);
    range("share",share,q(share,12));
    text("sizes","Word "+r.D+" symbols. Each answer "+r.d+".");
    text("joint","Together A = "+r.join+", B = "+r.combined+". Common to all A = "+r.meet+", B = "+r.shared+".");
    text("newGain",r.gain===null?"No pupil remains.":"Next gain divided by one answer = "+number(r.gain,5)+".");
    putRows("types",r.types);
    text("values","r(A) = "+q(h,n)+", r(B) ≈ "+number(r.B,6)+". Exponent ratio R(A)/R(B) ≈ "+number(r.B/r.A,5)+".");
    strip("heightBars",[["r(A) · equal heights",r.A,"blue"],["r(B) · heights by room",r.B,"plum"]]);
    const b=share/12,bill=r.price/r.D;
    const z=r.last;
    text("finalRoom",z?"Last room type gives "+z.e+" of "+z.j+". Take "+z.whole+" whole rooms of this type"+(z.remainder?" and one more with probability "+q(z.remainder,12*z.e):"")+".":"Send nothing.");
    text("bill","Cost "+number(r.price,5)+" of "+r.D+". The best equal fraction in A at this price is "+number(bill,5)+".");
    text("lost","Common loss "+number(b-bill,5)+". Universal ceiling at this fraction "+number(b-curve(b),5)+".");
    strip("transferBars",[["B · requested "+q(share,12),b,"plum"],["A · affordable "+number(bill,5),bill,"blue"],["Universal floor "+number(curve(b),5),curve(b),"teal"]]);
  }
  function render(state) {
    current=state;
    paint(state.edges);pointer(state);roomView(state);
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
  for(const id of ["budget","t1","t2","t3","t4","dial","h","k","share"])slider(id);
  for(const name of ["input","change"])get("n").addEventListener(name,e=>{
    const n=e.target.valueAsNumber;
    update({n,h:Math.min(current.h,n-2),k:Math.min(current.k,n)},name==="change");
  });
  edges.forEach((edge,j)=>get("e"+edge).onclick=()=>update({edges:current.edges^(1<<j)}));
  get("repair").onclick=()=>update({budget:plan([current.t1,current.t2,current.t3,current.t4],12).worst.need});
  const actions={
    clearSlips:{edges:0}, cycle:{edges:45}, given:{edges:19},
    control:{budget:6,t1:2,t2:2,t3:2,t4:2,dial:7},
    early:{budget:6,t1:0,t2:4,t3:4,t4:4,dial:0},
    changeTicket:{budget:8,t1:2,t2:0,t3:2,t4:2,dial:14},
    tooCheap:{budget:6,t1:2,t2:0,t3:2,t4:2},
    impossible:{budget:6,t1:0,t2:0,t3:0,t4:0},
    noRequest:{budget:0,t1:6,t2:6,t3:6,t4:6},
    noMore:{budget:8,t1:0,t2:2,t3:4,t4:4},
    firstRoom:{n:4,h:2,k:2,share:8}, eight:{n:8,h:3,k:2,share:8},
    denser:{n:8,h:4,k:3,share:8}, beyond:{n:24,h:4,k:5,share:8}
  };
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  window.addEventListener("beforeprint",()=>paint(initial.edges));
  window.addEventListener("afterprint",()=>paint(current.edges));
  document.documentElement.classList.add("ready");
})();
