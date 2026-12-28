"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"row":6,"width":16,"lag":0,"phase":30,"cut":1,"ratio":0,"freq":1044};
  const version="four-albums-1";
  const valid=s=>s && s.v===version && (["row","width","lag","phase","cut","ratio","freq"].every((k,i)=>Number.isInteger(s[k])&&s[k]>=0&&s[k]<=[15,32,3,99,4,4,1600][i]));
  let current, committed;
  
  function render(state) {
    current=state;
    for(const id of ["row","width","lag","phase","cut","ratio","freq"])get(id).value=state[id];
    const a=Albums.row(state.row);
    text("rval",state.row+1+" of 16");
    const group=get("signs");
    group.replaceChildren();
    a.signs.forEach((s,i)=>{const node=document.createElement("span");node.className=s?"":"neg";node.textContent="XSTU"[i]+(s?" +":" −");group.append(node);});
    text("rowAnswer","Demand "+a.left+". Outside the band the row costs "+a.raw+". Inside it the charge is always 1.");
    const z=Albums.band(state.lag,state.width/100);
    text("wval",(state.width/100).toFixed(2));
    text("lval",["1/64","1/25","1/8","1/4"][state.lag]);
    text("left",z.left.toFixed(6));
    text("right",z.right.toFixed(6));
    text("charge","Inside, then X, T and U outside in order: "+z.charges.map(x=>x.toFixed(6)).join(" + ")+".");
    text("gap",(z.gap>0?"+":"")+z.gap.toFixed(6));
    text("verdict",z.gap>1e-8?"The signs exclude a common movie.":"This band leaves the question open.");
    const bar=get("barmark"),len=Math.min(50,Math.abs(z.gap)*700);
    bar.style.left=(z.gap>0?50:50-len)+"%";bar.style.width=len+"%";bar.style.background=z.gap>0?"#a93348":"#1d6177";
    const p=Albums.pairs(state.phase);
    text("phval",(state.phase/100).toFixed(2));
    text("cutval",state.cut+" / 4");
    text("height",p.heights.join("   ·   "));
    text("which","Join cell "+p.edges[0][0]+" to cell "+p.edges[0][1]+".");
    text("lost","Missing rank at this cut in units of a cell: "+p.heights[state.cut]+".");
    const r=[.25,.5,1,2,4][state.ratio],x=state.freq/100,value=Albums.gain(r,x);
    text("ratval",r);text("fval",x.toFixed(2));text("amp",value.toFixed(6));
    text("direction",r===1?"Same lag. Every frequency stays fixed.":r>1?"Forward. The largest factor occurs at zero frequency.":"Backward. Compare this with the high-frequency limit "+(1/Math.sqrt(r)).toFixed(4)+".");
    text("inverse","Undo at scaled frequency "+(r*x).toFixed(3)+". The product of the factors is "+(value*Albums.gain(1/r,r*x)).toFixed(8)+".");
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
  for(const key of ["row","width","lag","phase","cut","ratio","freq"])slider(key);
  const actions={"edge":{"row":4},"same":{"row":15},"blank":{"width":0,"lag":0},"narrow":{"width":8,"lag":0},"test":{"width":16,"lag":0},"wide":{"width":32,"lag":0},"early":{"phase":30,"cut":1},"change":{"phase":10,"cut":1},"endcell":{"cut":4},"dc":{"freq":0},"peak":{"ratio":0,"freq":1044},"ahead":{"ratio":4,"freq":0}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
