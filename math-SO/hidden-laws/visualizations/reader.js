"use strict";
(() => {
  const el = id => document.getElementById(id);
  const write = (id,value) => {el(id).textContent = value;};
  const defaults = {east:1,north:0,press:1,model:0,x:"2",y:"3",u:"1",v:"0",comb:false,neg:false};
  const numeric = ["x","y","u","v"], selectors = ["east","north","press","model"];
  let state = {...defaults};
  function partner(e) {
    const a = e&1, c = e>>1;
    return c + 2*(a^c);
  }
  function cards() {
    const {east:e,north:n,press:k} = state, b = partner(e);
    for(let i=0;i<4;i++) {
      const card = el("card"+i);
      card.setAttribute("fill",i===e ? "#e4dcfa":"#ffffff");
      card.setAttribute("stroke-width",i===e ? "3":"1.5");
    }
    const names = ["Erase","Keep","Shift","Shift twice"];
    write("answer","E → "+deck[e]+" selects "+names[e]+". It forces N → "+deck[b]+". "+
      (b===n ? "Yes. This card meets both requests." :
      "N → "+deck[n]+" is on "+names[deck.findIndex((_,i)=>partner(i)===n)]+". No single card works."));
    const end = (k&1 ? k:0) ^ (k&2 ? partner(k):0);
    write("once",deck[k]); write("twice",deck[end]);
    write("path",names[k]+" gives E → "+deck[k]+" → "+deck[end]+". "+
      (end===1 ? "Still possible modulo two. Check modulo four." : "Rejected. Reversal must return E on this board."));
  }
  function bezout(x,y) {
    if (y===0) return [Math.abs(x),Math.sign(x),0];
    const [g,r,s] = bezout(y,x%y);
    return [g,s,r-Math.trunc(x/y)*s];
  }
  function whole() {
    if(numeric.some(k=>!state[k].trim()||!Number.isInteger(+state[k])||Math.abs(+state[k])>999)) {
      write("route","Enter four integers between −999 and 999. This is a calculator limit.");
      el("double").disabled=true; return;
    }
    const [x,y,u,v]=numeric.map(k=>Number(state[k]));
    el("double").disabled=Math.max(Math.abs(x),Math.abs(y))>499;
    const [g,r,s]=bezout(x,y);
    const line="gcd("+x+", "+y+") = "+g+". ";
    if(!g) return write("route",line+(u||v?"Neither machine can move zero.":"Both reach zero. Use the zero matrix."));
    if(u%g||v%g) return write("route",line+"Neither can reach ("+u+", "+v+"). Each output coordinate must be divisible by "+g+".");
    for (const i of [0,1]) for (const j of [0,1]) {
      const a=(u*r-i*y)/g, b=(u*s+i*x)/g, c=(v*r-j*y)/g, d=(v*s+j*x)/g;
      if((b-c)%2 || (a-c-d)%2) continue;
      write("route",line+"Both can reach ("+u+", "+v+"). Use rows ("+a+", "+b+") and ("+c+", "+d+"). " +
        "Check both rows. "+a+" × "+x+" + "+b+" × "+y+" = "+(a*x+b*y)+", "+c+" × "+x+" + "+d+" × "+y+" = "+(c*x+d*y)+".");
      return;
    }
    throw Error("Unresolved parity correction");
  }
  function lines() {
    const [p,kind,known]=presets[state.model];
    const full=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]];
    const shear=[[0,1,0,0]], lower=[[0,0,1,0]];
    const first={field:[[1,1,1,0]],full,shear,zero:shear,equal:shear,preserve:[full[0],full[1],full[3]]};
    const second={zero:[],equal:lower,shear:lower,preserve:[full[0],full[2],full[3]]};
    write("chosen",el("model").options[state.model].textContent);
    const box=el("dots"); box.replaceChildren();
    function count(generators,label) {
      const header=document.createElement("p"), chips=document.createElement("div");
      header.textContent=label+" · modulo "+p; chips.className="chips";box.append(header,chips);
      let n=0;
      for(let i=0;i<=p;i++) {
        let [u,v]=i<p?[1,i]:[0,1];
        const stable=generators.every(([a,b,c,d])=>((a*u+b*v)*v-(c*u+d*v)*u)%p===0);
        if(stable) n++;
        let tag=document.createElement("span");
        tag.textContent=(i===p?"∞":i)+(stable?" ✓":" ×");tag.className=stable?"kept":"lost";
        tag.setAttribute("aria-label",(i===p?"vertical":"slope "+i)+(stable?", stable":", rejected"));
        chips.append(tag);
      }
      return n;
    }
    const f=count(first[kind],"First plane"), g=f===1?count(second[kind],"Zoomed plane"):null;
    const possible=f===0?(p===3?"yes":"both"):(p===5&&g===1?"both":"no");
    write("verdict","First count "+f+(g===null?"":", next count "+g)+". Record → "+possible+". Chosen ring → "+known+".");
  }
  function show(s) {
    state={...s};
    numeric.forEach(k=>{if(el(k).value!==s[k]) el(k).value=s[k];});
    selectors.forEach(k=>{el(k).selectedIndex=s[k];});
    cards();whole();lines();
    write("depth",s.comb?"Comb → 1 + 2 + 3 + 3 = 9. Four leaves, one extra step.":"Balanced → 2 + 2 + 2 + 2 = 8. Four leaves.");
    write("length",s.neg?"u² = −1. The first coordinate is 0. Squared length 0² + 2² = 4.":"u² = +1. The first coordinate is 2. Squared length 2² + 2² = 8.");
    el("sign").setAttribute("aria-pressed",String(s.neg));
    el("swap").setAttribute("aria-pressed",String(s.comb));
  }
  function commit(delta) {
    const s={...state,...delta};
    history.pushState({lab:s},"",location.href);show(s);
  }
  numeric.forEach(k=>{
    el(k).oninput=()=>{state[k]=el(k).value;whole();};
    el(k).onchange=()=>commit({[k]:el(k).value});
  });
  selectors.forEach(k=>{el(k).onchange=()=>commit({[k]:el(k).selectedIndex});});
  el("reset").onclick=()=>commit({east:defaults.east,north:defaults.north});
  document.querySelector(".reset").onclick=()=>commit(defaults);
  el("swap").onclick=()=>commit({comb:!state.comb});
  el("sign").onclick=()=>commit({neg:!state.neg});
  el("double").onclick=()=>commit({x:String(2*state.x),y:String(2*state.y)});
  if (!history.state?.lab) history.replaceState({lab:state},"",location.href);
  addEventListener("popstate", e=>{
    if (!e.state?.lab) history.replaceState({lab:state},"",location.href);
    show(e.state?.lab || state);
  });
  show(history.state.lab);
  document.documentElement.classList.add("ready");
})();
