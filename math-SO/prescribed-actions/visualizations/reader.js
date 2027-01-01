"use strict";
(() => {
  const el = id => document.getElementById(id);
  const show = (id, value) => {el(id).textContent = value;};
  const val = id => el(id).value;
  const num = id => Number(val(id));
  const controls = [...document.querySelectorAll("main select")];
  const defaults = controls.map(s => [...s.options].findIndex(o => o.defaultSelected));
  if (defaults.includes(-1) || Object.keys(precisionCounts).length !== 4) return;
  const times = ([a,b,c,d],[e,f,g,h]) => [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h].map(x => x%2);
  const row = (id,items) => [...el(id).children].forEach((item,i) => {item.textContent=items[i];});
  function exchange() {
    const comb = val("shape") === "Comb";
    const seq = val("order");
    const depth = comb ? [1,2,3,3] : [2,2,2,2];
    const x = comb ? [40,130,210,295] : [40,120,210,295];
    const packet = {A:[],B:[]};
    const svg = el("sketch").querySelector("svg");
    svg.querySelector("path").setAttribute("d",comb ?
      "M40 85L160 24L220 85L130 146 M220 85L265 146L210 207 M265 146L295 207" :
      "M40 146L85 85L160 24L235 85L295 146 M85 85L120 146 M235 85L210 146");
    const leaves = [...svg.querySelectorAll(".leaf")];
    const names = [...seq].map((c,i) => {
      const j = 2*packet[c].length + Number(c==="B");
      leaves[j].setAttribute("transform","translate("+x[i]+" "+(24+61*depth[i])+")");
      packet[c].push(depth[i]);
      return leaves[j].querySelector("text").textContent + " at depth " + depth[i];
    });
    svg.querySelector("desc").textContent=val("shape")+". "+names.join(", ")+".";
    const a=packet.A[0]+packet.A[1], b=packet.B[0]+packet.B[1];
    show("totals",val("shape")+" · Circles "+packet.A.join(" + ")+" = "+a+" · Squares "+packet.B.join(" + ")+" = "+b);
    const parity = n => n%2 ? "odd" : "even";
    show("trade", (a%2===0 && b%2 ? "Swap allowed. " : "Swap blocked. ")+"The first total is "+parity(a)+", the second "+parity(b)+".");
    const C=[0,(a+1)%2,1,(b+1)%2];
    const T = [[0,1,1,0],[1,0,0,1],[1,0,0,0],[1,1,0,1]][el("map").selectedIndex] || [0,1,2,3].map(i => num("m"+i));
    el("bits").hidden=val("map")!=="Custom";
    const TC=times(T,C), CT=times(C,T);
    for (const [k,m] of Object.entries({C,T,TC,CT})) row(k,m);
    const first=TC.findIndex((t,i)=>t!==CT[i]);
    show("commute",val("shape")+" · "+seq+" · "+val("map")+". "+(first<0 ?
      "Both products agree. This request lifts." :
      "The products differ at row "+(1+Math.floor(first/2))+", column "+(1+first%2)+". This request fails."));
  }
  function growth() {
    const steps=num("steps"), m=num("p"), n=m*num("h"), l=Math.log(n*m);
    let a=1,b=1;
    for (let i=1;i<steps;i++) [a,b]=[b,a+b];
    const q=2**(steps-1);
    show("stage", steps+(steps===1?" step":" steps")+" · expanded pieces");
    const [r,x,s,y]=el("ruler").children;
    x.max=y.max=q*2;
    x.value=q*2;
    y.value=a+b;
    r.textContent="Double · "+q+" + "+q+" = "+(q+q);
    s.textContent="Distinct · "+a+" + "+b+" = "+(a+b);
    show("bins","Periods "+m+" and "+n+" give "+m*n+" bins. Leading terms in lines · "+
      (l/Math.LN2).toFixed(2)+" for doubling and "+(l/Math.log((1+Math.sqrt(5))/2)).toFixed(2)+" for distinct siblings.");
  }
  function factor() {
    const d=num("depth"), e=d+el("offset").selectedIndex;
    const [x,y=1]=val("weight").split("/").map(Number);
    const power = n => y===1 ? "1" : x**(n+1)+"/"+y**(n+1);
    show("depths","Depths "+d+" and "+e+", y = "+val("weight")+". Multipliers 1 + "+power(d)+" and 1 + "+power(e)+".");
    show("same",d===e?"The factors agree for every weight because the depths match." :
      y===1?"The counts agree at one. The depth factors differ. Test a smaller weight.":"The factors disagree even though the counts match.");
    const base=num("base"),rows=[];
    let v=num("copies");
    while(v) {
      const r=(v-1)%base, q=Math.floor((v-1)/base);
      rows.push(v+" = 1 + "+r+" + "+base+" × "+q);
      if(!q) rows.push("Filling the last empty arm with originals would give "+(v+base)+" instead of "+v+".");
      v=q;
    }
    lines("chain","p",rows);
  }
  function lines(id,tag,values) {
    el(id).replaceChildren(...values.map(s=>{const v=document.createElement(tag);v.textContent=s;return v;}));
  }
  function correct() {
    const r=num("degree"),extra=num("extra"),base=num("radix"),m=num("mod");
    const a=num("actual"), b=num("want"), c=((a-b)%m+m)%m;
    const signs=[[1,0,0,0],[1,-1,0,0],[1,-1,-1,1]][r-1];
    row("marks",signs.map(x=>["−","·","+"][1+x]));
    // For each changed leaf, expand (1+t)^(-depth) through t^3.
    const delta=[0,0,0,0];
    signs.forEach((s,i)=>{
      for (const [offset,count] of [[1,1],[2,-3],[3,2]]) {
        const d=extra+[2,3,3,4][i]+offset;
        [1,-d,d*(d+1)/2,-d*(d+1)*(d+2)/6].forEach((v,j)=>{delta[j]+=s*count*v;});
      }
    });
    row("coeff",delta.map(x=>String(x).replace("-","−")));
    show("device","Order "+r+" · "+extra+" extra "+(extra===1?"edge":"edges"));
    show("formula","Change y"+["²","³","⁴","⁵","⁶"][extra]+"J"+["","(1 − y)","(1 − y)²"][r-1]+". The first nonzero coefficient is −1 at order "+r+".");
    const parts=[], tiles=[];
    for(let w=1;w<m;w*=base){
      const d=Math.floor(c/w)%base;
      parts.push(d+" × "+w);
      tiles.push(d+(d===1?" switch":" switches")+" × "+w);
    }
    lines("tiles","span",tiles);
    show("digits",a+" − "+b+" modulo "+m+" gives "+c+". Base "+base+" choices from the outside · "+parts.join(" + ")+" = "+c+".");
    show("new",a+" − "+c+" ≡ "+(b%m)+" modulo "+m+". Earlier entries stay fixed. "+(c?"Measure later entries again.":"No switch is needed."));
  }
  function check() {
    const [bits,terms]=val("profile").split(" / "), count=precisionCounts[val("profile")];
    show("which",el("sample").selectedIndex ? "973 · 237 + 68 copies = 305 lines" : "256 · 248 lines without copies");
    show("precision",bits+" bits · "+terms+" terms · "+count+" candidates");
    el("survive").value=count;
    show("verdict",count===4096 ? "The two sets coincide with the target. The check compares every matrix." :
      (count-4096)+" extra matrices survive. The necessary test alone is too weak.");
  }
  const draw = () => {exchange();growth();factor();correct();check();};
  const capture = () => ({choices:controls.map(s=>s.selectedIndex)});
  function restore(state) {
    const choices=state?.choices || defaults;
    controls.forEach((s,i)=>{s.selectedIndex=choices[i] ?? defaults[i];});
    draw();
  }
  function remember() {draw();history.pushState(capture(),"",location.href);}
  for (const item of controls) item.addEventListener("change",remember);
  for (const button of document.querySelectorAll(".back,.rail .reset")) button.addEventListener("click",()=>{
    const root=button.closest("section") || document;
    controls.forEach((s,i)=>{if(root.contains(s))s.selectedIndex=defaults[i];});
    remember();
  });
  window.addEventListener("popstate",e=>{if(e.state?.choices)restore(e.state);});
  window.addEventListener("hashchange",()=>{if(!history.state?.choices)history.replaceState(capture(),"",location.href);});
  restore(history.state);
  history.replaceState(capture(),"",location.href);
  document.documentElement.classList.add("ready");
})();

