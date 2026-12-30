"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const keys=["Red","Blue","Gold"], names=["off","on"], pairs=[[0,1],[0,2],[1,2]];
  const pos=n=>n>0?"+"+n:String(n);
  const press=(k,on)=>get(k).setAttribute("aria-pressed",String(Boolean(on)));
  const html=(k,text)=>{ if(get(k).innerHTML!==text) get(k).innerHTML=text; };
  const text=(k,v)=>{ if(get(k).textContent!==v) get(k).textContent=v; };
  const table=(heads,rows)=>"<table><thead><tr>"+heads.map(h=>"<th>"+h+"</th>").join("")+
    "</tr></thead><tbody>"+rows.map(cols=>"<tr>"+cols.map(c=>"<td>"+c+"</td>").join("")+"</tr>").join("")+"</tbody></table>";
  let state={...initial};
  function lamps(s){
    const a=[s.l0,s.l1,s.l2], b=pairs.map(([i,j])=>a[i]^a[j]);
    for(let i=0;i<3;i++){
      press("l"+i,a[i]);
      get("lamp"+i).setAttribute("fill",a[i]?"#55369e":"white");
      get("word"+i).setAttribute("fill",a[i]?"white":"#231f36");
      text("word"+i,names[a[i]]);
      get("edge"+i).setAttribute("stroke",b[i]?"#8a365c":"#55369e");
      get("edge"+i).setAttribute("stroke-dasharray",b[i]?"7 5":"none");
      text("card"+i,keys[i]+" "+b[i]);
    }
    get("triangle").setAttribute("aria-label",["Left","Middle","Right"].map((v,i)=>v+" "+names[a[i]]).join(", ")+". Cards "+b.join(", "));
    text("answer","Red, Blue, Gold read "+b.join(", ")+". "+(b.includes(1)?"Two":"Zero")+" changes.");
  }
  function machine({mode,named}){
    const d=mode===0?1:2, step=mode===1?2:1, lit=named?1:d;
    ["single","double","only"].forEach((k,i)=>press(k,i===mode));
    press("named",named);
    const rows=[1,2,1].map((r,i)=>{
      const c=step*i, a=c-d*r, b=c+d*r;
      return [keys[i],c,a+", "+b,(a===lit)^(b===lit)];
    });
    const bits=rows.map(r=>r[3]);
    html("machine","<h3>"+["Single · xy","Double both · 2xy","Double product only · 2xy"][mode]+"</h3><p>"+
      (named?"Fixed detector. ":"Move the light with the product. ")+"Only position "+lit+" is lit.</p>"+
      table(["Card","Center","Ends","Bit"],rows)+"<p>Read "+bits.join(", ")+". "+
      (mode===2?"The ends no longer close into a triangle.":"Each lamp is used twice.")+"</p>");
  }
  function build({x,y,z,loose,coeff}){
    const left=y+z,right=Math.abs(y-z), m=1+Math.ceil(loose/2);
    let out="<h3>Radii "+[x,y,z].join(", ")+" · "+loose+" loose "+(loose===1?"tag":"tags")+"</h3>"+
      "<p>Put Red at 0. Gold puts Blue at "+z+". Blue puts Gold at ±"+y+". Red requires gap "+x+".</p>"+
      table(["Gold","Gap to Blue","Test"],[[pos(y),right,right===x?"Keep":"Reject"],[-y,left,left===x?"Keep":"Reject"]]);
    if(x!==left && x!==right) return html("build",out+'<p class="em">Neither position fits. These gaps are impossible at every length.</p>');
    const v=(x===left?-y:y),d=Math.abs(coeff);
    out+="<p>Local centers 0, "+z+", "+v+". Strip count 1 + "+Math.ceil(loose/2)+" = "+m+
      ". The minimum is "+m+". A unit is "+(m===1?"possible, never forced.":"impossible.")+"</p>";
    if(d<m) return html("build",out+'<p class="em">Length '+d+" is too short. Only "+(d-1)+(d===2?" strip remains for ":" strips remain for ")+loose+" loose "+(loose===1?"tag":"tags")+".</p>");
    const settings=[0,z*coeff,v*coeff], rows=[[0,"Red, Blue, Gold",settings.join(", ")]];
    for(let i=0;i<loose;i+=2){
      const t=1+i/2, pair=i+1<loose;
      settings.push(t);
      if(pair) settings.push(t+coeff);
      rows.push([t,(i+1)+(pair?", "+(i+2):""),t+(pair?", "+(t+coeff):"")]);
    }
    html("build",out+"<p>Coefficient "+coeff+" fits. Start at the strip number, then add the coefficient for each local step. Loose tags are numbered separately.</p>"+
      table(["Strip","Tags","Centers"],rows)+"<p>In order, "+settings.join(", ")+". Unused strips "+(d-m)+".</p>");
  }
  function walk({sw,missing,head}){
    press("sw",sw);press("missing",missing);press("head",head);
    const end=[4,-4,6,-2,4],rows=[];
    let bit=head;
    for(let i=0;i<(missing?3:4);i++){
      const a=end[i],b=end[i+1],val=i===0?sw:0;
      bit^=val;
      rows.push([a+" → "+b,(a+b)/2,Math.abs(a-b)/2,val,names[bit]]);
    }
    html("walk","<h3>Start "+names[head]+" at 4 · "+(missing?"end "+names[bit]+" at −2":"return "+names[bit])+"</h3>"+
      table(["Move","Center","Radius","Card","Arrival"],rows)+"<p>"+(missing?"Only three retained cards. These marks satisfy the path. Other cards are untested.":sw?
      "Contradiction. The same lamp must be off and on.":"All demands on the sheet are now zero. A constant lighting works.")+"</p>");
  }
  function carry({start,light}){
    const stops=[start],rows=[];
    let p=start, b=Number(p===light);
    for(const c of [0,5,2,0,2,0]){
      const t=2*c-p,flip=Number(p===light)^Number(t===light);
      b^=flip;
      rows.push([c,p+" → "+t,p===t?"stay":flip?"turn":"keep",names[b]]);
      p=t;
      if(rows.length%2===0) stops.push(p);
    }
    html("carry","<h3>"+stops.join(" → ")+"</h3><p>Only position "+light+" is lit. Start "+names[Number(start===light)]+". The table includes both reflections in each shift.</p>"+
      table(["Center","Move","Coin","Arrival"],rows)+"<p>Net shift "+pos(p-start)+". A stationary reflection uses no card.</p>");
  }
  function width({v,w,d}){
    if(v>=w) return html("width",'<h3>Check the order</h3><p>Choose a middle center strictly below the last. This tool uses three increasing positions.</p>');
    let out="<p>Actual centers 0, "+v+", "+w+". Length "+d+".</p>";
    if(v%d || w%d) return html("width","<h3>Width 0</h3>"+out+"<p>The strip numbers are 0, "+v%d+", "+w%d+". No strip holds all three. Every sheet works.</p>");
    const a=v/d,b=w/d;
    let g=a,t=b;
    while(t){[g,t]=[t,g%t];}
    const r=b/g,k=r===2?4:g===1?6:2*r;
    const why=r===2?"Equal spacing. The four-card shortcut works.":g===1?"Unequal spacing and no common factor above 1. Six cards suffice and can be needed.":
      "Double the quotient. A test can need 2 × "+r+" = "+k+" cards.";
    html("width","<h3>Width "+k+"</h3>"+out+"<p>Local centers 0, "+a+", "+b+". The greatest common divisor is "+g+". Divide "+b+" by "+g+" to get "+r+".</p><p>"+why+"</p>");
  }
  function squares({cover}){
    ["hiddenCard","same","different"].forEach((k,i)=>press(k,i===cover+1));
    const title=["Middle card covered","Same · left square fails","Different · right square fails"][cover+1];
    const inside=cover<0?"?":String(cover);
    let fig='<svg role="img" aria-label="'+title+'. The outer route has one change." viewBox="0 0 340 165">'+
      '<path d="M30 35V130H310V35H170" fill="none" stroke="#55369e" stroke-width="2"/>'+
      '<path d="M30 35H170" stroke="#8a365c" stroke-dasharray="7 4" stroke-width="3"/><text x="100" y="24">1</text>';
    if(cover>=0) fig+='<path d="M170 35V130" stroke="'+(cover?"#8a365c":"#55369e")+'" stroke-dasharray="'+(cover?"7 4":"none")+'" stroke-width="3"/>';
    fig+='<circle cx="170" cy="82" r="16" fill="white" stroke="#55369e"/><text x="170" y="88">'+inside+'</text>';
    [4,-4,8,-2,6,-6].forEach((n,i)=>{
      const x=30+i%3*140,y=i<3?35:130;
      fig+='<circle cx="'+x+'" cy="'+y+'" r="4" fill="#55369e"/><text x="'+x+'" y="'+(i<3?22:154)+'">'+n+'</text>';
    });
    if(cover>=0) fig+='<text x="100" y="88">'+(cover?"even":"odd")+'</text><text x="240" y="88">'+(cover?"odd":"even")+'</text>';
    html("squares","<h3>"+title+"</h3>"+fig+"</svg><p>"+(cover<0?"Any five of the six cards leave a path. The outer loop has one change.": "Left changes "+(1+cover)+". Right changes "+cover+". The outside still has one change.")+" A dashed edge asks for a change.</p>");
  }
  function show(s){
    state={...s};
    for(const el of document.querySelectorAll("select")) el.value=String(s[el.id]);
    for(const draw of [lamps,machine,build,walk,carry,width,squares]) draw(s);
  }
  function update(patch){
    const s={...state,...patch};
    if(Object.keys(patch).every(k=>state[k]===s[k]))return;
    history.pushState({lab:s},"",location.href);
    show(s);
  }
  const bind=(key,fn)=>{get(key).onclick=()=>update(fn());};
  for(const k of ["l0","l1","l2","sw","head"]) bind(k,()=>({[k]:1-state[k]}));
  for(const k of ["named","missing"]) bind(k,()=>({[k]:!state[k]}));
  bind("all",()=>({l0:1-state.l0,l1:1-state.l1,l2:1-state.l2}));
  ["single","double","only"].forEach((k,mode)=>bind(k,()=>({mode})));
  ["hiddenCard","same","different"].forEach((k,n)=>bind(k,()=>({cover:n-1})));
  bind("short",()=>({coeff:2}));
  bind("other",()=>({x:5,y:3,z:2,loose:2,coeff:2}));
  bind("bad",()=>({x:1,y:1,z:1}));
  bind("scale",()=>({d:2}));
  bind("equal",()=>({v:1,w:2,d:1}));
  for(const el of document.querySelectorAll("select")) el.onchange=()=>update({[el.id]:Number(el.value)});
  for(const el of document.querySelectorAll("[data-reset]")) el.onclick=()=>update(Object.fromEntries(groups[+el.dataset.reset].map(k=>[k,initial[k]])));
  document.querySelector(".reset").onclick=()=>update(initial);
  if(!history.state?.lab) history.replaceState({lab:state},"",location.href);
  addEventListener("popstate",e=>{
    if(!e.state?.lab) history.replaceState({lab:state},"",location.href);
    show(history.state.lab);
  });
  show(history.state.lab);
  document.documentElement.classList.add("ready");
})();
