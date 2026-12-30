"use strict";
(() => {
  const by=id=>document.getElementById(id), put=(id,s)=>by(id).textContent=s;
  if (typeof prices==="undefined" || typeof BigInt!=="function") return;
  const birth=birthChapter(by, put);
  const defaults={...birth.init,paid:1,bins:"1,2,2,4,2",slots:2,power:9,sense:1,goal:12,stage:2,repair:false};
  let state={...defaults,...history.state?.readings};
  function board(h,k,r) {
    if(h[0]!==1) throw Error("One zero ticket is required.");
    let t=0,u=r*r+1;
    for(let i=1;i<h.length;i++){
      const e=h[i]-(Number.isInteger(Math.sqrt(i))?2:0);
      if(e===0) continue;
      if(e!==2 && e!==4) throw Error("Invalid first excess at price "+i+".");
      t=e===4?1:0;u=i;break;
    }
    const d=4*u-t*t, m=Math.floor(Math.sqrt(4*r*r/d)), cells=[], check=h.map(()=>0);
    let top=0;
    for(let y=-m;y<=m;y++)for(let l=-2*r;l<=2*r;l++){
      if((l-t*y)%2)continue;
      const n=(l*l+d*y*y)/4;
      if(n<h.length) check[n]++;
      top=Math.max(top,n);cells.push([l/2,y,n]);
    }
    const wrong=h.findIndex((x,i)=>x!==check[i]);
    if(wrong>=0) throw Error("Inconsistent bin "+wrong+". Expected "+check[wrong]+".");
    const a=h.reduce((v,n)=>v+n,0);
    let b=h.map(()=>1n), terms=[];
    for(let j=0;j<k;j++){
      terms=h.map((n,i)=>BigInt(n)*b[r*r-i]);
      b=b.map((_,s)=>h.slice(0,s+1).reduce((x,n,i)=>x+BigInt(n)*b[s-i],0n));
    }
    const gap=Math.min(300/(2*r+1),200/(2*m+1)),rad=.39*gap;
    by("board").innerHTML=cells.map(([x,y,n])=>{
      const cx=160+x*gap,cy=107-y*gap;
      return (n<h.length?'<circle cx="'+cx+'" cy="'+cy+'" r="'+rad+'" fill="#eee9fb" stroke="#55369e"/>':
        '<rect x="'+(cx-rad)+'" y="'+(cy-rad)+'" width="'+2*rad+'" height="'+2*rad+'" fill="white" stroke="#8a365c" stroke-dasharray="3 2"/>')+
        '<text x="'+cx+'" y="'+(cy+rad*.3)+'" font-size="'+Math.min(17,rad*.96)+'" text-anchor="middle">'+n+'</text>';
    }).join("");
    by("board").setAttribute("aria-label",cells.length+" positions, "+a+" affordable, maximum price "+top+". Prices by row from top: "+cells.map(c=>c[2]).join(", "));
    put("notice",u>r*r?"No excess. Only the axis is visible. Discriminant unresolved.":"First excess "+(2+2*t)+" at price "+u+". Trace "+t+". Discriminant −"+d+".");
    put("result","A = "+a+", W = "+cells.length+", D = "+Math.floor(Math.sqrt(top))+". The largest window price is "+top+". B = "+b.at(-1)+" ordered slips.");
    put("step","Contributions by first price from 0 through "+r*r+" are "+terms.join(" + ")+".");
    put("ratios","D/R = "+Math.floor(Math.sqrt(top))+"/"+r+" and 4A/W = "+4*a+"/"+cells.length+".");
  }
  function show(){
    for(const [key,v] of Object.entries(state)){
      if(!by(key))continue;
      if(by(key).type==="checkbox") by(key).checked=v;
      else by(key).value=v;
    }
    birth.render(state);
    const {paid,bins,slots,power,sense,goal,stage,repair}=state, left=4-paid;
    put("paidout",paid);
    const counts=prices.map((row,j)=>{
      const co=j?"#8a365c":"#55369e", n=row.filter(v=>v<=left).length;
      row.forEach((p,i)=>{
        by("price"+j+"-"+i).setAttribute("fill",p<=left?co:"white");
        by("digit"+j+"-"+i).setAttribute("fill",p<=left?"white":co);
      });
      by("line"+j).setAttribute("d","M9 "+(68+76*j)+"h"+(n*35-6));
      return [n,row.filter(v=>v===paid).length*n];
    });
    const message=left+" credits left. Tray 1 has "+counts[0][0]+" options and tray 2 has "+counts[1][0]+". Contributions are "+counts[0][1]+" and "+counts[1][1]+".";
    by("line0").ownerSVGElement.setAttribute("aria-label",message);
    put("answer",message);
    try {
      if(!/^\s*\d{1,3}(\s*,\s*\d{1,3})*\s*$/.test(bins)) throw Error("Enter comma-separated counts from 0 to 999.");
      const h=bins.split(",").map(Number),r=Math.sqrt(h.length-1);
      if(!Number.isInteger(r)||r<1||r>5||!Number.isInteger(slots)||slots<1||slots>8) throw Error("This display needs 2, 5, 10, 17 or 26 bins and 1 to 8 draws.");
      board(h,slots,r);by("decoded").hidden=false;
    }catch(error){
      put("notice",error.message);by("decoded").hidden=true;
    }
    const k=2**power;
    put("amount","j = "+power+" · k = "+k);
    for(const [id,R] of [["slow",Math.floor(Math.sqrt(k))],["fast",Math.floor(k**.75)]])
      put(id,"R = "+R+" · 4k/R² = "+4*k+"/"+R**2);
    put("motion","(2, 1) → "+(sense===1?"(−1, 2)":"(1, −2)")+" → (−2, −1). Every price is 5.");
    let x=1,y=1;const f=[],p=[];
    while(y<goal){[x,y]=[y,x+y];f.push(y);}
    for(let i=1;i<goal;i*=2)p.push(2*i);
    put("fib","Target "+goal+". Distinct names give "+f.join(", ")+" in "+f.length+" step"+(f.length===1?".":"s."));
    put("double","Repetition gives "+p.join(", ")+" in "+p.length+" step"+(p.length===1?".":"s."));
    const r=3n**BigInt(stage);
    put("schedule","t = "+stage+", r = "+r+". Draws = "+r**4n+", radius = "+r**(repair?6n:4n)+".");
    put("depth","Shallow n = 3. Deep n = "+r**3n+". Deep scale test kΔ/R² = "+(repair?"4/"+r**2n:4n*r**2n)+".");
  }
  const save=()=>history.pushState({readings:state},"",location.href);
  function change(values){state={...state,...values};show();save();}
  for(const key of ["paid","power","sense","goal","stage","repair"]){
    const read=()=>key==="repair"?by(key).checked:Number(by(key).value);
    by(key).oninput=()=>{state[key]=read();show();};
    by(key).onchange=()=>change({[key]:read()});
  }
  function submit(){change({bins:by("bins").value,slots:by("slots").value===""?"":Number(by("slots").value)});}
  for(const key of ["slots","bins"]){
    by(key).onkeydown=e=>{if(e.key==="Enter")submit();};
    by(key).oninput=()=>{
      put("notice","Edited. Press Check list or Enter to calculate.");
      by("decoded").hidden=true;
      state.bins=by("bins").value;state.slots=by("slots").value===""?"":Number(by("slots").value);
    };
  }
  by("test").onclick=submit;
  for(const [id,values] of Object.entries({reset:{paid:1},base:{power:9},straight:{sense:1},seeds:{goal:12},
    restart:{stage:2,repair:false},clear:{bins:defaults.bins,slots:2},other:{bins:"1,2,0,2,6",slots:2},
    unseen:{bins:"1,2,0,0,2",slots:2},offset:{bins:"1,6",slots:2},bad:{bins:"1,2,2,2,2",slots:2}}))
    by(id).onclick=()=>change(values);
  birth.bind(change,values=>{state={...state,...values};show();});
  if (!history.state?.readings) history.replaceState({readings:state},"",location.href);
  addEventListener("popstate",e=>{
    if(!e.state?.readings) history.replaceState({readings:state},"",location.href);
    else state={...defaults,...e.state.readings};
    show();
  });
  show();
  document.documentElement.classList.add("ready");
})();
