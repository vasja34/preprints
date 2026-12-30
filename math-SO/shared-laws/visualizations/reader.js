"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(k,v)=>{if(get(k).textContent!==v) get(k).textContent=v;};
  const html=(k,v)=>{if(get(k).innerHTML!==v) get(k).innerHTML=v;};
  const table=(h,rows)=>"<table><thead><tr>"+h.map(x=>'<th scope="col">'+x+'</th>').join("")+
    "</tr></thead><tbody>"+rows.map(row=>'<tr>'+row.map(x=>'<td>'+x+'</td>').join("")+'</tr>').join("")+'</tbody></table>';
  const yn=x=>x?'<span class="val">yes</span>':'<span class="em">no</span>';
  const fmt=x=>String(x).replace("-","−");
  const list=a=>a.map(fmt).join(", ");
  const differences=t=>cards.map(c=>t*t-c);
  const product=t=>differences(t).reduce((a,b)=>a*BigInt(b),1n);
  const mark=t=>product(t)/8n;
  const unique=a=>[...new Set(a)].sort((i,j)=>i-j);
  let state={...initial};
  function strip({piece:n}){
    const r=15%n, q=Math.floor(15/n);
    let s='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 390 100" role="img" aria-label="Fifteen squares cut into groups of '+n+', with '+r+' left over">';
    for(let i=0;i<15;i++){
      const x=15+i*24, left=i>=15-r, fill=left?"#f8e8ef":(Math.floor(i/n)%2?"#ffffff":"#e6dff9");
      s+='<rect x="'+x+'" y="12" width="24" height="36" fill="'+fill+'" stroke="#9887bf"/>';
      if(left) s+='<path d="M'+(x+4)+' 20l16 20m0-20l-16 20" stroke="#8a365c" stroke-width="2.5"/>';
      else if(!((i+1)%n)) s+='<path stroke="#55369e" stroke-width="3" d="M'+(x+24)+' 6v48"/>';
    }
    html("strip",s+'<text x="195" y="83" fill="#231f36">15 = '+q+' × '+n+' + '+r+'</text></svg>');
    text("answer",r+" left. The strip says "+(r?"no":"yes")+". Oddness says "+(n%2?"yes":"no")+".");
  }
  function square({d,u,h}){
    const val=d*u*u, rhs=h*u;
    const verdict=u===0?"Zero makes both sides zero. The nonneutrality guard rejects it.":
       "Cancel "+u+" to compare "+d+" × "+u+" = "+d*u+" with "+h+". Trial "+(val===rhs?"accepted.":"missed.");
    const possible=h%d===0?"Yes. Try "+(h/d)+" arrows.":"No. The remainder is "+h%d+".";
    get("solve").disabled=h%d!==0;
    html("square","<p>Setting "+d+" · "+u+" arrows · "+h+" copies</p>"+
       table(["Machine square","Joined copies"],[[d+" × "+u+" × "+u+" = "+val,h+" × "+u+" = "+rhs]])+
       "<p>"+verdict+"</p><p><strong>Any trial at all?</strong> "+possible+"</p>");
  }
  function moving({length:d,slope:t}){
    const x=mark(t), y=x*BigInt(t), D=BigInt(d), r=(x%D+D)%D;
    let v;
    if(!r) v="Fit. Divide both marks by "+d+". The inputs are X = "+fmt(x/D)+" and Y = "+fmt(y/D)+".";
    else if(d%2===0) v="Blocked for every trial. An odd x cannot be made of even blocks.";
    else v="This trial misses by remainder "+r+". Another t works. Try “Find first fit”.";
    get("find").disabled=d%2===0;
    html("moving","<p>Setting "+d+" · t = "+t+" · t² = "+t*t+"</p>"+
      table(["Card",...cards],[["Gap",...differences(t).map(fmt)]])+
      "<p>Product = "+fmt(product(t))+". Divide by 8 to get x = "+fmt(x)+". Then y = "+fmt(y)+".</p><p><strong>"+v+"</strong></p>");
  }
  function dots({factor:t}){
    const gaps=differences(t);
    const next=product(t)**2n/32n;
    html("four","<p>At t = "+t+", the product "+fmt(product(t))+" gives <strong>"+fmt(next)+"</strong> after squaring and dividing by 32. Blocks of 6? "+yn(next%6n===0n)+". Blocks of 12? "+yn(next%12n===0n)+".</p>");
    const counts=gaps.map(x=>{let n=0;while(x%2===0){n++; x/=2;}return n;});
    html("dots","<p>t = "+t+" · t² = "+t*t+" · "+(t%2?"odd":"even")+" square</p>"+
      table(["Card",...cards],[["Gap",...gaps.map(fmt)],["Twos",...counts.map(n=>'<span class="val">'+("●".repeat(n)||"–")+'</span> '+n)]])+
      "<p>Total "+counts.reduce((x,y)=>x+y)+". After three divisions by 2, the mark is "+fmt(mark(t))+", odd.</p>");
  }
  function price({end:n}){
    function gcd(a,b){return b?gcd(b,a%b):a;}
    const odds=Array.from({length:Math.ceil(n/2)},(_,i)=>2*i+1);
    const m=odds.reduce((a,b)=>a*b/gcd(a,b),1), hi=odds.filter(d=>3*d>n);
    html("price","<p>Through "+n+" · yes at "+list(odds)+"</p>"+
      table(["Later answers","Products","Construction"],[
        ["Free", +(n>1),n>1?"One mark at "+m:"Always yes"],
        ["All no",hi.length,"Marks at "+list(hi)],
        ["All odd lengths only","Impossible","With one unknown"]])+
      "<p>"+(n===1?"Only yes is observed. A constant answer works on this sample.":
         "For the first row, "+m+" is the least common multiple. For the second, keep only odd marks above "+n+"/3.")+"</p>");
  }
  function profile({minimum:m,a,b,c}){
    if(unique([a,b,c]).length<3){
      html("joint",'<p class="em">Two labels coincide. Choose three different primes to run this construction.</p>');return;
    }
    const rows=(m===1?[1,a,b,c]:[a,b,c]).map(n=>[n,...[[a,b],[a,c],[b,c]].map(pair=>yn(pair.some(v=>v%n===0)))]);
    rows.push(["Other d ≥ "+m,yn(false),yn(false),yn(false)]);
    html("joint","<p>Allowed from "+m+" · I uses "+a+" or "+b+", II uses "+a+" or "+c+", III uses "+b+" or "+c+".</p>"+
       table(["Setting","I","II","III"],rows)+"<p>All three together? "+(m===1?"Yes at 1.":"No. Each pair has a different setting.")+"</p>");
  }
  function orders({s,v,t,w}){
    const S=unique([s,v]), T=unique([t,w]);
    function row(label,common,exists){
      const a=common?T:S, b=common?S:T;
      const gap=a.find(i=>!b.some(j=>(common===exists?j%i:i%j)===0));
      const law=(exists?"":"Negate ")+(common===exists?"N":"P")+"("+gap+")";
      return [label,yn(!gap),gap?law:"Covered"];
    }
    html("orders","<p>Source {"+list(S)+"} → target {"+list(T)+"}</p>"+
      table(["Collection","Pass","On failure"],[row("Common ∃",true,true),row("Common ∀",true,false),
        row("Possible ∃",false,true), row("Possible ∀",false,false)]));
  }
  function show(s){
    state={...s};
    for(const el of document.querySelectorAll("select")) el.value=String(s[el.id]);
    for(const render of [strip,square,moving,dots,price,profile,orders]) render(state);
  }
  function update(diff){
    const s={...state,...diff};
    if(JSON.stringify(s)===JSON.stringify(state)) return;
    history.pushState({lab:s},"",location.href); show(s);
  }
  const bind=(key,fn)=>{get(key).onclick=()=>update(fn());};
  bind("seven",()=>({piece:7}));bind("fifteen",()=>({piece:15}));
  bind("solve",()=>({u:state.h/state.d}));
  bind("fresh",()=>({length:7,slope:0}));
  bind("find",()=>{
    for(let t=0;t<2*state.length;t++) if(mark(t)%BigInt(state.length)===0n) return {slope:t};
    throw Error("Missing promised odd solution");
  });
  bind("even",()=>({factor:4}));bind("extend",()=>({end:9}));
  bind("unit",()=>({minimum:1}));
  bind("swap",()=>({s:state.t,v:state.w,t:state.s,w:state.v}));
  for(const el of document.querySelectorAll("select")) el.onchange=()=>update({[el.id]:Number(el.value)});
  for(const el of document.querySelectorAll("[data-reset]")) el.onclick=()=>update(Object.fromEntries(groups[+el.dataset.reset].map(k=>[k,initial[k]])));
  document.querySelector(".reset").onclick=()=>update(initial);
  history.replaceState({lab:history.state?.lab||state},"",location.href);
  addEventListener("popstate",e=>{
    if(!e.state?.lab) history.replaceState({lab:state},"",location.href);
    show(history.state.lab);
  });
  show(history.state.lab);
  document.documentElement.classList.add("ready");
})();
