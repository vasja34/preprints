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
  let state={...initial};
  const pair=v=>"("+list(v)+")";
  const showM=p=>"["+list(p.slice(0,2))+"] ["+list(p.slice(2))+"]";
  const mul=([x,y,z,w],[a,b,c,d])=>[x*a+y*c,x*b+y*d,z*a+w*c,z*b+w*d];
  const inv=([a,b,c,d])=>[d,-b,-c,a];
  const divides=(v,d)=>v%d===0;
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function intro({order}){
    const outcomes=["","Source and Right pass. Left is out.","Source and Left pass. Right is out.","Only the source passes."];
    const task=["","−3 alone","−81 alone","Both in one workshop"];
    let s='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 416 187" role="img" aria-label="'+task[order]+'. '+outcomes[order]+'"><g text-anchor="middle" font-family="sans-serif" font-size="17" fill="#231f36">';
    for(const [x,name,mask] of [[72,"Left",2],[208,"Source",3],[344,"Right",1]]){
      const pass=(mask&order)===order;
      s+='<rect x="'+(x-61)+'" y="9" width="122" height="166" rx="10" fill="'+(pass?"#e9e3fa":"#fff")+'" stroke="'+(pass?"#55369e":"#8a365c")+'" stroke-width="2" stroke-dasharray="'+(pass?"none":"6 4")+'"/>';
      const line=(y,v,color,bold)=>'<text x="'+x+'" y="'+y+'" fill="'+color+'" font-weight="'+(bold?"bold":"normal")+'">'+v+'</text>';
      s+=line(38,name,"#231f36",true);
      [3,81].forEach((n,j)=>{const yes=mask&(1<<j);s+=line(78+32*j,"−"+n+(yes?" yes":" no"),yes?"#55369e":"#8a365c");});
      s+=line(153,pass?"Pass":"Out","#231f36",true);
    }
    html("drawing",s+"</g></svg>");
    text("answer",task[order]+". "+outcomes[order]);
  }
  function inputs({first:r,second:t}){
    const g=gcd(r,t);
    const rows=[["U",pair([-3*t,r]),pair([-3*r,-3*t])],["V",pair([-9*t,9*r]),pair([-81*r,-81*t])]];
    html("paths","<strong>Card "+pair([r,t])+"</strong>"+table(["Stamp","Once","Twice"],rows)+"<p>All three one-step lists agree. "+
       (g?"g = "+g+". Reduced input "+pair([r/g,t/g])+". Every combination of multiples of "+(r/g%3?g:3*g)+" in the first place and "+g+" in the second is allowed.":"Only (0, 0) is possible.")+"</p>");
  }
  function match({shift:w,gap:g,block:q,low:z}){
    const T=[w+9*g,9*q-3*z,z,w], y=T[1];
    const rows=[["Source",3,9],["Left",6,9],["Right",3,27]].map(([name,a,d])=>
      [name,fmt(9*g),fmt(y+a*z),d,yn(divides(9*g,d)&&divides(y+a*z,d))]);
    let s="<strong>T = "+showM(T)+"</strong>"+table(["Rule","x − w","Sum","Block","Fits"],rows);
    if(z%3===0){
      s+="<p><strong>Left takes T unchanged.</strong> The change in the second sum is 3z = "+fmt(3*z)+", divisible by 9. This includes zero.</p>";
    }else{
      const changes=[[1,0,0,1],[7,3,2,1]];
      for(const r of [1,4,7]){
        let v=1;while(v<27&&r*v%27!==1) v++;
        for(const k of [0,9,18])changes.push(mul([1,k,0,1],[r*(2-r*v),r*v-1,1-r*v,v]));
      }
      const good=([a,b,c,d])=>divides(a-d,27)&&divides(b+3*c,27);
      const P=changes.find(p=>good(mul(mul(p,T),inv(p))));
      if(!P)throw Error("Missing determinant-one change");
      const A=mul(P,T), B=mul(A,inv(P)), d=B[0]-B[3],e=B[1]+3*B[2];
      s+="<p><strong>Right takes "+(good(T)?"the original stamp":"a relabelled stamp")+".</strong> Left fails. The change may depend on T.</p>"+
        table(["Step","Two rows"],[["P, det = "+(P[0]*P[3]-P[1]*P[2]),showM(P)],["Inverse",showM(inv(P))],["PT",showM(A)],["PTP⁻¹",showM(B)]])+
        "<p>Right checks x − w = "+fmt(d)+" = "+fmt(d/27)+" × 27 and y + 3z = "+fmt(e)+" = "+fmt(e/27)+" × 27. Both pass.</p>";
    }
    html("transport",s);
  }
  function test({req:n,side:i}){
    const name=["Source","Left","Right"][i];
    const proof=n===3&&i===1?"No. Left requires K ≡ 6z² modulo 9. A square modulo 3 is 0 or 1, so only 0 or 6 can occur. Neither is 3.":
      n===81&&i===2?"No. Right requires K = 3z² − 27qz − x² with x divisible by 27. If z is prime to 3, K has one factor of 3. A single factor in z gives three in K. If 9 divides z, K has at least five. But 81 has four.":
      "Yes. "+(n===3?"U = [0, −3] [1, 0]":"V = [0, −9] [9, 0]")+" has zero diagonal difference. Its second sum is "+(n===3?0:i===1?45:18)+", divisible by "+(i===2?27:9)+". The product of the off-diagonal entries is −"+n+".";
    text("refusal",name+" at −"+n+". "+proof);
  }
  function construct({height:h,right:r,left:l,prime:p}){
    const m=Math.max(r,l),d=Math.min(r,l),A=p**(2*m),B=(r>l?1:p-1)*p**(2*d-1);
    const depth=r===l||m<h, direction=r!==l;
    const recipe=[];
    if(direction)recipe.push("K = "+(r>l?1:p-1)+" × "+p+"^"+(2*d-1)+" = <strong>"+B+"</strong> gives "+pair(r>l?[h,l]:[r,h]));
    if(depth)recipe.push("K = "+p+"^"+(2*m)+" = <strong>"+A+"</strong> gives "+pair([m,m]));
    let svg='<svg role="img" aria-label="Cutoffs '+r+' and '+l+' at height '+h+', requiring '+recipe.length+' choice'+(recipe.length>1?'s':'')+'" viewBox="0 0 330 306">';
    const label=(x,y,v)=>'<text x="'+x+'" y="'+y+'" fill="#231f36">'+v+'</text>';
    for(let a=1;a<=h;a++){
      const x=60+(a-.5)*252/h,y=256-(a-.5)*246/h;
      svg+=label(x,278,a)+label(38,y+6,a);
      for(let b=1;b<=h;b++){
        const cy=256-(b-.5)*246/h;
        svg+='<g transform="translate('+x+' '+cy+')">';
        if(a===r&&b===l)svg+='<rect x="-18" y="-18" width="36" height="36" rx="4" stroke="#231f36" fill="#e9e3fa" stroke-width="2"/>';
        svg+=a===b?'<circle r="9" fill="white" stroke="#55369e" stroke-width="3"/>':
             Math.max(a,b)===h?'<rect x="-8" y="-8" width="16" height="16" fill="#55369e"/>':
             '<path d="M-8 -8l16 16m-16 0l16-16" fill="none" stroke="#8a365c" stroke-width="4"/>';
        svg+='</g>';
      }
    }
    svg+=label(14,23,"B")+label(185,300,"A cutoff")+"</svg>";
    html("plot","<p><strong>"+pair([r,l])+" at height "+h+" needs "+recipe.length+" stamp"+(recipe.length===1?"":"s")+".</strong> Ask for stamps whose second use gives −K copies of the input.</p><p>"+recipe.join(".<br>")+
      (recipe.length>1?". Keep the intersection.":".")+"</p>"+svg+"<p>The outline marks your choice. Including empty, scale gives "+(h+1)+", one gives "+(3*h-1)+", two give "+(h*h+1)+".</p>");
  }
  function classes({source:s,rivals:t}){
    const supports=[[],[],[]];
    for(let r=0;r<=3;r++)for(let l=0;l<=3;l++){
      if((r===0)!==(l===0))continue;
      const mask=worlds.reduce((v,[a,b],i)=>v|(b<=(a===1?r:l)?1<<i:0),0);
      if(r===l)supports[0].push(mask);
      if(r===l||Math.max(r,l)===3)supports[1].push(mask);
      supports[2].push(mask);
    }
    const labels=["Common ∃","Common ∀","Possible ∃","Possible ∀"];
    const columns=supports.map(menu=>labels.map((_,i)=>menu.every(mask=>{
      const good=i%2?31-mask:mask;
      const holds=x=>i<2?(good&x)===x:!!(good&x);
      return !holds(s)||holds(t);
    })));
    const nick=x=>names.filter((_,i)=>x&(1<<i)).join(", ");
    html("orders","<p>"+nick(s)+" → "+nick(t)+"</p>"+table(["Promise","Scale","One","Two"],labels.map((v,i)=>[v,...columns.map(c=>yn(c[i]))]))+
      "<p>In row order, yes = 1. "+columns.map(c=>c.map(Number).join("")).join(" · ")+".</p>");
  }
  function show(next){
    state={...next};
    for(const id of ["right","left"]){
      if(get(id).options.length!==state.height){
        get(id).replaceChildren(...Array.from({length:state.height},(_,i)=>new Option(i+1,i+1)));
      }
    }
    for(const [k,v] of Object.entries(state))get(k).value=String(v);
    for(const f of [intro,inputs,match,test,construct,classes])f(state);
  }
  function update(diff){
    const s={...state,...diff};
    for(const k of ["right","left"])s[k]=Math.min(s[k],s.height);
    if(JSON.stringify(s)===JSON.stringify(state)) return;
    history.pushState({lab:s},"",location.href); show(s);
  }
  const bind=(key,fn)=>{get(key).onclick=()=>update(fn());};
  bind("double",()=>({first:0,second:2}));
  bind("plain",()=>({shift:0,gap:0,block:1,low:3}));
  bind("claim",()=>({shift:-1,gap:2,block:-2,low:4}));
  bind("try4",()=>({prime:3,height:4,right:2,left:3}));
  bind("swap",()=>({source:state.rivals,rivals:state.source}));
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
