"use strict";
(() => {
  const el = id => document.getElementById(id);
  const put = (id,value) => el(id).textContent = value;
  const sorted = values => [...values].sort((a,b)=>a-b);
  const list = values => values.join(", ");
  const names = ["a","b","c","d"];
  const fields = ["gap","rows","bands"];
  const mark = (id,active) => el(id).setAttribute("aria-pressed", String(active));
  function svg(id,box,label,body) {
    el(id).innerHTML = '<svg viewBox="0 0 '+box+'" role="img" aria-label="'+label+'"><g font-family="system-ui,sans-serif" fill="#231f36" text-anchor="middle" font-size="16">'+body+'</g></svg>';
  }
  function label(x,y,v) {return '<text x="'+x+'" y="'+y+'">'+v+'</text>';}
  function token(x,y,v,marked) {
    const shape=marked ? '<rect x="'+(x-19)+'" y="'+(y-18)+'" width="38" height="36" rx="3" fill="#f8e8ef" stroke="#8a365c" stroke-width="2"/>' :
      '<circle cx="'+x+'" cy="'+y+'" r="19" fill="white" stroke="#55369e" stroke-width="2"/>';
    return shape+label(x,y+6,v);
  }
  function map(x,k,p,budgets) {
    let lines="", tags=label(42,21,"Scale")+label(180,21,"Length")+label(314,21,"Budget");
    for(let i=0;i<3;i++) {
      const y=56+64*i,j=budgets.indexOf(p[i]),z=56+64*j;
      const style=(i===1)===(j===0)?'stroke="#55369e"':'stroke="#8a365c" stroke-dasharray="6 5"';
      lines+='<path d="M62 '+y+' H122 L245 '+z+' H294" fill="none" '+style+' stroke-width="2.8"/>';
      tags+=token(42,y,x[i],i===1)+token(314,y,budgets[i],i===0);
      tags+='<rect x="70" y="'+(y-13)+'" width="51" height="26" fill="#f6f4fc"/>'+label(96,y+5,"× "+k[i]);
    }
    svg("map","360 218",x.map((z,i)=>z+" times "+k[i]+" gives "+p[i]).join(". "),lines+tags);
  }
  function count(m,k) {
    let n=1n;
    for(let i=1;i<=k;i++) n=n*BigInt(m+i)/BigInt(i);
    return n.toString();
  }
  function row(data,ok=false) {
    return '<tr'+(ok?' class="keep"':'')+'>'+data.map(v=>'<td>'+v+'</td>').join("")+'</tr>';
  }
  function experiment(s) {
    const lengths=[s.a,s.b,s.c],x=lengths.map(z=>z*s.d);
    const orders=permutations.map(indices=>indices.map(i=>lengths[i]));
    const actual=orders[3+s.page],prod=k=>x.map((n,i)=>n*k[i]),p=prod(actual),b=sorted(p);
    const target=[b[0],b[1],b[2]+Number(s.bad)];
    put("title","Who received budget "+(b[0]===2?"two":b[0])+"?");
    put("pageName",(s.page?"Second":"First")+" assignment");
    put("answer",(s.page?3:1)+" of 3 agree. Scale "+x[p.indexOf(b[0])]+" receives budget "+b[0]+".");
    put("lists","Scales "+list(x)+"   ·   Lengths "+list(lengths)+"   ·   Budgets "+list(b));
    put("prompt","Mark the middle scale and the smallest budget with squares. On the first page "+x[0]+" × "+s.b+" gives "+b[0]+". Can you join the squares and still keep all three lists? Predict the other two products before switching.");
    map(x,actual,p,b);
    let n=0;
    put("query","Compare with reported budgets "+list(target)+". "+(s.tag?"Separate tag at scale "+x[1]+", length "+actual[1]+", budget "+p[1]+".":"No separate tag."));
    el("trials").innerHTML=orders.map(k=>{
      const v=prod(k),u=sorted(v),same=u.every((e,i)=>e===target[i]);
      const ok=same && (!s.tag || (v[1]===p[1] && k[1]===actual[1]));
      if(ok) n++;
      return row([list(k),list(v),list(u),ok?(k===actual?"Current":"Keep"):(same?"Tag fails":"Reject")],ok);
    }).join("");
    put("outcome",n===0?"No order fits this report.":(n===1?"Only the current order fits this report.":"2 orders fit this report."));
    mark("tag",s.tag);mark("bad",s.bad);
    put("tag",s.tag?"Remove middle tag":"Tag middle scale");
    put("bad",s.bad?"Restore maximum":"Add 1 to reported maximum");
    el("counts").innerHTML=x.map((z,i)=>row([z,actual[i],p[i],count(p[i],actual[i])],p[i]===b[0])).join("");
    const picks=k=>count(b[0],k)+" lists with "+k+(k===1?" pick":" picks");
    put("purchase","Budget "+b[0]+" buys "+picks(actual[p.indexOf(b[0])])+" on this page and "+picks(s.page?s.b:s.a)+" on the other.");
  }
  function bracket(gap) {
    const low=((1000-gap)/200).toFixed(2), high=((1000+gap)/200).toFixed(2);
    const d=(gap/100).toFixed(2);
    const text="At "+d+" the midpoint can range from "+low+" to "+high+". A reading of 5.08 "+(gap>=16?"fits.":"is too high.");
    put("boundText",text);
    el("gap").setAttribute("aria-valuetext",d);
    const h=2*gap;
    svg("bounds","400 229",text,
      '<polygon points="32,105 32,'+(105-h)+' 368,105 368,'+(105+h)+'" fill="#eae5fa" stroke="#55369e" stroke-width="2"/>'+
      '<path d="M32 105H368" stroke="#605678" stroke-dasharray="4 3"/><path d="M200 '+(105-h/2)+' V'+(105+h/2)+'" stroke="#8a365c" stroke-width="5"/>'+
      label(200,93-h/2,high)+label(200,126+h/2,low)+label(32,127,5)+label(368,95,5)+label(200,217,"Distance "+d));
  }
  function rare(s) {
    let hits=0,body=label(15,34,"2")+label(15,87,"1");
    for(let i=1;i<=s.rows;i++) {
      const x=38+592*(i-1)/(s.rows-1);
      if([4,16,64,256].includes(i)&&(!s.finite||i<=16)) {
        hits++;
        body+='<path stroke="#8a365c" stroke-dasharray="4 4" d="M'+x+' 26V92"/><rect fill="#8a365c" x="'+(x-5)+'" y="23" width="10" height="10"/>'+label(x,112,i);
      } else body+='<circle fill="#55369e" r="'+Math.min(3,226/s.rows)+'" cx="'+x+'" cy="81"/>';
    }
    const text=s.rows+" rows · "+hits+(hits===1?" two":" twos")+" · average "+(s.rows+hits)+"/"+s.rows+" ≈ "+((s.rows+hits)/s.rows).toFixed(6)+". "+(s.finite?"No twos after row 16.":"More twos will come.");
    put("mean",text);mark("finite",s.finite);put("finite",s.finite?"Continue with powers of four":"Stop after row 16");
    svg("dots","660 126",text,body);
  }
  function sample(n) {
    const text=n+" points in each band. The crowded group uses the first 1/"+n+".";
    let body='<path stroke="#605678" d="M100 32H515 M100 92H515"/>'+label(46,38,"Spread")+label(46,98,"Crowded");
    for(let j=0;j<n;j++) {
      body+='<circle cx="'+(100+415*j/n)+'" cy="32" r="4.1" fill="#55369e"/>';
      body+='<rect x="'+(97+415*j/n/n)+'" y="88" width="6" height="8" fill="#8a365c"/>';
    }
    body+='<path stroke="#8a365c" stroke-width="2" d="M100 108h'+415/n+'"/>';
    svg("bandsPlot","540 124",text,body);put("resolution",text);
  }
  let value=start;
  function show(s,inputs=true) {
    experiment(s);bracket(s.gap);rare(s);sample(s.bands);
    if(inputs) {
      for(const k of [...names,...fields]) el(k).value=s[k];
      put("error","");
    }
    value=s;
  }
  function save(changes) {
    const s={...value,...changes};
    history.pushState({lab:s},"",location.href);show(s);
  }
  el("entry").onsubmit=event=>{
    event.preventDefault();
    const [a,b,c,d]=names.map(k=>el(k).valueAsNumber);
    if(![a,b,c,d].every(Number.isInteger)||!(1<=a&&a<b&&b<c&&c<=12&&1<=d&&d<=4)) {
      put("error","Use three increasing integers from 1 to 12 and a factor from 1 to 4. The last valid experiment is still shown.");return;
    }
    save({a,b,c,d,tag:false,bad:false,page:0});
  };
  for(const id of ["switch","swapShop","again"]) el(id).onclick=()=>save({page:1-value.page});
  for(const id of ["tag","bad","finite"]) el(id).onclick=()=>save({[id]:!value[id]});
  for(const id of fields) {
    el(id).oninput=()=>show({...value,[id]:el(id).valueAsNumber},false);
    el(id).onchange=()=>save({[id]:el(id).valueAsNumber});
  }
  el("shrink").onclick=()=>save({gap:2});
  el("reset").onclick=document.querySelector(".rail .reset").onclick=()=>save(start);
  history.replaceState({lab:history.state?.lab||start},"",location.href);
  window.addEventListener("popstate",event=>{
    const s=event.state?.lab||value;
    if(!event.state?.lab) history.replaceState({lab:s},"",location.href);
    show(s);
  });
  show(history.state.lab);
  document.documentElement.classList.add("ready");
})();
