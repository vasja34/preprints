"use strict";
(() => {
  const get = id => document.getElementById(id);
  const fields = [...document.querySelectorAll(".live input, .live select")];
  const snapshot = () => Object.fromEntries(fields.map(field => [field.id, field.value]));
  const defaults = snapshot();
  function put(id, text, error = false) {
    get(id).textContent = text;
    get(id).dataset.error = String(error);
  }
  function restore(state) {
    for (const f of fields) f.value = state[f.id] ?? defaults[f.id];
    draw();
  }
  function keep() {
    const state = snapshot();
    if (JSON.stringify(history.state) !== JSON.stringify(state))
      history.pushState(state, "", location.href);
  }
  function change(state) {
    restore({...snapshot(), ...state});
    keep();
  }
  function integer(id, lo, hi) {
    const raw = get(id).value;
    if (!/^\d+$/.test(raw) || +raw < lo || +raw > hi) return NaN;
    return +raw;
  }
  function prefix(word, i, j) {
    let count = 0;
    for (let i0 = 0; i0 < i; i0++) count += Number(+word[i0] <= j);
    return count;
  }
  function drawing(id, description, markup) {
    const svg = get(id);
    svg.setAttribute("aria-label", description);
    svg.innerHTML = markup;
  }
  function line(x1,y1,x2,y2,color,weight=1) {
    return '<line x1="'+x1+'" y1="'+y1+'" x2="'+x2+'" y2="'+y2+'" stroke="'+color+'" stroke-width="'+weight+'"/>';
  }
  function text(x,y,label,fill="#192b36",size=14) {
    return '<text x="'+x+'" y="'+y+'" fill="'+fill+'" text-anchor="middle" font-size="'+size+'">'+label+'</text>';
  }
  function box(x,y,side,color,fill="none",weight=2) {
    return '<rect x="'+x+'" y="'+y+'" width="'+side+'" height="'+side+'" stroke="'+color+'" fill="'+fill+'" stroke-width="'+weight+'"/>';
  }
  function circle(x,y,r,color,fill="none") {
    return '<circle cx="'+x+'" cy="'+y+'" r="'+r+'" stroke="'+color+'" fill="'+fill+'" stroke-width="2"/>';
  }
  function half(a) { return a%2 ? a+"/2" : String(a/2); }
  function sites(a,b,shuffle,tokens) {
    const rules=[];
    for(let i=1;i<a.length;i++) for(let j=1;j<a.length;j++){
      const id = String(i)+j;
      const twice = prefix(a,i,j)+prefix(b,i,j)+(shuffle && id==="52" ? 1 : 0);
      rules.push({i,j,id,lo:Math.floor(twice/2)-Number(tokens.includes("-"+id)),
                        hi:Math.ceil(twice/2)+Number(tokens.includes("+"+id))});
    }
    return rules;
  }
  function find(n,rules) {
    let count=0, first="", tried=0;
    function next(word) {
      if(word.length===n) {
        tried++;
        for(const {i,j,lo,hi} of rules) {
          const h=prefix(word,i,j);
          if(h<lo || h>hi) return;
        }
        if (!count++) first=word;
      } else {
        for(let i=1;i<=n;i++) if(!word.includes(i)) next(word+i);
      }
    }
    next("");
    return {count,first,tried};
  }
  function drawRooks() {
    const a=get("wordA").value.trim(), b=get("wordB").value.trim();
    const n=a.length;
    const good=w=>[...w].sort().join("")==="12345678".slice(0,n);
    if(n<2 || n>8 || !good(a) || !good(b)){
      get("rooks").setAttribute("hidden","");
      drawing("rooks","No placements","");
      put("answer","Use two words of equal length 2 to 8, each containing every column exactly once.",true);
      put("search","No search for an invalid word.",true);
      return;
    }
    get("rooks").removeAttribute("hidden");
    const m=Math.floor(n/2),step=140/n;
    let chart="";
    for(const [i,w] of [a,b].entries()) {
      const left=12+i*169;
      for(let k=0;k<=n;k++) {
        chart+=line(left,13+step*k,left+140,13+step*k,"#83a5b4");
        chart+=line(left+step*k,13,left+step*k,153,"#83a5b4");
      }
      for(let row=0;row<n;row++){
        const x=left+(+w[row]-.5)*step,y=13+(row+.5)*step,r=Math.min(13,step*.26);
        chart+=i ? box(x-r,y-r,r*2,"#f5b6de","#f5b6de",1) : circle(x,y,r,"#bce3f8","#bce3f8");
      }
      chart+=box(left,13,m*step,"#a9ecd2","none",3)+text(left+70,181,w,"#fcfaf4",15);
    }
    drawing("rooks","Words "+a+" and "+b+", with the first "+m+" rows and columns outlined.",chart);
    const p=prefix(a,m,m),q=prefix(b,m,m);
    put("answer","At "+m+m+", ("+p+" + "+q+")/2 = "+half(p+q)+". Bounds "+Math.floor((p+q)/2)+" to "+Math.ceil((p+q)/2)+".");
    const {count,first,tried}=find(n,sites(a,b,false,[]));
    put("search",count+" of "+tried+" permutations meet all the bounds. "+(count?"The first is "+first+".":"No whole placement works."));
  }
  function drawRepairs() {
    const rule=get("allow").value, tokens=rule.split(",");
    const rules=sites(parents[0],parents[1],true,tokens);
    const word=changes[rule] ?? (rule==="+43" || rule==="-25" ? "2631574" : "4137526");
    const {count,tried}=find(7,rules);
    let chart="";
    for(let i=1;i<=7;i++) chart+=text(i*37+12,18,i,"#196e70")+text(12,i*37+17,i,"#196e70");
    const misses=[];
    for(let i=1;i<=7;i++) for(let j=1;j<=7;j++) {
      const id=String(i)+j,h=prefix(word,i,j);
      const x=j*37+12,y=i*37+12;
      const r=rules.find(z=>z.id===id);
      const fails=r && (h<r.lo || h>r.hi);
      if(fails) misses.push(id+" gives "+h+(h<r.lo?" below "+r.lo:" above "+r.hi));
      if(tokens.some(t=>t.slice(1)===id)) chart+=circle(x,y,16,"#196e70");
      if(fails) chart+=box(x-12,y-12,24,"#71426e","#faeaf5");
      chart+=text(x,y+5,h);
    }
    if(Boolean(changes[rule])!==Boolean(count) || Boolean(count)===Boolean(misses.length)) throw Error("Bad repair");
    put("repairOut",(rule ? rule.replaceAll("-","−") : "No changes")+". "+count+" of "+tried+" permutations fit. Testing "+word+".");
    put("failures",misses.length ? misses.join(". ")+".":"All 49 prefix checks pass for this word.");
    drawing("repairBoard","Prefix counts for "+word+". "+get("failures").textContent,chart);
  }
  function drawJoint() {
    const k=integer("k",1,99),x=integer("x",0,k),y=integer("y",0,k);
    const support=get("allowed").value.trim().split(/\s+/);
    const words=["00","01","10","11"];
    function fail(message) {
      put("jointOut",message,true);
      get("jointWeights").parentElement.hidden=true;
      drawing("jointWeights","No admissible joint table","");
      get("other").disabled=true;
    }
    if(!Number.isFinite(k+x+y)) return fail("Use a whole total from 1 to 99 and whole margins from 0 through k.");
    if(support.some(s=>!words.includes(s)) || new Set(support).size!==support.length)
      return fail("Enter distinct allowed labels from 00, 01, 10, 11 separated by spaces.");
    let lo=Math.max(0,x+y-k),hi=Math.min(x,y);
    let route="Before exclusions, "+lo+" ≤ t ≤ "+hi+". ";
    words.forEach((w,j)=>{
      if(!support.includes(w)){
        const p=[x+y-k,y,x,0][j];
        lo=Math.max(lo,p); hi=Math.min(hi,p);
        route+="Empty "+w+" forces "+p+". ";
      }
    });
    if(lo>hi) return fail(route+"No common t exists.");
    const high=get("which").value==="high", t=high ? hi : lo;
    const weights=[k-x-y+t,y-t,x-t,t];
    put("jointOut",route+"Allowed range "+lo+" to "+hi+". Showing t = "+t+". Weights 00, 01, 10, 11 are "+weights.join(", ")+".");
    get("jointWeights").parentElement.hidden=false;
    get("other").disabled=lo===hi;
    put("other",lo===hi?"Unique t":high?"Show smallest t":"Show largest t");
    let chart="";
    weights.forEach((value,j)=>{
      const left=42+84*(j%2),top=20+84*Math.floor(j/2);
      chart+=box(left,top,84,j===3?"#71426e":"#809099",j===3?"#faeaf5":"#fffefb",j===3?3:1);
      chart+=text(left+18,top+20,words[j],"#244d88",13)+text(left+44,top+55,value,"#192b36",24);
      if(!support.includes(words[j])) chart+=line(left+9,top+74,left+74,top+9,"#71426e",2);
    });
    chart+=text(253,67,k-x)+text(253,151,"X = "+x)+text(84,214,k-y)+text(168,214,"Y = "+y)+text(253,214,"k = "+k);
    drawing("jointWeights",get("jointOut").textContent,chart);
  }
  function drawPlan() {
    const index=Number(get("plan").value), digits=plans[index];
    const bars=[0,1,2,3,5,6,4].map(String);
    const col=i=>35+30*i,row=v=>42+bars.indexOf(v)*26;
    let chart="";
    for (const v of bars){
      const incident=edges.map((e,i)=>e.includes(v)?i:-1).filter(i=>i>=0);
      if(incident.reduce((a,i)=>a+Number(digits[i]),0)!==2) throw Error("Broken payment");
      chart+=line(col(incident[0])-6,row(v),col(incident.at(-1))+6,row(v),"#244d88",2);
      chart+=text(11,row(v)+5,v);
    }
    edges.forEach((e,i)=>{
      const x=col(i),last=["35","26","04"].includes(e),color=last?"#71426e":"#192b36";
      chart+=text(x,16,e,color,13)+line(x,row(e[0]),x,row(e[1]),color,digits[i]==="2"?4:1.5);
      for(const v of e) chart+=last?box(x-3.5,row(v)-3.5,7,color,color):circle(x,row(v),3,color,color);
      chart+=text(x,230,digits[i],color,16);
    });
    const atZero=[0,1,8,10].map(i=>digits[i]).join(", ");
    put("payOut","Plan "+(index+1)+" ("+digits+") gives all seven people one unit. At 0 the four digits are "+atZero+".");
    put("cancel","At 01, "+half(+digits[0])+" + "+half(+digits[1])+" + (1 − "+half(+digits[1])+") = "+half(2+Number(digits[0]))+". At 04 the four weights sum to 1.");
    const [a,b,c]=triples[index];
    if(a+b-c!==1) throw Error("Broken triple");
    put("triple","Plan "+(index+1)+" gives "+half(a)+" + "+half(b)+" − "+half(c)+" = 1/2.");
    drawing("bars","In order "+edges.join(", ")+". "+get("payOut").textContent,chart);
  }
  get("seven").onclick=()=>change({wordA:parents[0],wordB:parents[1]});
  get("off").onclick=()=>change({allowed:"01 10"});
  get("other").onclick=()=>change({which:get("which").value==="high"?"low":"high"});
  function gcd(a,b) { return b ? gcd(b,a%b) : a; }
  function frac(a,b) {
    const g=gcd(a,b);
    return b===g ? String(a/g) : a/g+"/"+b/g;
  }
  function drawSlice() {
    const r=integer("length",5,20), d=integer("denom",2,99), a=integer("numer",1,d-1);
    const k=integer("scale",1,99), j=integer("hide",1,r);
    get("lift").disabled=!Number.isFinite(d);
    if(!Number.isFinite(r+d+a+k+j) || gcd(a,d)!==1){
      put("pool","");
      put("slice","Use 5 to 20 readings, 1 ≤ k ≤ 99 and a reduced fraction 0 < a/d < 1 with d ≤ 99. Hide one of the r places.",true);
      return;
    }
    const x=Array(r).fill("0");
    x[j-1]=frac(a*k,d);
    for(let i=0,taken=0;taken<2;i++) if(i!==j-1){x[i]=String(k); taken++;}
    const total=frac((2*d+a)*k,d);
    put("pool","At k = "+k+", "+frac((30*d+a)*k,d)+" − "+28*k+" = "+total+". The missing entry needs "+x[j-1]+".");
    put("slice","At scale "+k+" the total is "+total+". Hide place "+j+". The readings are ("+x.join(", ")+"). All visible readings are integers. "+
      (k%d ? "The full list cannot be integral." : "A whole board exists at this scale."));
  }
  get("lift").onclick=()=>change({scale:get("denom").value});
  function draw() {
    drawRooks();
    drawRepairs();
    drawJoint();
    drawPlan();
    drawSlice();
  }
  for (const field of fields) {
    field.addEventListener("input", draw);
    field.addEventListener("change", () => { draw(); keep(); });
  }
  for (const button of document.querySelectorAll("[data-reset]"))
    button.addEventListener("click", () => change(defaults));
  window.addEventListener("popstate", e => {
    if (e.state) restore(e.state);
    else history.replaceState(snapshot(), "", location.href);
  });
  addEventListener("pageshow", () => restore(history.state ?? defaults));
  if (history.state) restore(history.state);
  else {
    restore(defaults);
    history.replaceState(defaults, "", location.href);
  }
  document.documentElement.classList.add("ready");
})();
