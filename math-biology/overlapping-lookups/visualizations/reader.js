"use strict";
(() => {
  const at = id=>document.getElementById(id);
  const say = (id,text)=>{at(id).textContent=text;};
  const unique = a=>[...new Set(a)];
  const initial = {seeH:false,middleReply:".",second:"A",guess:"",record:"SA",table:"1",start:"C",tail:"GA",missing:true,
    flanks:false,width:"2",law:"uniform",dna:"TCTGAT",count:"4",policy:"keep",shift:0};
  let state=history.state?.windowLab || initial;
  const letters="TCAG", cache=[[""]];
  function words(n) {
    while (cache.length<=n) cache.push(cache.at(-1).flatMap(x=>[...letters].map(d=>x+d)));
    return cache[n];
  }
  function report(x,k="1") {
    let y="";
    for(let i=0;i+2<x.length;i++)
      y+=bioTables[k][16*letters.indexOf(x[i])+4*letters.indexOf(x[i+1])+letters.indexOf(x[i+2])];
    return y;
  }
  const bins = {};
  function index(m,k="1") {
    const key=k+"-"+m;
    if (!bins[key]) {
      const b=new Map();
      for(const x of words(m+2)) {
        const u=report(x,k);
        if(!b.has(u)) b.set(u,[]);
        b.get(u).push(x);
      }
      bins[key]=b;
    }
    return bins[key];
  }
  const possible = (y,k="1")=>index(y.length,k).get(y)||[];
  function opening() {
    const {second,guess}=state, name=second==="A"?"alanine":"proline";
    const x=possible("S"+second)[0];
    for (const [id,i] of [["x11",0],["x12",1],["x13",2],["x22",1],["x23",2]]) say(id,guess?x[i]:"·");
    say("amino",name==="alanine"?"Alanine":"Proline");
    say("answer",guess?((guess===x[1]?"Yes. ":guess+" fails. ")+name[0].toUpperCase()+name.slice(1)+
      " requires "+x.slice(1,3)+". Only "+x.slice(0,3)+" fits serine. Space 2 is "+x[1]+". The last letter is free."):
      "The middle of serine can be C or G. The same base must start the "+name+" codon.");
  }
  function partialRecord() {
    // The first frame is fixed. Compare both intervening starts only when visible.
    const marks="S"+state.middleReply+(state.seeH?"H":".")+"M";
    const xs=possible("S").flatMap(a=>possible("M").map(b=>a+b)).filter(x=>{
      const y=report(x);
      return [...marks].every((v,i)=>v==="." || y[i]===v);
    });
    const common=[...xs[0]].map((c,i)=>xs.every(x=>x[i]===c)?c:"·").join("");
    say("evidenceCount",[...marks].join(" ")+" · "+xs.length+(xs.length===1?" possible word":" possible words"));
    say("evidenceWords",xs.join(" · "));
    say("forced","Shared letters in spaces 1 to 6 · "+common+(xs.length===1?". Every letter is fixed.":". A dot marks a position that can vary."));
  }
  function solve() {
    const y=state.record;
    say("extendedWords","Cross off the first base and the final two in each answer.");
    for(const id of ["steps","ends","solutions"]) say(id,"");
    if (!/^[ACDEFGHIKLMNPQRSTVWY*]{1,40}$/.test(y)) {
      say("found","Enter 1 to 40 printed reply symbols. Use * for stop."); return;
    }
    let xs=[];
    const m=y.length;
    if (m===1) xs=possible(y);
    else {
      const b=[], steps=[];
      for(let i=0;i<m-1;i++) {
        const p=y.slice(i,i+2), pair=possible(p);
        if(!pair.length) {say("found","Impossible pair "+p+" at start "+(i+1)+".");return;}
        if (i && !possible(y.slice(i-1,i+2)).length) {
          say("found","Impossible triple "+y.slice(i-1,i+2)+" at start "+i+". Both pairs occur.");
          const left=unique(possible(y.slice(i-1,i+1)).map(x=>x.slice(1)));
          const right=unique(pair.map(x=>x.slice(0,3)));
          say("steps","Shared triplet from the left → "+left.join(", ")+"\nFrom the right → "+right.join(", "));
          return;
        }
        b.push(pair[0][1]);
        steps.push(p+" → "+b.at(-1)+" in space "+(i+2));
      }
      const left=unique(possible(y.slice(0,2)).map(x=>x[0]));
      const right=unique(possible(y.slice(-2)).map(x=>x.slice(2)));
      xs=left.flatMap(a=>right.map(d=>a+b.join("")+d));
      say("steps",steps.join("\n"));
      say("ends","["+left.join(" / ")+"] + "+b.join("")+" + ["+right.join(" / ")+"]");
    }
    if(!xs.every(x=>report(x)===y)) throw Error("A proposed spelling disagrees with its record");
    say("found",y+" has "+xs.length+(xs.length===1?" spelling.":" spellings."));
    say("solutions",xs.join(" · "));
    if (y==="KRGGGGGGGGGV*") {
      const inside=unique(xs.map(x=>x.slice(1,-2)));
      say("extendedWords",xs.length+" extended words · "+inside.length+
        " original fragment · "+inside.join(" · ")+". Compare the complete list above.");
    }
  }
  function pieces() {
    const {table,start,tail}=state, word=start+"T"+tail;
    const grid=[...at("corner").querySelectorAll("td")];
    ["TTAA","TTAG","TTGA","CTAA","CTAG","CTGA"].forEach((x,i)=>{
      const failed=report(x,table)!=="L*";
      grid[i].textContent=failed?"×":x;
      grid[i].className=(x===word?"chosen ":"")+(failed?"fail":"");
    });
    say("pairOut","Table "+table+". "+word+" gives "+report(word,table)+". "+(report(word,table)==="L*"?"This cell works for L*.":"The corner is missing."));
    say("pieces",["SL*","L*D"].map(y=>y+" → "+possible(y,table).join(", ")).join("\n"));
    const full=possible("SL*D",table);
    say("joined",full.length?"The full report SL*D allows "+full.join(" and ")+".":"No word gives SL*D. Both triples occur, but the join requires CTGA.");
  }
  function gap() {
    const l=state.flanks?"GGC":"",r=state.flanks?"AAG":"";
    const xs=["AATTA","AACTA"].map(x=>l+x+r);
    say("aligned",xs.map(x=>{
      const y=report(x);
      return x+" → "+(state.missing?y.slice(0,l.length+1)+"·"+y.slice(l.length+2):y);
    }).join("\n"));
    say("gapOut",state.missing?"The visible replies agree. Space "+(l.length+3)+" may hold T or C.":
      "I and T distinguish the two words at start "+(l.length+2)+".");
  }
  function histogram() {
    const m=Number(state.width), phase=state.law==="phase";
    const sizes=new Map();
    if(phase){
      const source="TTAACTGA".repeat(3), counts=new Map();
      for(let i=0;i<8;i++){
        const key=report(source.slice(i,i+m+2));
        counts.set(key,(counts.get(key)||0)+1);
      }
      for(const n of counts.values()) sizes.set(n,(sizes.get(n)||0)+1);
    } else {
      for(const xs of index(Math.min(m,5)).values()){
        const n=xs.length;
        sizes.set(n,(sizes.get(n)||0)+4**Math.max(0,m-5));
      }
    }
    const total=phase?8:4**(m+2);
    at("dist").replaceChildren();
    let sum=0;
    for(const n of [1,2,3,4,6,8]) {
      const count=n*(sizes.get(n)||0);
      sum+=count/total*Math.log2(n);
      const div=document.createElement("div"), text=document.createElement("span"),bar=document.createElement("meter"),value=document.createElement("span");
      text.textContent=n+(n===1?" spelling":" spellings");
      value.textContent=String(count);
      bar.max=total; bar.value=count;
      bar.setAttribute("aria-label",count+" of "+total+" inputs with "+text.textContent);
      div.append(text,bar,value);at("dist").append(div);
    }
    say("widthOut",m);
    say("bits",sum.toFixed(6)+" bits remain about the whole word. "+total+(phase?" phases of TTAACTGA.":" independent uniform inputs.")+" Width "+m+".");
    say("explain",phase?(m===1?"One name can be repeated.":m===2?"L* hides TTAA and CTGA.":"The starting phase is now unique."):
      m===1?"One reply leaves up to six spellings.":m===2?"Only RG leaves eight spellings at this width.":
      m<5?"The mean has settled. The end stretches still overlap.":"The distribution is stable. Each new position multiplies every count by four.");
  }
  const first="FILMV CDEPTW AHKNQY GRS";
  function mark(y,scheme,keys) {
    const blocks=scheme.split(" ");
    return [...y].map(v=>v==="*"?"*":keys[blocks.findIndex(b=>b.includes(v))]).join("");
  }
  function decoder() {
    const x=state.dna;
    if(!/^[TCAG]{6}$/.test(x)){
      say("marks","Enter exactly six DNA bases from TCAG.");say("decoded","");say("selector","");return;
    }
    const y=report(x), z=mark(y,first,"tcag");
    const decode=(row,k,next)=>{
      if(k==="*") return next==="c"?"G":"A";
      const order=row==="T"?"tgac":row==="G"?"tacg":"tcag";
      return letters[order.indexOf(k)];
    };
    const t=z[0]==="t";
    const b=t?decode("T",z[1],z[2]):z[1]==="g"?"G":z[1]==="t"?"T":"A/C";
    const row="TG".includes(b)?b:"A/C", target=decode(row,z[2],z[3]);
    say("marks",x+" → "+y+" → "+[...z].join(" "));
    say("selector","Space 2 "+(t?"is T. Use the top row. ":"cannot be T. Use the lower rows. ")+
      "Mark 2"+(z[1]==="*"?" with mark 3":"")+" selects row "+row+" for mark 3. "+
      (z[2]==="*"?"A star followed by "+z[3]:"In that row "+z[2])+" gives "+target+".");
    say("decoded","Space 4 is "+target+". Check the spelling above.");
  }
  function audit() {
    const m=Number(state.count);
    const schemes={free:{2:"AGST DE HKNQY FIL CPRW MV",3:"FLVW ACDHPY KQRS EGT IMN"},
      split:{2:"DE CPTW A HKNQY ILM FV G RS",3:"DE CPTW A HKNQY FILMV GRS"},keep:{}};
    const g=schemes[state.policy][m]||first, size=g.split(" ").length;
    say("blocks",m+" replies · "+({keep:"Unchanged",split:"Split only",free:"Redesign"})[state.policy]+"\n"+g.split(" ").join(" / "));
    const byMark=new Map(), conflict=Array(m+2).fill(null);
    for(const [y,xs] of index(m)) {
      const u=mark(y,g,"01234567");
      if(!byMark.has(u)) byMark.set(u,xs[0]);
      const a=byMark.get(u);
      for(const b of xs) for(let i=0;i<b.length;i++)
        if(a[i]!==b[i] && !conflict[i]) conflict[i]=[a,b,u];
    }
    const pos=conflict.indexOf(null);
    say("audit",size+" groups. "+(pos<0?"No fixed space works.":"Space "+(pos+1)+" works on all "+4**(m+2)+" words."));
    if(pos>=0) say("collision","All "+byMark.size+" grouped records agree internally at the chosen space.");
    else {
      const [a,b,u]=conflict[m-1];
      say("collision","For example "+a+" and "+b+" give "+u+" with groups numbered from 0. They differ in space "+m+".");
    }
  }
  function periodic() {
    const pair=["CTGAA","CAAAA"].map(x=>x.slice(state.shift)+x.slice(0,state.shift));
    say("cycle",pair.map(x=>x+" → "+mark(report(x+x.slice(0,2),"2"),"FHLNQ MPRS DEIKVWY ACGT","0123")).join("\n"));
    say("period","Space "+(1+(6-state.shift)%5)+" differs. Repeating both records hides the difference at any length.");
  }
  const inputs=["seeH","middleReply","second","table","start","tail","missing","flanks","width","law","count","policy"];
  function change(delta,replace=false){
    state={...state,...delta};
    for(const id of [...inputs,"dna","record"]){
      const el=at(id);
      if(el.type==="checkbox") el.checked=state[id];
      else el.value=state[id];
    }
    opening();partialRecord();solve();pieces();gap();histogram();decoder();audit();periodic();
    history[replace?"replaceState":"pushState"]({windowLab:state},"",location.href);
  }
  for(const id of inputs) at(id).onchange=()=>{
    const el=at(id);
    change({[id]:el.type==="checkbox"?el.checked:el.value,...(id==="second"?{guess:""}:{})});
  };
  for(const id of ["dna","record"]) {
    const commit=()=>change({[id]:at(id).value.trim().toUpperCase()});
    at(id==="dna"?"decode":"read").onclick=commit;
    at(id).onkeydown=e=>{if(e.key==="Enter") commit();};
  }
  for(const el of document.querySelectorAll("[data-report]")) el.onclick=()=>change({record:el.dataset.report});
  at("other").onclick=()=>{
    const x=at("dna").value.trim().toUpperCase();
    change({dna:/^[TCAG]{6}$/.test(x)?x.slice(0,3)+(x[3]==="G"?"A":"G")+x.slice(4):x});
  };
  for(const k of ["C","G"]) at("guess"+k).onclick=()=>change({guess:k});
  at("clearEvidence").onclick=()=>change({seeH:false,middleReply:"."});
  at("clearGuess").onclick=()=>change({guess:""});
  at("shift").onclick=()=>change({shift:(state.shift+1)%5});
  at("origin").onclick=()=>change({shift:0});
  document.querySelector(".reset").onclick=()=>change(initial);
  window.addEventListener("popstate",e=>change(e.state?.windowLab||state,true));
  window.addEventListener("hashchange",()=>change(history.state?.windowLab||state,true));
  change(state,true);
  const toggle=document.querySelector(".rail .labels");
  toggle.title=toggle.getAttribute("aria-label");
  toggle.removeAttribute("aria-label");
  document.documentElement.classList.add("ready");
})();
