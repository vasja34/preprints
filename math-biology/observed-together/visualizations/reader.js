"use strict";
(() => {
  const at = id => document.getElementById(id);
  const say = (id,text) => { at(id).textContent = text; };
  const initial = {n:4,a:2,b:2,t:1,swap:false,flip:false,code:"1",one:"TTA",two:"CTA",start:0,
    table:"1",kind:4,shift:0,pairs:[false,false,false],bins:["3","3","2","1","2","2","2","1"],step:0};
  const spellings = [];
  for (const a of "TCAG") for (const b of "TCAG") for (const c of "TCAG") spellings.push(a+b+c);
  const numbers = [0,1,2];
  for (const id of ["code","table","one","two"]) {
    const choices = ["code","table"].includes(id) ? Object.keys(bioTables) : spellings;
    for (const k of choices) at(id).add(new Option(k,k));
  }
  const rotate = (x,k) => x.slice(k)+x.slice(0,k);
  const lookup = (j,x) => bioTables[j][spellings.indexOf(x)];
  const track = (j,x) => numbers.map(i=>lookup(j,rotate(x,i))).join("");
  const pair = (s,i) => s[i]+s[(i+1)%3];
  const sum = v => v.reduce((a,b)=>a+b,0);
  let state = history.state?.bio || initial;

  function cells() {
    const {n,a,b,t} = state;
    const lo = Math.max(0,a+b-n), hi = Math.min(a,b);
    for (const k of "nabt") {
      const el = at(k);
      el.min = k==="t" ? lo : +(k==="n");
      el.max = k==="n" ? 12 : k==="t" ? hi : n;
      el.value = state[k];
      say(k+k,state[k]);
    }
    const labels = ["neither","dot","stroke","both"];
    const kinds = Array.from({length:n},(_,i)=>+(i<a)+2*+(i<t || (i>=a && i<a+b-t)));
    const h = 98*Math.ceil(n/4), ns = "http://www.w3.org/2000/svg";
    const svg = document.createElementNS(ns,"svg");
    svg.setAttribute("viewBox","0 0 400 "+h);
    svg.setAttribute("role","img");
    svg.setAttribute("aria-label","Cell signals in order. "+kinds.map(k=>labels[k]).join(", "));
    kinds.forEach((k,i)=>{
      const x = 100*(i%4)+50, y = 98*Math.floor(i/4)+49;
      function mark(name,p) {
        const m = document.createElementNS(ns,name);
        for (const key in p) m.setAttribute(key,p[key]);
        svg.append(m);
      }
      mark("rect",{x:x-41,y:y-41,width:82,height:82,rx:20,fill:"white",stroke:"#62597a","stroke-width":2});
      if (k&1) mark("circle",{cx:x-13,cy:y,r:10,fill:"#55369e"});
      if (k&2) mark("line",{x1:x+13,x2:x+13,y1:y-15,y2:y+15,stroke:"#8a365c","stroke-linecap":"round","stroke-width":9});
    });
    at("field").replaceChildren(svg);
    const mixed = a+b-2*t;
    say("answer",(lo===hi ? "Overlap is forced at "+lo : "Overlap can run from "+lo+" to "+hi)+
      ". Both "+t+" · dot alone "+(a-t)+" · stroke alone "+(b-t)+" · neither "+(n-a-b+t)+
      ". Exactly one signal in "+mixed+(mixed===1?" cell.":" cells."));
  }

  function molecules() {
    const {swap,flip,code,one,two,start} = state;
    const lines = swap ? ["A ─── T","G ─── C"] : ["A ─── C","G ─── T"];
    say("strands",(flip ? lines.reverse() : lines).join("\n"));
    say("phaseOut","A/G and C/T. A travels with "+(swap?"T.":"C."));
    for (const id of ["code","one","two","table"]) at(id).value = state[id];
    const xs = [one,two].map(x=>rotate(x,start));
    say("paths",xs.map(x=>numbers.map(i=>{
      const word = rotate(x,i);
      return word+" "+lookup(code,word);
    }).join(" → ")).join("\n"));
    const diff = numbers.find(i=>lookup(code,rotate(xs[0],i))!==lookup(code,rotate(xs[1],i)));
    say("pathOut","Table "+code+". "+(diff===undefined ? "All three replies agree." :
      "The first difference is at step "+diff+". Steps begin at 0."));
  }

  // Graph vertices on the two sides live in separate namespaces.
  function certify(table,picks) {
    if (!picks.length) return "No pair chosen. Four-copy exchanges defeat a guarantee on this row.";
    const i = picks.length===1 ? picks[0] : picks.find(k=>picks.includes((k+1)%3));
    let edges = spellings.map(word=>{
      const t = track(table,word);
      return ["left "+pair(t,i),"right "+(picks.length===1 ? t[(i+2)%3] : pair(t,(i+1)%3))];
    });
    while (edges.length) {
      const deg = new Map();
      for (const u of edges.flat()) deg.set(u,1+(deg.get(u)||0));
      const k = edges.findIndex(e=>e.some(u=>deg.get(u)===1));
      if (k<0) break;
      edges.splice(k,1);
    }
    return edges.length ? (64-edges.length)+" of 64 edges removed. A cycle remains. No guarantee for all mixtures." :
      "64 of 64 edges removed. This choice determines every mixture of counts on this row.";
  }

  function grid(id,head,rows) {
    const table = document.createElement("table");
    const top = table.createTHead().insertRow();
    for (const s of head) {
      const th = document.createElement("th");
      th.scope = "col"; th.textContent = s; top.append(th);
    }
    const body = table.createTBody();
    for (const row of rows) {
      const tr = body.insertRow();
      for (const item of row) tr.insertCell().textContent = item;
    }
    at(id).replaceChildren(table);
  }

  function mixtures() {
    const {kind,table,pairs,shift} = state;
    const sides = kind===4 ? [["TTT","TCC","CTC","CCT"],["TTC","TCT","CTT","CCC"]]
                           : [["TTG","CAG"],["TAG","CTG"]];
    const bags = sides.map(xs=>xs.map(x=>rotate(x,shift)));
    const replies = bags.map(xs=>xs.map(x=>track(table,x)));
    const picks = numbers.filter(i=>pairs[i]);
    numbers.forEach(i=>{at("p"+i).checked = pairs[i];});
    grid("bags",["Table "+table,"Triplets","Replies"],bags.map((xs,i)=>
      [i?"B":"A",xs.join(" "),replies[i].join(" ")]));
    const report = numbers.concat(picks.map(i=>3+i)).map(i=>[i<3?"Single "+i:"Pair "+(i-3),
      ...replies.map(ts=>ts.map(s=>i<3?s[i]:pair(s,i-3)).sort().join(" "))]);
    grid("bins",["Count list","Mixture A","Mixture B"],report);
    const bad = report.find(r=>r[1]!==r[2]);
    say("comparison",bad ? bad[0]+" distinguishes these two mixtures." : "These two reports agree.");
    say("guarantee",certify(table,picks));
  }

  // Derive the six allowed edges directly from the closed set of bins.
  const labels = ["LY","LC","RG","I","T","V","A","E"];
  const active = spellings.map(x=>{
    const t = track(1,x);
    return [x,labels.indexOf(t.slice(0,2)),labels.indexOf(t[2])];
  }).filter(([,a,b])=>a>=0 && b>=0);
  const endpoints = ["TTA","CTA","TTG","CTG","CGG","AGG"].map(x=>active.find(e=>e[0]===x));
  if (active.length!==6 || endpoints.includes(undefined)) throw Error("Inspect the table and the six lines");
  function recover() {
    const {bins,step} = state;
    bins.forEach((v,i)=>{ if (at("bin"+i).value!==v) at("bin"+i).value=v; });
    const residual = bins.map(Number);
    const total = sum(residual.slice(0,3));
    const weights = Array(6).fill(null);
    const show = x=>labels.map((l,i)=>l+" "+x[i]).join(" · ");
    let status = "I occurs on just one line. What does that tell you about TTA?";
    let fail = "";
    if (bins.some(v=>v==="" || !Number.isInteger(+v) || +v<0 || +v>99))
      fail = "Outside this exercise. Each bin needs a whole count from 0 to 99.";
    else if (total!==sum(residual.slice(3))) fail = "Impossible. The two sides have different totals.";
    say("record",fail || "Input · "+show(residual));
    // Read off a leaf and pay the opposite end. The numbers are never read from an answer key.
    const order = [[0,2],[1,2],[2,2],[3,1],[5,2],[4,1]];
    for (let i=0; i<step && !fail; i++) {
      const [index,side] = order[i], e = endpoints[index];
      const leaf=e[side], other=e[3-side], value=residual[leaf], old=residual[other];
      if (old<value) {
        state.step=i+1;
        fail = "Impossible at "+e[0]+". "+labels[leaf]+" needs "+value+" but "+labels[other]+" has only "+old+" left.";
        break;
      }
      weights[index]=value;
      residual[leaf]=0;
      residual[other]-=value;
      status="Step "+(i+1)+". "+labels[leaf]+" forces "+value+" on "+e[0]+". "+labels[other]+
             " falls from "+old+" to "+residual[other]+".";
    }
    if (!fail && step===6) {
      const check = Array(8).fill(0);
      endpoints.forEach(([,a,b],i)=>{ check[a]+=weights[i]; check[b]+=weights[i]; });
      if (residual.some(x=>x!==0) || check.some((x,i)=>x!==+bins[i])) fail="Impossible. The counts fail to reproduce the report.";
      else status+=" Recounted all "+total+" copies. Weights in printed order are "+weights.join(", ")+".";
    }
    grid("edges",["Pair still owed","Triplet","Single still owed","Copies"],endpoints.map(([word,a,b],i)=>
      [labels[a]+" "+(fail&&step===0?"?":residual[a]),word,labels[b]+" "+(fail&&step===0?"?":residual[b]),weights[i]??"—"]));
    say("progress",fail || status);
    at("progress").classList.toggle("error",!!fail);
    at("next").disabled=at("solve").disabled=!!fail || step===6;
    at("prev").disabled=step===0;
  }

  function draw() { cells(); molecules(); mixtures(); recover(); }
  function change(delta,replace=false) {
    state = {...state,...delta};
    state.a = Math.min(state.n,state.a);
    state.b = Math.min(state.n,state.b);
    state.t = Math.min(state.a,state.b,Math.max(0,state.a+state.b-state.n,state.t));
    draw();
    history[replace?"replaceState":"pushState"]({bio:state},"",location.href);
  }
  for (const id of "nabt") at(id).oninput=()=>change({[id]:+at(id).value});
  for (const id of ["one","two","code","table"]) at(id).onchange=()=>change({[id]:at(id).value});
  for (const i of numbers) at("p"+i).onchange=()=>change({pairs:numbers.map(k=>at("p"+k).checked)});
  const presets = {eight:"33212221",changed:"33221221",failed:"33222211",nine:"42313122"};
  for (const id in presets) at(id).onclick=()=>change({step:0,bins:[...presets[id]]});
  labels.forEach((_,i)=>{ at("bin"+i).oninput=()=>change({step:0,bins:labels.map((_,j)=>at("bin"+j).value)}); });
  const actions = {
    separate:()=>({t:0}), together:()=>({t:state.n}), restart:()=>({n:4,a:2,b:2,t:1}),
    swap:()=>({swap:!state.swap}), lines:()=>({flip:!state.flip}), origin:()=>({swap:false,flip:false}),
    turn:()=>({start:(state.start+1)%3}), standard:()=>({code:"1",one:"TTA",two:"CTA",start:0}),
    four:()=>({kind:4,table:"1",shift:0,pairs:initial.pairs}),
    rectangle:()=>({kind:2,table:"15",shift:0,pairs:[true,false,false]}),
    shift:()=>({shift:(state.shift+1)%3}), next:()=>({step:state.step+1}),
    prev:()=>({step:state.step-1}), solve:()=>({step:6}), again:()=>({step:0})
  };
  for (const id in actions) at(id).onclick=()=>change(actions[id]());
  document.querySelector(".reset").onclick=()=>change(initial);
  window.addEventListener("popstate",e=>change(e.state?.bio || state,true));
  window.addEventListener("hashchange",()=>change(history.state?.bio || state,true));
  change(state,true);
  // Keep the accessible name in sync with the visible Labels and Close text.
  const toggle = document.querySelector(".rail .labels");
  toggle.title = toggle.getAttribute("aria-label");
  toggle.removeAttribute("aria-label");
  document.documentElement.classList.add("ready");
})();

