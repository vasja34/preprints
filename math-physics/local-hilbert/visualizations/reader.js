"use strict";
(() => {
  // Until all instruments are ready, the complete first reading stays on the page.
  if (typeof CARDS === "undefined" || CARDS.questions?.length !== 6 ||
      CARDS.rows?.length !== 7 || CARDS.directions?.length !== 3) return;
  const $ = id => document.getElementById(id);
  const text = (id, value) => { $(id).textContent = value; };
  const attr = (id, key, value) => $(id).setAttribute(key, String(value));
  const warn = (id, bad) => $(id).classList.toggle("bad", bad);
  const bits = (x,k=2) => Array.from({length:k}, (_,i) => (x>>i)&1);
  const word = (x,k=2) => bits(x,k).join("");
  const matrix = (x,k=2) => bits(x,k*k).join("").match(new RegExp(".{"+k+"}","g")).join(" / ");
  function parity(x) {
    let answer=0;
    while(x) { answer^=1; x &= x-1; }
    return answer;
  }
  function gcd(a,b) {
    while(b) [a,b]=[b,a%b];
    return a;
  }
  function ratio(a,b) {
    const d = gcd(Math.abs(a),b);
    return String(a/d)+(b===d?"":"/"+b/d);
  }
  const cardVotes = step => CARDS.questions.map(mask => parity(step & mask));
  function row(cells, heading=false) {
    const tr = document.createElement("tr");
    cells.forEach((value,i) => {
      const item = document.createElement(heading||i===0?"th":"td");
      if(heading) item.scope = "col";
      else if(!i) item.scope = "row";
      item.textContent=value;
      tr.append(item);
    });
    return tr;
  }
  function markBit(button, state) {
    const set = (state>>Number(button.dataset.bit))&1;
    button.setAttribute("aria-pressed",String(!!set));
    button.textContent=String(set);
  }
  const start = Object.freeze({
    card:0, move:1, x:1, y:3, order:2, test:1,
    radius:"1", denom:"8", side:"128",
    d0:"25", d1:"20", d2:"32", d3:"18", d4:"34",
    reveal:false, vector:1, direction:0, transposed:false, objective:0
  });
  const readingIds=["d0","d1","d2","d3","d4"];
  function showCards(s) {
    document.querySelectorAll(".bits button").forEach(b => markBit(b,s[b.dataset.field]));
    const vote=cardVotes(s.move), ones=vote.reduce((x,y)=>x+y);
    const which=vote.flatMap((v,i)=>v?[i+1]:[]).join(", ")||"none";
    const determinant = ((s.move&1)&(s.move>>3)) ^ ((s.move>>1)&(s.move>>2)&1);
    const kind = !s.move ? "No move. Select a cell." : determinant ?
      (s.move===9?"Partner move.":"Rank two. Outside the short tests.") : "Legal rectangle.";
    const before=cardVotes(s.card).join(""), after=cardVotes(s.card^s.move).join("");
    text("transition", "Card "+matrix(s.card)+" → "+matrix(s.card^s.move)+" · answers "+before+" → "+after);
    text("decision",kind+" Changed answers "+which+". Squared length "+ones+"/3 = "+ratio(ones,3)+". Partner squared length 6/3 = 2.");
    text("sign-desc",kind+" Change row "+vote.join("")+". Partner row 111111. Each change costs one third in squared length.");
    text("svg-move",s.move===1?"Flip a":"Move");
    text("svg-step", ones+" changes ÷ 3 = "+ratio(ones,3));
    for(const [i,a] of vote.entries()) {
      attr("disc-"+i,"fill",a?"#97dbff":"none");
      attr("vote-"+i,"fill",a?"#112f40":"#fcfaf4");
      text("vote-"+i,a);
    }
  }

  // Build the partitions, not just the answer on one word.
  function showSphere(s) {
    $("x").selectedIndex=s.x;
    $("y").selectedIndex=s.y;
    const a=s.card, b=a^s.move;
    const answer=(m,x,y)=>x^parity(m&y)^(parity((m>>2)&y)<<1);
    text("word","Card "+matrix(a)+" gives "+word(answer(a,s.x,s.y))+". Card "+matrix(b)+
      " gives "+word(answer(b,s.x,s.y))+" on x = "+word(s.x)+", y = "+word(s.y)+".");
    const codes=new Set(), lines=[];
    for(let x=0;x<4;x++) for(let y=0;y<4;y++) {
      const u=answer(a,x,y),v=answer(b,x,y);
      codes.add(4*u+v);
      const tr=row([x,y,u,v].map(t=>word(t)));
      if(s.x===x && s.y===y) {
        tr.className="here";
        tr.setAttribute("aria-current","true");
        tr.firstChild.textContent="• "+word(x);
      }
      lines.push(tr);
    }
    $("wordTable").replaceChildren(...lines);
    const r=({4:0,8:1,16:2})[codes.size], common=2-r;
    const strip=$("sharing");
    for(const [i, spans] of [...strip.children].entries()) {
      for(const [j,part] of [...spans.querySelectorAll("span")].entries()) {
        part.className=j<common?"joint":(i===0?"a":"b");
        part.textContent=j<common?"shared":"private "+(i===0?"A":"B");
      }
    }
    attr("sharing","aria-label",common+" common and "+r+" private bits on each side");
    text("fibres",codes.size+" joint answers · "+16/codes.size+
      (codes.size===16?" word":" words")+" each. Shared bits "+common+
      ". Private bits per side "+r+". At radius 1 the squared distance is "+r+".");
  }

  function showTests(s) {
    const k=s.order, n=1<<k, controls=$("testGrid");
    $("order").value=String(k);
    if(controls.dataset.k!==String(k)) {
      controls.dataset.k=k;
      controls.replaceChildren();
      for(let i=0;i<k*k;i++) {
        const button=document.createElement("button");
        button.type="button"; button.dataset.field="test"; button.dataset.bit=i;
        button.setAttribute("aria-label","Question row "+(1+Math.floor(i/k))+" column "+(i%k+1));
        controls.append(button);
      }
    }
    for(const button of controls.children) markBit(button,s.test);
    let killed=0,fixed=0,votes=0,kept=0,identity=0;
    const list=[];
    for(let i=0;i<k;i++) identity|=1<<(i*k+i);
    for(let u=0;u<n;u++) {
      let bu=0;
      for(let i=0;i<k;i++) if((u>>i)&1) bu^=(s.test>>(k*i))&(n-1);
      if(!bu) killed++;
      if(bu===u) fixed++;
      if(!u) continue;
      let changes=0;
      for(let v=1;v<n;v++) if(parity(v&u)) {
        kept++; changes+=parity(v&bu);
      }
      votes+=changes;
      list.push(row([word(u,k),word(bu,k),!bu?"killed":(bu===u?"fixed":"other"),changes+" / "+n/2]));
    }
    $("probeTable").replaceChildren(...list);
    const hit=parity(s.test&identity), theta=n*(n+2)/8;
    text("testText","Question "+matrix(s.test,k)+" · diagonal "+(hit?"changes":"preserves")+" the answer.");
    text("nullities","N = "+n+" · killed n₀ = "+killed+" · fixed n₁ = "+fixed);
    text("probeEq",n+" × ("+n+" − 1 − "+killed+" + "+fixed+") / 4 = "+votes+
      (votes===1?" change among ":" changes among ")+kept+(kept===1?" kept move.":" kept moves."));
    text("cutoff",(hit?"Diagonal detected. Minimum required votes "+theta+".":"No diagonal change. No minimum is required of this question.")+
      " For this size the bound on the mean of squared partner lengths is "+kept+"/"+theta+
      " = "+ratio(kept,theta)+" at unit cap.");
  }

  function positive(id,s,zero=false) {
    const input=$(id), value=Number(s[id]);
    input.value=String(s[id]);
    const ok=/^[0-9]+$/.test(s[id]) && value<=Number(input.max) && (zero||value>0);
    input.setAttribute("aria-invalid",String(!ok));
    return ok?value:null;
  }
  function showBudget(s) {
    const r=positive("radius",s), d=positive("denom",s), k=positive("side",s);
    const bad=!(r&&d&&k);
    warn("limitResult",bad);
    $("limitGraphic").hidden=bad;
    $("enough").disabled=$("boundary").disabled=!(r&&d);
    if(bad) {
      text("limitInput","No length comparison.");
      text("limitResult","Choose whole numbers in the indicated ranges. This calculator cannot use that input.");
      return;
    }
    const edge=2*r*r, required=edge*d*d;
    text("limitInput","δ = "+r+" · τ = "+ratio(1,d)+" · k = "+k);
    const status=required<k?"The step is strictly below threshold.":
       required===k?"Equality is inconclusive.":"The step is too large for this promise.";
    text("limitResult","Step² = "+ratio(edge,k)+". Threshold² = "+ratio(1,d*d)+". Partner² = "+edge+
       ". "+status+" First certified order "+(required+1)+".");
    const x=280/Math.sqrt(k), y=280/(Math.sqrt(edge)*d);
    attr("shortBar","d","M106 15h"+x); attr("shortTip","cx",106+x);
    attr("limitBar","d","M106 53h"+y); attr("limitTip","d","M"+(106+y)+" 45v16");
  }

  function showAxes(s) {
    const data=readingIds.map(id=>positive(id,s,true));
    $("reveal").textContent=s.reveal?"Cover both signs":"Reveal both signs";
    $("reveal").setAttribute("aria-expanded",String(s.reveal));
    const display=(msg,failed=false)=>{text("axesAnswer",msg);warn("axesAnswer",failed);};
    $("reveal").disabled=data.includes(null);
    if(data.includes(null)) {
      text("axesData","No squared tuple.");
      display("Use whole squared distances in the displayed range.",true);
      return;
    }
    const [radius,...ds]=data;
    const [p,n,q,m]=ds.map(d=>radius+1-d);
    const residual=4*radius-p*p-q*q;
    text("axesData","Squared tuple ("+data.join(", ")+"). Positive-end replies "+ratio(p,2)+
      " and "+ratio(q,2)+". Unchecked remainder "+ratio(residual,4)+".");
    if(!s.reveal) {
      display("Predict whether the negative ends balance. The remainder alone cannot settle membership.");
      return;
    }
    const replies="Replies ("+ratio(p,2)+", "+ratio(n,2)+"), ("+ratio(q,2)+", "+ratio(m,2)+"). ";
    if(p+n!==0 || q+m!==0) {
      display(replies+"Rejected. Pair "+(p+n!==0?"1":"2")+" does not cancel. Stop before using the remainder.",true);
    } else if(residual<0) {
      display(replies+"Impossible exact tuple. Both pairs balance, yet the residual is negative.",true);
    } else {
      display(replies+"Both sums vanish. Squared residual "+radius+" − "+ratio(p*p,4)+" − "+ratio(q*q,4)+" = "+
        ratio(residual,4)+". "+(residual?"Outside. Nearest coordinates ":"On the plane at ")+
        "("+ratio(p,2)+", "+ratio(q,2)+").");
    }
  }

// Columns are the images of 1, 2 and 4. The masks do not change on transposition.
  function applyColumns(cols,u) {
    return cols.reduce((z,x,i)=>z^(((u>>i)&1)?x:0),0);
  }
  function transpose(cols) {
    return [0,1,2].map(i=>cols.reduce((z,c,j)=>z|(((c>>i)&1)<<j),0));
  }
  function longHit(cols,step) {
    return step.reduce((answer,u,i)=>answer^((applyColumns(cols,u)>>i)&1),0);
  }
  function listVotes(cols,display) {
    return CARDS.rows.reduce((total,[a,b,c,d,e,f,g],i)=>{
      const image=applyColumns(cols,i+1);
      const hits=arr=>arr.reduce((z,j)=>z+parity(j&image),0);
      return total+(display?3*hits([b,c,d])+2*hits([e,f,g]):hits([a,a,b,c,d]));
    },0);
  }
  const reports = new Map();
  function report(transposed) {
    if(reports.has(transposed)) return reports.get(transposed);
    const directions=CARDS.directions.map(d=>transposed?transpose(d):d);
    let violations=0,ties=0,cap=0;
    for(let i=0;i<512;i++) {
      const b=[i&7,(i>>3)&7,i>>6];
      const lower=directions.reduce((z,t)=>z+6*longHit(b,t),0);
      const actual=listVotes(b,false);
      if(actual<lower) violations++;
      if(actual===lower) ties++;
    }
    for(let i=1;i<8;i++) for(let j=1;j<8;j++) {
      const step=bits(j,3).map(b=>b*i);
      cap=Math.max(cap,listVotes(step,true));
    }
    const data={directions,cap,violations,ties,long:directions.map(d=>listVotes(d,true))};
    reports.set(transposed,data);
    return data;
  }
  function showFamily(s) {
    $("vector").value=String(s.vector);
    $("direction").selectedIndex=s.direction;
    attr("transpose","aria-pressed",s.transposed);
    text("transpose",s.transposed?"Restore original targets":"Transpose targets");
    const {directions,cap,violations,ties,long}=report(s.transposed);
    const pattern=directions[s.direction], image=applyColumns(pattern,s.vector);
    const masks=CARDS.rows[s.vector-1].slice(1);
    const scores=masks.map(m=>parity(image&m));
    const f=scores[0]+scores[1]+scores[2], g=scores[3]+scores[4]+scores[5];
    text("listInput",(s.transposed?"Transposed":"Original")+" columns ["+pattern.join(", ")+"] · "+
      ["X","Y","(X + Y)"][s.direction]+(s.transposed?"ᵀ":"")+"("+s.vector+") = "+image+
      ". Count masks sharing an odd number of bits with "+image+".");
    $("voteTable").tHead.replaceChildren(row(["Mask",...masks],true));
    $("voteTable").tBodies[0].replaceChildren(row(["Hit",...scores]),row(["Copies",3,3,3,2,2,2]));
    text("rowTotal","3 × "+f+" + 2 × "+g+" = "+(3*f+2*g)+" votes in this row.");
    text("checkLong","Long votes "+long.join(", ")+". Largest short count "+cap+" over 49 steps.");
    text("checkShort","Upper test on all 512 questions · "+violations+" violations, "+ties+" ties.");
    const small=[2,2,0];
    const traces=directions.map(target=>longHit(small,target));
    const required=traces.reduce((z,a)=>z+a,0);
    const count=listVotes(small,false);
    $("shortTable").tBodies[0].replaceChildren(...CARDS.rows.map(([a,b,c,d],j)=>{
      const masks=[a,a,b,c,d], q=applyColumns(small,j+1);
      return row([j+1,masks.join(" "),q,masks.reduce((z,m)=>z+parity(q&m),0)]);
    }));
    text("shortCase","Partner hits "+traces.join(", ")+". The row sum "+count+
      (count<6*required?" falls short of ":" covers ")+"6 × "+required+" = "+6*required+".");
    warn("shortCase", count<6*required);
    warn("listResult",violations>0);
    text("listResult",violations?"Rejected. The fixed lists cannot certify the transposed targets. Transpose the input of the original recording to recover the same optimum.":
      "The two bounds agree. Every partner can cost "+long[0]+"/"+cap+" = "+
      ratio(long[0],cap)+" in squared distance, strictly below 2.");
  }
  // The first fifteen powers of X form a cycle. Rotate Bu back to the slot of u.
  // Recheck short steps as well as the three targets on each change of drawing.
  function showFour(s) {
    $("objective").selectedIndex=s.objective;
    const w = s.objective===0 ? [2,2,1,0,1,0,2,0,2,2,3,0,3,2,2] :
      [17,17,1,0,1,0,17,0,17,17,18,0,18,17,17];
    const extra = s.objective===1 ? [7,14,15,13] : [6,12,11,5];
    const cycle=[1,2,4,8,3,6,12,11,5,10,7,14,15,13,9];
    const scale=s.objective===0?96:696;
    const charges=Array.from({length:16},(_,y)=>w.reduce((a,b,j)=>a+b*parity(y&(j+1)),0));
    const tally=cols=>cycle.reduce((z,u,i)=>{
      const bu=applyColumns(cols,u);
      return z+(bu?charges[cycle[(cycle.indexOf(bu)-i+15)%15]]:0);
    },s.objective===0?0:30*longHit(cols,extra));
    const targets=[[1,2,4,8],[2,4,8,3],[3,6,12,11]].map(tally);
    const sum=targets.reduce((a,b)=>a+b,0);
    let failures=0, largest=0;
    for(let u=1;u<16;u++) for(let j=1;j<16;j++) {
      const v=tally(bits(j,4).map(x=>x*u));
      if(v>scale) failures++;
      largest=Math.max(largest,v);
    }
    text("costFour","Squared costs "+targets.join(", ")+" divided by "+scale+
      ". Mean "+ratio(sum,3*scale)+". Minimum "+ratio(Math.min(...targets),scale)+".");
    text("capFour",failures?"Rejected. "+failures+" short moves fail. On [5, 0, 0, 0] the numerator is "+
      tally([5,0,0,0])+" > "+scale+".":"Accepted. All 225 short moves pass. Largest numerator "+largest+".");
    warn("capFour", failures>0);
  }
  let state={...start};
  function render() {
    showCards(state);
    showSphere(state);
    showTests(state);
    showBudget(state);
    showAxes(state);
    showFamily(state);
    showFour(state);
  }
  function write(replace=false) {
    history[replace?"replaceState":"pushState"]({cards:{...state}},"",location.href);
  }
  function read(data) {
    if(data?.cards) state={...start,...data.cards};
    else write(true);
    render();
  }
  function change(changed) {
    if(Object.keys(changed).every(key=>state[key]===changed[key])) return;
    state={...state,...changed};
    render();
    write();
  }
  function useReadings(values) {
    change({...Object.fromEntries(readingIds.map((id,i)=>[id,String(values[i])])),reveal:false});
  }
  const act=(id,fn)=>$(id).addEventListener("click",fn);
  const boundary=()=>2*Number(state.radius)**2*Number(state.denom)**2;
  try {
    read(history.state);
    document.querySelector(".rail .reset").addEventListener("click",()=>change(start));
    document.querySelector("main").addEventListener("click",e=>{
      const b=e.target.closest("button[data-field]");
      if(!b) return;
      const key=b.dataset.field;
      change({[key]:state[key]^(1<<Number(b.dataset.bit))});
    });
    act("next",()=>change({move:2}));
    act("whole",()=>change({move:15}));
    act("pair",()=>change({move:9}));
    act("reset",()=>change({card:0,move:1,x:1,y:3}));
    act("sphereTop",()=>change({move:1}));
    act("sphereDiag",()=>change({move:9}));
    for(const id of ["x","y","direction","objective"]) {
      $(id).addEventListener("change",()=>change({[id]:$(id).selectedIndex}));
    }
    $("vector").addEventListener("change",()=>change({vector:Number($("vector").value)}));
    $("order").addEventListener("change",()=>change({order:Number($("order").value),test:1}));
    act("testTop",()=>change({test:1}));
    act("testClear",()=>change({test:0}));
    act("testRow",()=>change({test:(1<<state.order)-1}));
    act("testId",()=>{
      let test=0;
      for(let i=0;i<state.order;i++) test|=1<<(i*(state.order+1));
      change({test});
    });
    for(const id of ["radius","denom","side",...readingIds]) {
      const numeric=$(id);
      numeric.addEventListener("input",()=>change({[id]:numeric.value,
        ...(readingIds.includes(id)?{reveal:false}:{})}));
    }
    act("boundary",()=>change({side:String(boundary())}));
    act("enough",()=>change({side:String(boundary()+1)}));
    act("scaleReset",()=>change({radius:start.radius,denom:start.denom,side:start.side}));
    act("flatCase",()=>useReadings([25,20,32,18,34]));
    act("liftCase",()=>useReadings([29,24,36,22,38]));
    act("badCase",()=>useReadings([25,20,34,18,34]));
    act("freshCase",()=>useReadings([30,35,27,21,41]));
    act("reveal",()=>change({reveal:!state.reveal}));
    act("transpose",()=>change({transposed:!state.transposed}));
    act("familyReset",()=>change({direction:0,transposed:false,vector:1,objective:0}));
    addEventListener("popstate",e=>{
      read(e.state);
      // History can restore native form values after the event.
      requestAnimationFrame(render);
    });
    addEventListener("hashchange",()=>{if(!history.state?.cards) write(true);});
    addEventListener("pageshow",()=>requestAnimationFrame(render));
    document.documentElement.classList.add("ready");
  } catch(error) {
    document.documentElement.classList.remove("ready");
    console.error("The interactive controls could not start. Use the written examples.",error);
  }
})();
