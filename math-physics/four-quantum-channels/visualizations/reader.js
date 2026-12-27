"use strict";
(() => {
  const el=id=>document.getElementById(id);
  const all=s=>Array.from(document.querySelectorAll(s));
  const html=(id,markup)=>{if(el(id).innerHTML!==markup) el(id).innerHTML=markup;};
  const text=(id,value)=>{el(id).textContent=String(value);};
  const panel=(type,summary,rest="")=>`<div class="note ${type}"><strong>${summary}</strong>${rest?"<br>"+rest:""}</div>`;
  const table=(heads,rows,name)=>`<table aria-label="${name}"><thead><tr>${heads.map(h=>`<th scope="col">${h}</th>`).join("")}</tr></thead><tbody>${rows.map(row=>`<tr>${row.map((v,i)=>i?`<td data-title="${heads[i]}"><span>${v}</span></td>`:`<th data-title="${heads[i]}" scope="row"><span>${v}</span></th>`).join("")}</tr>`).join("")}</tbody></table>`;
  const code=x=>`<code>${x}</code>`;
  try {
    const {range,bits,digits,tick,names,listed,questions,addresses,fraction,coinRow,letter,
      factors,flags,formulas,scan,route,rank,alternative,stability}=ClockMath;
    const randomMap=()=>listed[Math.floor(Math.random()*listed.length)];
    const seven=["0100","0101","0110","0111","1100","1101","1111"];
    const sheet=["0100","0101","1010","0111","1100","1111","1101"];
    const fourteen=addresses.filter((_,i)=>i!==1).flat();
    const defaults={
      question:{start:0,end:5,coin:1},
      pairs:{level:8,twoCoin:2,pi:2,pa:0,pj:3,pb:1},
      carry:{board:8,prefix:0,follow:0,step:0},
      columns:{map:"H",column:5},
      ranks:{size:8,prime:2,threshold:1,slot0:5,slot1:5,slot2:0,slot3:0,omit:"ab",rankMap:"B"},
      identify:{secret:randomMap(),asked:[],shown:false},
      addresses:{chosen:fourteen},
      independence:{w1:0,w2:3},limits:{lambda:25}
    };
    const fresh=()=>Object.assign({},...Object.values(defaults));
    const flipText=n=>fraction(n,4);
    const setLimit=(id,n)=>Array.from(el(id).options).forEach(opt=>{
      opt.disabled=Number(opt.value)>=n; opt.hidden=opt.disabled;
    });
    function trip(s) {
      let a=s.end,i=s.start;
      const counts=[],descs=[],masks=[];
      for (const r of [0,1]) {
        const {mask,ways,wins}=coinRow(a,i,3,s.coin);
        counts.push(wins); masks.push(mask);
        const trip=bits(i)+"→"+bits(a);
        text("trip"+r,trip); text("chance"+r,wins+"/64");
        const moves=digits(mask).map(b=>b?"Flip":"Stay");
        for (const j of range(3)) {
          text("op"+r+j,moves[j]); text("ways"+r+j,ways[j]);
          el("tile"+r+j).setAttribute("fill",moves[j]==="Stay"?"#a9eadb":"#ffcabe");
        }
        descs.push(`${trip} needs ${moves.join(", ")} and wins ${wins} of 64.`);
        a=tick(a,8); i=tick(i,8);
      }
      const ticket=n=>n===1?" ticket":" tickets";
      text("perWindow",`${s.coin} flip${ticket(s.coin)} and ${4-s.coin} stay${ticket(4-s.coin)} per switch`);
      text("ticketDesc",descs.join(" "));
      const changes=["left","middle","right"].filter((_,j)=>masks[0][j]!==masks[1][j]);
      const win=counts[0]===counts[1]?"Tie on this trip":(counts[0]>counts[1]?"Before wins":"After wins");
      text("answer",`${win}. ${counts[0]}/64 → ${counts[1]}/64. ${changes.length?"Required action changed on "+changes.join(", "):"The same pattern is required"}.`);
    }
    function productText(q,k,map,coin) {
      const nums=factors(map,q,k,coin);
      return code(q.join(""))+" &nbsp; "+nums.map(flipText).join(" × ")+" = <b>"+fraction(nums.reduce((a,b)=>a*b),4**k)+"</b>";
    }
    function scanPanel(map,k,coin) {
      const r=scan(map,k,coin);
      const txt=`${r.bad} of ${r.total} entries fail · ${r.ordinary} of ${4**k} ordinary trips fail`;
      let result="Every comparison ties on this dial.";
      if (r.first) result="First failure, order abij<br>"+productText(r.first.q,k,map,coin)+"<br>"+productText(r.first.next,k,map,coin);
      if (map==="T") result+=" Excluded by complete positivity.";
      if (k===2 && coin===2) result+=" Three bits are needed to reject this flip.";
      return panel(r.bad||map==="T"?"warn":"pass",txt,result);
    }
    function paired(s) {
      const k=s.level===8?3:2;
      let q=[s.pa,s.pb,s.pi,s.pj];
      const rows=[],wins=[];
      for (const t of ["Before","After"]) {
        const [a,b,i,j]=q;
        const f=coinRow(a,i,k,s.twoCoin),g=coinRow(b,j,k,s.twoCoin);
        const w=f.mask===g.mask?f.wins:0;
        rows.push([t,code(bits(i,k)+"→"+bits(a,k))+"<br>"+code(bits(j,k)+"→"+bits(b,k)),
          code(f.mask)+"<br>"+code(g.mask),fraction(w,4**k)]);
        wins.push(w); q=q.map(x=>tick(x,s.level));
      }
      html("together",table(["Tick","Trips","Masks","Entry"],rows,"Two trips in binary")+
        panel(wins[0]===wins[1]?"":"warn",`${s.level} labels · flip chance ${flipText(s.twoCoin)}`,
        `Joint ticket counts ${wins[0]} → ${wins[1]} out of ${4**k}. ${wins[0]===wins[1]?"This address ties.":"This address rejects the shift."}`));
      html("pairScan",scanPanel("X",k,s.twoCoin));
    }
    function moves(s) {
      const rows=route(s.board,s.prefix), selected=rows[s.step], moved=rows.at(-1).row;
      const word=x=>s.board===8?bits(x):x.toString(3).padStart(2,"0");
      el("prefix").disabled=s.board!==8;
      const seq=rows.slice(0,s.step+1).map(x=>[x.title,code(word(x.row[s.follow])),x.row[s.follow]]);
      const row=selected.row.map((x,i)=>`<div class="${i===s.follow?"active":""}">${word(i)}<br>↓<br><b>${word(x)}</b></div>`).join("");
      const done=s.step===rows.length-1;
      for(const id of ["prev","next","finish"]) document.querySelector('[data-action="'+id+'"]').disabled=id==="prev"?s.step===0:done;
      const final=done?"Moved labels "+moved.map((x,i)=>x!==i?word(i):"").filter(Boolean).join(", ")+". All others return.":"Read down each column from the start to this step.";
      html("route",`<p>${s.board===8?"Binary cube · prefix "+bits(s.prefix,2):"Ternary square"} · Step ${s.step} of ${rows.length-1} · <b>${selected.title}</b></p><div class="strip ${s.board===9?"nines":""}">${row}</div>`+
        table(["Move","Word","Number"],seq,"Route of the selected word")+panel(done?"pass":"",final));
    }
    function duplicate(s) {
      const x=bits(s.column,4),v=letter(s.map,digits(x)),w=letter(s.map,[0,0,0,0]);
      const before=v*v*w, after=v*w*w;
      const rows=digits(x).map((b,i)=>["abij"[i],code(b+'<span class="before">'+b+"</span>0"),code(b+'<span class="after">0</span>0')]);
      const values=`T(${x}) = ${flipText(v)} &nbsp; w = ${flipText(w)}`;
      const products=`(${flipText(v)})² × ${flipText(w)} = ${fraction(before,64)}<br>${flipText(v)} × (${flipText(w)})² = ${fraction(after,64)}`;
      html("arrays",`<p>${names[s.map]} · ${values}</p>`+table(["Slot","Duplicate","Replace"],rows,"Four equalities before and after replacing a column")
        +panel(before===after?"":"warn",before===after?"Products tie here":"Different products on the same ties",products));
      html("mapScan",scanPanel(s.map,3));
    }

function ranks(s) {
      const q=[s.slot0,s.slot1,s.slot2,s.slot3];
      const valid=s.size>=3 && s.threshold>0;
      const classify=bool=>valid?(bool?"low":"high"):"same rank";
      const entries=flags(q).map((same,i)=>{
        const {cells,h,tail}=rank(s.size,same?1:2,s.threshold);
        const pair=questions[i],labels=[...pair].map(l=>q["abij".indexOf(l)]);
        return [pair+" · "+labels.join(","),cells.join(" + "),h.toFixed(5),tail.toFixed(8)+"<br>"+classify(same)];
      });
      const outputs=formulas(q,s.size);
      el("omit").disabled=!valid;
      document.querySelector('[data-action="changeB"]').disabled=s.size<7;
      const split=range(s.size).map(x=>{
        const same=x===q[0]||x===q[1];
        return `<span class="${same?"alone":"other"}">${x}</span>`;
      }).join("");
      const reason=s.threshold===0?"At zero every rank is 1/2.":"With two words both partitions are discrete.";
      html("readings",`<p><b>Prime ${s.prime} · t = ${s.threshold} · (${q.join(", ")})</b></p>
        <p>Pair ab · Each solid border singles out a word. All dashed words form one group.</p><div class="cells">${split}</div>`+
        table(["Pair","Sizes","H, nats","Rank ≈"],entries,"Joint questions in the order ai, bj, ij, ab")+
        (valid?panel("pass","Entries from the four readings",listed.map((name,i)=>names[name]+" "+outputs[i]).join(" · ")):
          panel("warn","No rank decoder",reason+" No equality flags were used.")));
      if(valid) {
        const examples={ai:["0101","0121",0],bj:["0101","0102",0],ij:["0011","0012",3],ab:["1100","1200",2]};
        const [u,v,idx]=examples[s.omit];
        const row=w=>[code(w),flags(digits(w)).map((x,i)=>questions[i]===s.omit?"·":classify(x)).join(" / "),formulas(digits(w),s.size)[idx]];
        html("omission",table(["abij","ai / bj / ij / ab",names[listed[idx]]],[row(u),row(v)],"Two addresses with one reading omitted")+
          panel("warn","Hiding "+s.omit+" loses information.","The remaining three readings match. So do aj and bi."));
      } else html("omission",panel("warn","The omission test needs m ≥ 3 and t > 0.",reason));
      const r=scan(s.rankMap),c=r.collision;
      const info=`${names[s.rankMap]} · m = 8, t = 1, prime ${s.prime}. ${r.boxCount} boxes used in ${r.total} entries.`;
      const collision=c?`${digits(c.code).map(bit=>bit?"low":"high").join(", ")}<br>${productText(c.q,3,s.rankMap)}<br>${productText(c.next,3,s.rankMap)}`:"Each occupied box has one common product.";
      html("bucket",panel(c?"warn":"pass",info,collision));
    }
    function questionsAsked(s) {
      const actual=s.secret;
      const left=document.querySelector('[data-action="left"]'),right=document.querySelector('[data-action="right"]');
      const first=s.asked.length>0;
      el("first").disabled=first||s.shown;
      left.disabled=!first||s.asked.includes("0101")||s.shown;
      right.disabled=!first||s.asked.includes("0100")||s.shown;
      document.querySelector('[data-action="reveal"]').disabled=s.shown;
      const value=(m,q)=>letter(m,digits(q));
      const possible=listed.filter(m=>s.asked.every(q=>value(m,q)===value(actual,q)));
      const rows=s.asked.map((q,i)=>[i+1,code(q),flipText(value(actual,q))]);
      const message=possible.length?"Under the promise — "+possible.map(x=>names[x]).join(" or "):"No listed device fits these answers.";
      const mode=actual==="F"?"Trap · the promise is withdrawn":"Four-rule promise";
      let hint="Start with one read. Choose a second only after the answer.";
      if (first) hint=possible.length>1?"Which address separates these choices?":"Check the other branch or reveal the device.";
      if (s.asked.length===3) hint="All three entries are known. Reveal the device.";
      if (s.shown) hint="Device revealed — "+names[actual]+".";
      html("fork",`<p><b>${mode}</b></p>`+(first?table(["Read","Address","Answer"],rows,"Answers received"):"")+
        panel(possible.length===0?"warn":"",message,hint));
    }
    function checks(s) {
      const missing=[];
      addresses.forEach((group,i)=>{
        const present=group.some(q=>s.chosen.includes(q));
        if (!present) missing.push(i);
        const row=el("q"+group[0]).closest(".group");
        row.classList.toggle("miss",!present);
        row.setAttribute("aria-label",`Group ${i+1}, ${present?"covered":"missed"}`);
        group.forEach(q=>{el("q"+q).checked=s.chosen.includes(q);});
      });
      const info=`${s.chosen.length} reads · ${7-missing.length} of 7 groups covered`;
      html("coverage",missing.length?
        panel("warn",info,"Missed groups — "+missing.map(i=>i+1).join(", ")+". Change only group "+(missing[0]+1)+". All other entries agree.")+
        table(["Changed","Mixed","Alternative"],alternative(missing[0]),"A distinct channel agreeing on every selected address"):
        panel("pass",info,s.chosen.length===7?"Minimum. The seven answers determine the whole table.":"Complete. Remove repetitions within a group until seven remain."));
    }
    function sharing(s) {
      const mask=bits(s.w1^s.w2), count=digits(mask).reduce((x,y)=>x+y,0);
      const u=fraction(1,2**count),v=count?"1/2":"1";
      html("share",`<p>Input entry between ${s.w1} and ${s.w2}</p>`+table(["Label","4","2","1"],[["i",...bits(s.w1)],["j",...bits(s.w2)],["Must keep",...digits(mask).map(x=>x?"yes":"–")]],"Positions that must retain a coherence")+
        panel(u===v?"":"warn",count+" unequal positions",`Separate coins retain ${u}. One coin retains ${v}.`));
    }
    function approximate(s) {
      const {pair,defect,den,inBudget}=stability(s.lambda);
      const l=s.lambda?fraction(1,1n<<BigInt(s.lambda)):"0";
      const result=defect===0n?"Exact passage.":inBudget?"Fails exactly. Stability bound applies.":"Fails exactly. Outside the sufficient budget.";
      const where=defect===0n?"All comparisons agree.":`A maximum occurs at ${code(pair.concat(pair).join(""))}.`;
      const extra=inBudget?" Distance to identity is "+l+". Guaranteed upper bound "+fraction(8960n*defect,den)+".":" No conclusion about proximity from this bound.";
      html("bound",panel(inBudget?"pass":"warn",result,`λ = ${l}. Exact defect ${fraction(defect,den)} (about ${(Number(defect)/Number(den)).toPrecision(4)}). ${where}${extra}`));
    }

    let current;
    function render(s) {
      const n=s.level;
      for (const key of ["pa","pb","pi","pj"]) setLimit(key,n);
      for (const key of ["slot0","slot1","slot2","slot3"]) setLimit(key,s.size);
      setLimit("follow",s.board);
      for (const input of all("[data-key]")) {
        input.value=String(s[input.dataset.key]);
        if (input.selectedIndex<0||input.selectedOptions[0].disabled) throw Error("Invalid choice");
      }
      trip(s); paired(s); moves(s); duplicate(s); ranks(s); questionsAsked(s); checks(s); sharing(s); approximate(s);
      current=s;
    }
    // A navigation by fragment also gets a snapshot. Back/Forward restore all sections together.
    const stored=()=>history.state?.clockVersion===1 ? history.state.data : null;
    const snapshot=()=>({clockVersion:1,data:current});
    function save(changes) {
      render({...current,...changes});
      history.pushState(snapshot(),"",location.href);
    }
    function onSelect(e) {
      const key=e.target.dataset.key;
      const value=typeof current[key]==="number"?Number(e.target.value):e.target.value;
      const patch={[key]:value};
      if (key==="size") for (const k of range(4)) patch["slot"+k]=current["slot"+k]%value;
      if (key==="level") for (const k of ["pi","pa","pj","pb"]) patch[k]=current[k]%value;
      if (key==="board") patch.follow=current.follow%value;
      if (key==="board"||key==="prefix") patch.step=0;
      save(patch);
    }
    function click(action,node) {
      const s=current;
      switch (action) {
        case "reset": return save(defaults[node.closest("section").id]);
        case "tick": return save({start:tick(s.start,8),end:tick(s.end,8)});
        case "fair": return save({coin:2});
        case "second": return save({level:8,pi:1,pa:2,pj:4,pb:7});
        case "prev": return save({step:s.step-1});
        case "next": return save({step:s.step+1});
        case "finish": return save({step:route(s.board,s.prefix).length-1});
        case "changeB": return save({slot1:6});
        case "deal": return save({secret:randomMap(),asked:[],shown:false});
        case "trap": return save({secret:"F",asked:[],shown:false});
        case "first": return save({asked:["0000"]});
        case "left": return save({asked:[...s.asked,"0101"]});
        case "right": return save({asked:[...s.asked,"0100"]});
        case "reveal": return save({shown:true});
        case "seven": return save({chosen:seven});
        case "sheet": return save({chosen:sheet});
        case "fourteen": return save({chosen:fourteen});
        case "clear": return save({chosen:[]});
      }
    }
    const initial=stored()||fresh();
    render(initial);
    history.replaceState(snapshot(),"",location.href);
    for (const input of all("[data-key]")) input.addEventListener("change",onSelect);
    for (const input of all(".groups input")) input.addEventListener("change",()=>{
      save({chosen:all(".groups input:checked").map(b=>b.value)});
    });
    for (const b of all("[data-action]")) b.addEventListener("click",()=>click(b.dataset.action,b));
    document.querySelector(".rail .reset").addEventListener("click",()=>save(fresh()));
    addEventListener("popstate",()=>{
      if (stored()) render(stored());
      else history.replaceState(snapshot(),"",location.href);
    });
    // Native history may restore control values after the event. Reconcile them with the snapshot.
    addEventListener("pageshow",()=>render(current));
    addEventListener("hashchange",()=>render(current));
    document.documentElement.classList.add("ready");
  } catch (err) {
    document.documentElement.classList.remove("ready");
    console.warn("The interactive controls are unavailable. Use the printed cases.",err.message);
  }
})();
