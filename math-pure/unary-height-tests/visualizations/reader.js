"use strict";
(() => {
  // Only remove the paper version after every instrument has initialized.
  try {
    const lab = heightLab;
    const {frac, bits} = lab;
    const get = id => document.getElementById(id);
    const all = selector => [...document.querySelectorAll(selector)];
    const put = (id,s) => { get(id).textContent = s; };
    const hide = (id,h=true) => { get(id).hidden = h; };
    const on = (id,f) => { get(id).addEventListener("click",f); };
    const quarter = v => frac(v,4);
    const calls = (a,b) => a+" + "+b+" = "+(a+b)+" calls";
    const yes = bit => bit ? "yes" : "no";
    const bounds = pair => "["+pair.join(", ")+"]";
    const zero = {cursor:0,pick:"",searched:false,layered:false};
    const original = {
      axis:"columns",word:"pair",order:"z",direction:"AB",mesh:2,rounds:2,
      sheets:[lab.choices.A,lab.choices.B],open:false, ...zero,
      slope:2,divided:false,p:2,t:2,q:-1,s1:1,s2:2,measured:false
    };
    let state = original;
    let draft = null;
    const name = s => `<b class="${s.toLowerCase()}">${s}</b>`;
    const pressed = (el,value) => el.setAttribute("aria-pressed",String(value));
    const set = (id,v) => { get(id).value = String(v); };
    const options = {
      word:"word",order:"order",direction:"direction",mesh:"mesh",
      rounds:"rounds",slope:"slope",prime:"p",multiplier:"t",threshold:"q","depth-a":"s1","depth-b":"s2"
    };
    const editors = ["u1","u2","v1","v2"];
    const scalarFields = ["prime","threshold","multiplier","depth-a","depth-b"];
    let depthDraft = null;
    const sheetNames = s => {
      const same = ([a,b],[c,d]) => a===c && b===d;
      if (!same(s.sheets[0],lab.choices.A)) return "Custom sheets";
      if (same(s.sheets[1],lab.choices.B)) return "Original sheets";
      return same(s.sheets[1],lab.choices.apart) ? "Disjoint preset" : "Custom sheets";
    };
    const setting = s => (s.word === "pair" ? "Pair, "+s.order+" first" : "Sum and cut")+
      " · "+s.direction[0]+" → "+s.direction[1]+" · "+sheetNames(s);
    const player = (s,spec,which,layer=false) =>
      lab.reader(spec,s.sheets[s.direction[which] === "A" ? 0 : 1],layer);
    function drawOpening(mode) {
      const {N,E}=lab.axes(mode);
      const diag=mode==="diagonal", f=mode==="fibre";
      const what = diag ? "sum" : "occupied column";
      const number = r => f ? r.fibre+" over zero" : r.image+" "+what+(r.image===1 ? "" : "s");
      put("north-count",number(N));
      put("east-count",number(E));
      put("n-alt","N. Two filled squares on the left edge. "+number(N)+".");
      put("e-alt","E. Two filled disks on the lower edge. "+number(E)+".");
      get("north-line").setAttribute("d",diag ? "M36 20Q119 33 140 121":"M36 20 Q82 72 36 121");
      get("north-extra").setAttribute("visibility",diag ? "visible" : "hidden");
      all(".band").forEach(node => node.setAttribute("visibility", f ? "visible" : "hidden"));
      all("[data-axis]").forEach(btn => pressed(btn,btn.dataset.axis===mode));
      put("dot-question",diag ? "Do the sums x + y give both 0 and 1, modulo two?" :
        f ? "Are there two filled dots in the strip at zero?" : "Do the filled dots occupy both columns?");
      put("dot-replies",`N says ${yes(N.bit)}. E says ${yes(E.bit)}. ` +
        (N.bit&&!E.bit ? "Refusal. The second point is still in the fibre." :
         diag ? "Both images are full. Try the original column at zero." : "The promise survives."));
    }

    function pairText(s,i,flag) {
      const player=s.direction[i];
      return `<span class="bit ${player.toLowerCase()}" aria-label="${player} ${yes(flag)}">${flag?"Y":"N"}</span>`;
    }
    function gridTable(s,spec,res,target,layer) {
      const W=res.ticks.length;
      const a=s.direction[0], b=s.direction[1];
      const top=res.ticks.map(v=>`<th scope="col">${frac(v,s.mesh)}</th>`).join("");
      const rows=res.names.map((entry,i)=>{
        const what=spec.labels[layer ? Math.floor(i/2) : i];
        const cells=res.ticks.map((t,j)=>{
          const c=res.calls[i*W+j];
          if (!c) return '<td class="unread" aria-label="Not yet asked">·</td>';
          const note=`${entry} at ${frac(t,s.mesh)}. ${a} ${yes(c.a)}, ${b} ${yes(c.b)}${c.breaks ? ". Refusal." : "."}`;
          return `<td class="${c.breaks?"refusal":""}" data-slot="${c.index}" aria-label="${note}" title="${note}"><span class="bits">${pairText(s,0,c.a)}${pairText(s,1,c.b)}</span>${c.breaks?'<small>fail</small>':""}</td>`;
        }).join("");
        return `<tr><th scope="row">${entry}<small>${what}</small></th>${cells}</tr>`;
      }).join("");
      const legend=`<p class="legend">In each cell read ${name(a)} then ${name(b)}. Y means yes, N means no. A dot is an unasked position. “Fail” marks a refusal.</p>`;
      const wrap=`<div class="scroll" role="region" tabindex="0" aria-label="Thresholds and paired replies. Scroll sideways to see further ticks."><table class="trace-table"><thead><tr><th scope="col">Entry / q</th>${top}</tr></thead><tbody>${rows}</tbody></table></div>`;
      const host=get(target+"-table");
      const at=host.querySelector(".scroll")?.scrollLeft || 0;
      host.innerHTML=legend+wrap;
      const strip=host.querySelector(".scroll");
      strip.scrollLeft=at;
      const focusSlot = res.calls.length===res.length ? res.first?.index : res.calls.length;
      if (focusSlot) {
        const next=strip.querySelector(`[data-slot="${focusSlot}"]`);
        const box=next.getBoundingClientRect();
        const ring=strip.getBoundingClientRect();
        const left=ring.left+strip.querySelector("th").offsetWidth;
        if (box.right>ring.right) strip.scrollLeft+=box.right-ring.right+2;
        else if (box.left<left) strip.scrollLeft+=box.left-left-2;
      }
    }
    function report(s,spec,res,target,layer=false) {
      const a=s.direction[0], b=s.direction[1], n=res.calls.length;
      const labelling=layer ? "Layer test · " : "";
      let message, explanation;
      if (res.first) {
        const c=res.first;
        message=`Refusal at position ${c.index} · ${c.name} at ${frac(c.n,c.k)}`;
        explanation=`${a} said yes and ${b} said no. `+
          (layer ? `The shift in the probe question is ${frac(c.n-c.k,c.k)}. ` : "")+
          "This witnesses a broken promise. No interval is issued.";
      } else if (res.interval) {
        message=`All ${n} positions pass · Δ in ${bounds(res.interval)}`;
        explanation=`Δ means H(${a}) − H(${b}) for this expression. `+
          (layer?"Two probes per entry give the factor 2. ":"")+
          `Every ${a} yes survives on ${b} at these ticks. ${b} may have extra yeses.`;
      } else if (n) {
        const c=res.calls[n-1];
        message=`${c.name} at ${frac(c.n,c.k)} · ${a} ${yes(c.a)}, ${b} ${yes(c.b)}`;
        explanation="No refusal so far. The remaining positions are unchecked.";
      } else {
        message="Start with "+res.names[0]+" at "+frac(res.ticks[0],s.mesh)+".";
        explanation="Choose a prediction or go straight to the questions.";
      }
      if (n>0 && !layer && s.pick && (res.first||res.interval)) {
        const outcome=res.first ? res.first.name[0] : "pass";
        explanation+=outcome===s.pick ? " Your prediction holds." : " Your prediction misses this case.";
      }
      put(target+"-result",labelling+message);
      put(target+"-detail",n+" of "+res.length+" positions per sheet · "+calls(n,n)+". "+explanation);
      gridTable(s,spec,res,target,layer);
    }

    function drawGrid(s,spec) {
      const res=lab.grid(spec,player(s,spec,0),player(s,spec,1),s.mesh,false,s.cursor);
      const sum=s.word==="sum";
      get("order").disabled=sum;
      get("order").closest("label").hidden=sum;
      put("plan-note",setting(s)+` · d = ${spec.d}, m = ${spec.m}. ${res.names.length} entries × ${res.ticks.length} ticks = ${res.length} positions per sheet. `+
        (s.open ? "Answer key open." : "Planes covered.")+
        (sum?" Read the sum, then its cut.":""));
      all("[data-pick]").forEach(btn=>{pressed(btn,btn.dataset.pick===s.pick); btn.disabled=s.cursor>0;});
      get("step").disabled=get("run").disabled=res.calls.length===res.length;
      get("clear").disabled=s.cursor===0 && !s.pick;
      report(s,spec,res,"grid");
    }
    function squareDiagram(label,key) {
      const head=key.V.map(mask=>`<th scope="col">${bits(mask)}</th>`).join("");
      const body=key.rows.map((row,i)=>`<tr><th scope="row">${bits(lab.U[i])}</th>` +
        row.map(z=>`<td class="${z?"":"zero"}">${bits(z)}</td>`).join("")+"</tr>").join("");
      return `<div class="scroll" tabindex="0" role="region" aria-label="Sixteen binary sums on ${label}"><table class="square-table"><caption>Rows x · columns y · entries x + y</caption><thead><tr><th>x / y</th>${head}</tr></thead><tbody>${body}</tbody></table></div>`;
    }
    function ledger(s,spec,label,idx) {
      const K=lab.key(spec,s.sheets[idx]);
      const vals=K.values.map(quarter);
      const probe=lab.lifted(K.entries[0]);
      const doubled=probe.twice.map(t=>t.join("")).join(", ");
      return `<article class="sheet-key ${label.toLowerCase()}-side">
        <h3>${name(label)} · ${s.sheets[idx].join(" and ")}</h3>${squareDiagram(label,K)}
        <p><b>${K.outputs.length} distinct sums × ${K.overZero.length} framed ${K.overZero.length===1?"zero":"zeros"} = 16.</b> The overlap has dimension ${lab.rank(K.overZero.length)}.</p>
        <p>Common strings &nbsp; <code>${K.overZero.map(bits).join(", ")}</code></p>
        <dl><dt>F</dt><dd>${vals.slice(0,spec.d).join(", ")}</dd><dt>G</dt><dd>${vals.slice(spec.d).join(", ")}</dd>
        <dt>H</dt><dd>${quarter(K.height)}</dd><dt>Total</dt><dd>${quarter(K.total)}</dd><dt>Excess</dt><dd>${quarter(K.defect)} · ${K.defect?"U extends outside V":"U lies in V"}</dd></dl>
        <details>
          <summary>Check the two F1 probes</summary>
          <p>Double modulo four · <code>${doubled}</code></p>
          <p>First residues · <code>${probe.levels[0].join(", ")}</code>. Halve every even tuple before reducing again.</p>
          <p>Second residues · <code>${probe.levels[1].join(", ")}</code></p>
          <p>The two weights are ${probe.weights.map(quarter).join(" and ")}. Subtract one from their sum to get ${vals[0]}.</p>
        </details></article>`;
    }
    function drawPlanes(s,spec) {
      hide("key",!s.open);
      put("reveal",s.open ? "Cover the planes" : "Reveal the planes");
      get("reveal").setAttribute("aria-expanded",String(s.open));
      if (!s.open) {
        get("keys").replaceChildren();
        put("cost-result","");
        put("editor-status",setting(s)+". Planes covered. Reveal them to inspect or edit the two generators per sheet.");
        return;
      }
      const expanded=all("#keys details").map(item=>item.open);
      get("keys").innerHTML=ledger(s,spec,"A",0)+ledger(s,spec,"B",1);
      all("#keys details").forEach((item,i)=>{item.open=Boolean(expanded[i]);});
      const a=lab.key(spec,s.sheets[0]),b=lab.key(spec,s.sheets[1]);
      const diff=(s.direction==="AB"?1:-1)*(a.height-b.height);
      put("cost-result",setting(s)+". Direct count gives Δ = "+quarter(diff)+". "+
         "The combined height is "+quarter(a.total)+" on both sheets.");
      const values=draft ?? s.sheets.flat();
      editors.forEach((id,i)=>set(id,values[i]));
      put("editor-status","The open answer key uses the applied generators. Return to the observer’s desk to ask new questions.");
    }

    function drawSearch(s,spec) {
      put("search-plan",setting(s)+` · ${spec.names.length} entries · final width ${frac(1,2**s.rounds)}.`);
      const log=get("search-log");
      if (!s.searched) {
        log.textContent="Predict which thresholds will be passed on. The search uses its own bracket and round count.";
        return;
      }
      const R=lab.bisect(spec,player(s,spec,0),player(s,spec,1),s.rounds);
      const rows=R.rows.map(r=>{
        const steps=r.steps.map(t=>`<span class="ask">${t.q} ${yes(t.bit)}</span>`).join(" → ") || "No calls";
        const pass=r.reply===null ? "Skip" : `${r.lo} · ${yes(r.reply)}`;
        return `<tr><th scope="row">${r.name}</th><td>${steps}</td><td>[${r.lo}, ${r.hi}]</td>
                <td class="${r.reply===false?"refusal":""}">${pass}</td></tr>`;
      }).join("");
      const result=R.first ? `Refusal on ${R.first.name} at ${R.first.lo}. No estimate.` :
        `${s.rounds ? "All requests pass" : "Prior bounds only"} · Δ in ${bounds(R.interval)}.`;
      log.innerHTML=`<p class="status">${result}</p><p>${R.source} calls to ${name(s.direction[0])} and ${R.target} to ${name(s.direction[1])}. The full transcript includes any calls after the first refusal.</p>
        <div class="scroll" tabindex="0" role="region" aria-label="Bisection transcripts"><table class="search-table">
          <thead><tr><th>Entry</th><th>Ask ${name(s.direction[0])}</th><th>Bracket</th><th>Pass to ${name(s.direction[1])}</th></tr></thead>
          <tbody>${rows}</tbody></table></div>`;
    }
    const showPairs = list => list.map(t=>"("+t.join(",")+")").join(" ");
    function drawLayers(s,spec) {
      put("layer-plan",setting(s)+` · ${2*spec.names.length} probes × ${s.mesh+1} ticks = ${2*spec.names.length*(s.mesh+1)} positions per sheet.`);
      hide("layer-log",!s.layered);
      if (s.layered) {
        const r=lab.grid(spec,player(s,spec,0,true),player(s,spec,1,true),s.mesh,true);
        report(s,spec,r,"layer",true);
      } else {
        for (const id of ["layer-result","layer-detail","layer-table"]) get(id).replaceChildren();
      }
      const R=lab.slope(s.slope);
      put("slope-pairs",`c = ${s.slope} · ${showPairs(R.pairs)}`);
      hide("divisions",!s.divided);
      if (!s.divided) { get("divisions").replaceChildren(); return; }
      const rows=R.rows.map(r=>`<tr><th scope="row">${r.mod}</th>
       <td>${showPairs(r.current)}</td><td>${showPairs(r.residues)}</td><td>${r.weights.map(quarter).join(", ")}</td></tr>`).join("");
      const parts = fields => "("+fields.map(quarter).join(", ")+")";
      const eq = R.coord.every((v,i)=>v===R.layer[i]);
      get("divisions").innerHTML=`<p class="status">Coordinates first ${parts(R.coord)}. Layers first ${parts(R.layer)}.</p>
       <p>Both total −3. ${eq ? "The parts agree in this example." : "The parts differ. The identity concerns the sum."}</p>
       <div class="scroll" tabindex="0" role="region" aria-label="Successive layers for the selected slope">
        <table class="layer-table"><thead><tr><th>Modulus</th><th>Active channel</th><th>Modulo two</th><th>Weights</th></tr></thead><tbody>${rows}</tbody></table>
       </div><p>Read the last coordinate and then the first over zero. Each free binary choice on both active channels contributes 2/4. The other channels add zero. Add each column and subtract two from each result for depth two. For the coordinate split, use the pairs modulo four before reducing them.</p>`;
    }

    function drawDepth(s) {
      if (depthDraft) {
        for (const [id,v] of Object.entries(depthDraft)) set(id,v);
        put("scalar-setup","Settings changed. Measure to check the new case.");
        hide("scalar-reading");
        hide("ambient-reading");
        return;
      }
      hide("scalar-reading",!s.measured);
      hide("ambient-reading",!s.measured);
      if (!s.measured) {
        put("scalar-setup","Choose a prime, a multiplier and two depths. Predict which pair will separate.");
        put("scalar-reading","");
        put("ambient-reading","");
        return;
      }
      const r=lab.scalar(s.p,s.t,s.s1,s.s2,s.q);
      put("scalar-setup",`p = ${s.p} · t = ${frac(s.t)} · v = ${r.v} · q = ${frac(s.q,2)} · depths ${s.s1}, ${s.s2}`);
      get("scalar-reading").innerHTML=`<p><b>Both systems</b> · strict threshold ${frac(s.q,2)}</p><dl>
        <dt>Sum</dt><dd>${frac(r.sum)} · ${yes(r.yes[0])}${2*r.sum===s.q?" (tie)":""}</dd>
        <dt>Cut</dt><dd>${frac(r.cut)} · ${yes(r.yes[1])}${2*r.cut===s.q?" (tie)":""}</dd></dl>`;
      const rows=r.records.map((m,i)=>`<dt>${name(i?"B":"A")} · s = ${i?s.s2:s.s1}</dt><dd>(${m}, ${m})</dd>`).join("");
      const different=r.records[0]!==r.records[1];
      const hint=s.s1===s.s2 ? "The depths coincide." :
        `The first distinguishing power of ${s.p} has exponent ${Math.min(s.s1,s.s2)+1}.`;
      get("ambient-reading").innerHTML=`<p><b>Kernel length, image loss</b></p>
        <dl>${rows}</dl><p>${different?"The records differ.":"The records tie."} ${hint}</p>`;
    }

    function render(s) {
      for (const [id,field] of Object.entries(options)) set(id,s[field]);
      const spec=lab.plan(s.word,s.order);
      drawOpening(s.axis);
      drawGrid(s,spec);
      drawPlanes(s,spec);
      drawSearch(s,spec);
      drawLayers(s,spec);
      drawDepth(s);
    }
    function editError(str="") {
      put("edit-error",str);
    }
    function commit(changes,clearDraft=false,jump="") {
      if (clearDraft) { draft=null; editError(); }
      if ("measured" in changes) { depthDraft=null; put("scalar-error",""); }
      const next={...state,...changes};
      const url=jump ? "#"+jump : location.href;
      if (JSON.stringify(state)!==JSON.stringify(next) || (jump && location.hash!==url))
        history.pushState({lab:next},"",url);
      state=next;
      render(state);
      if (jump) {
        get(jump).focus({preventScroll:true});
        get(jump).scrollIntoView({block:"start"});
      }
    }

    all("[data-axis]").forEach(btn=>btn.onclick=()=>commit({axis:btn.dataset.axis}));
    on("again",()=>commit({axis:"columns"}));
    for (const id of ["word","order","direction","mesh"]) {
      get(id).onchange=()=>{
        const value=id==="mesh"?Number(get(id).value):get(id).value;
        // A different expression, direction or order changes all three transcripts.
        commit({...(id==="mesh"?{cursor:0,pick:"",layered:false}:zero),[id]:value});
      };
    }
    all("[data-pick]").forEach(btn=>btn.onclick=()=>commit({pick:btn.dataset.pick}));
    on("step",()=>commit({cursor:state.cursor+1}));
    on("run",()=>commit({cursor:lab.plan(state.word,state.order).names.length*(2*state.mesh+1)}));
    on("clear",()=>commit({cursor:0,pick:""}));
    on("reveal",()=>commit({open:!state.open},true));
    on("challenge",()=>commit({...zero,word:"sum",direction:"BA",mesh:2,rounds:2,
      sheets:original.sheets,open:false},true,"compare"));
    on("preset",()=>commit({...zero,sheets:original.sheets,open:false},true));
    on("third",()=>commit({...zero,sheets:[lab.choices.A,lab.choices.apart],open:false},true));
    for (const id of editors) get(id).oninput=()=>{
      draft=editors.map(name=>get(name).value);
      editError("Pending edits. Results still use the applied planes.");
    };
    on("cancel-edit",()=>{draft=null;editError();drawPlanes(state,lab.plan(state.word,state.order));});
    function applyPlanes() {
      const fields=editors.map(name=>get(name).value);
      const sheets=[fields.slice(0,2),fields.slice(2)];
      for (let i=0;i<2;i++) {
        try {lab.plane(...sheets[i]);}
        catch (e) {
          editError((i?"B":"A")+". "+e.message+" Neither plane changed.");
          get(editors[2*i]).focus();
          return;
        }
      }
      commit({...zero,sheets,open:false},true);
      get("reveal").focus();
      get("planes").scrollIntoView({block:"start"});
      put("editor-status",setting(state)+". Both planes applied and covered. The three transcripts are clear.");
    }
    on("apply",applyPlanes);
    for (const id of editors) get(id).onkeydown=e=>{if (e.key==="Enter") { e.preventDefault(); applyPlanes(); }};
    get("rounds").onchange=()=>commit({rounds:Number(get("rounds").value),searched:false});
    on("bisect",()=>commit({searched:true}));
    on("layer-run",()=>commit({layered:true}));
    get("slope").onchange=()=>commit({slope:Number(get("slope").value),divided:false});
    on("divide",()=>commit({divided:true}));

    function measure(square=false) {
      const p=Number(get("prime").value);
      const input=get("multiplier").value.trim();
      const t=square ? p*p : (/^[+-]?\d+$/.test(input)?Number(input):NaN);
      const s1=Number(get("depth-a").value),s2=Number(get("depth-b").value),q=Number(get("threshold").value);
      try {lab.scalar(p,t,s1,s2,q);}
      catch (e) {
        put("scalar-error",e.message);
        get("multiplier").focus();
        return;
      }
      commit({p,t,q,s1,s2,measured:true});
    }
    on("measure",()=>measure());
    on("squared",()=>measure(true));
    on("initial-depth",()=>commit({p:2,t:2,q:-1,s1:1,s2:2,measured:false}));
    get("multiplier").onkeydown=e=>{if(e.key==="Enter") { e.preventDefault(); measure(); }};
    for (const id of scalarFields) {
      get(id).oninput=()=>{
        depthDraft=Object.fromEntries(scalarFields.map(name=>[name,get(name).value]));
        put("scalar-error","");
        drawDepth(state);
      };
    }
    document.querySelector(".rail .reset").onclick=()=>commit(original,true);
    function restore(newState) {
      draft=null; depthDraft=null; editError(); put("scalar-error","");
      if (newState) state=newState;
      else history.replaceState({lab:state},"",location.href);
      render(state);
    }
    restore(history.state?.lab);
    window.addEventListener("popstate",e=>{
      if (e.state?.lab) restore(e.state.lab);
      else history.replaceState({lab:state},"",location.href);
    });
    window.addEventListener("hashchange",()=>{
      if (!history.state?.lab) history.replaceState({lab:state},"",location.href);
    });
    window.addEventListener("pageshow",e=>{if(e.persisted) restore(history.state?.lab);});
    window.addEventListener("beforeprint",()=>{
      const s=state;
      const data=get("measured-data");
      data.replaceChildren();
      const item=(title,value)=>{
        const term=document.createElement("dt");
        term.textContent=title;
        const desc=document.createElement("dd");
        desc.textContent=value;
        data.append(term,desc);
      };
      const text=id=>get(id).textContent;
      const changed=JSON.stringify(s)!==JSON.stringify(original) || Boolean(depthDraft);
      hide("snapshot",!changed);
      if (!changed) return;
      item("Opening",text("dot-question")+" "+text("dot-replies"));
      item("Sheets",text("plan-note"));
      if (s.open) {
        item("Generators","A · "+s.sheets[0].join(" and ")+"\nB · "+s.sheets[1].join(" and ")+
          "\n"+text("cost-result")+(draft?" Unapplied edits excluded.":""));
      }
      item("Grid, k = "+s.mesh,text("grid-result")+"\n"+text("grid-detail"));
      if (s.searched) item(s.rounds+" rounds",text("search-plan")+"\n"+get("search-log").querySelector(".status").textContent);
      if (s.layered) item("First layer",text("layer-result")+"\n"+text("layer-detail"));
      if (s.divided) item("Modulo four",text("slope-pairs")+"\n"+get("divisions").querySelector(".status").textContent);
      if (s.measured && !depthDraft) {
        const r=lab.scalar(s.p,s.t,s.s1,s.s2,s.q);
        item("Depth",text("scalar-setup")+"\nSum "+frac(r.sum)+" · "+yes(r.yes[0])+
          " / cut "+frac(r.cut)+" · "+yes(r.yes[1])+"\nKernel and loss on A and B · "+
          r.records.map(m=>"("+m+", "+m+")").join(" and "));
      } else if (depthDraft) item("Depth","Unmeasured changes. No result.");
    });
    window.addEventListener("afterprint",()=>{
      hide("snapshot");
      get("measured-data").replaceChildren();
    });
    document.documentElement.classList.add("ready");
  } catch (error) {
    document.documentElement.classList.remove("ready");
    console.warn("The instruments could not initialize. Use the paper exercises.",error);
  }
})();
