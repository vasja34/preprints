"use strict";
(() => {
  const $ = id => document.getElementById(id);
  const notify = (id, text) => { $(id).textContent = text; };
  const show = (id, markup) => { $(id).innerHTML = markup; };
  const all = selector => [...document.querySelectorAll(selector)];
  if (typeof splittingData !== "object" || !splittingData?.exercises) return;
  const {exercises,changes,examples} = splittingData;
  const initial = () => Object.assign({}, ...Object.values(exercises));
  let s = initial();
  const fields = all("[data-field]");
  const owner = key => Object.keys(exercises).find(group => Object.hasOwn(exercises[group], key));
  // A row is validated before it is used in a mathematical label or a calculation.
  function validate(key, limit=6, allowEmpty=false) {
    const value = s[key];
    if (allowEmpty && value === "") return value;
    if (!value.length || value.length > limit || /[^ABC]/.test(value)) {
      $(key).setAttribute("aria-invalid","true");
      throw new RangeError("Use 1 to " + limit + " cards, just A, B and C. The display limit is local to this experiment.");
    }
    return value;
  }
  function guarded(id, render) {
    try { render(); }
    catch (error) {
      if (!(error instanceof RangeError)) throw error;
      show(id,"<p class=\"err\"></p>");
      $(id).firstChild.textContent = error.message;
    }
  }
  function card(row, cls="") {
    const type = /^A+$/.test(row) ? "a" : /^B+$/.test(row) ? "b" : row === "C" ? "c" : "mix";
    return '<span class="slip ' + type + (cls ? " " + cls : "") + '">' + row + "</span>";
  }
  function chips(word) {
    return '<div class="trail">' + [...word].map(x => card(x)).join("") + "</div>";
  }
  function light(result) {
    return '<span class="light ' + (result ? 'on">on' : 'off">off') + '</span>';
  }
  function table(caption, headings, rows) {
    return "<table><caption>" + caption + "</caption><thead><tr>" +
      headings.map(h => '<th scope="col">'+h+'</th>').join("") +
      "</tr></thead><tbody>" + rows.map(r => "<tr>" + r.map(v => "<td>"+v+"</td>").join("") +
      "</tr>").join("") + "</tbody></table>";
  }
  const label = name => '<p class="eyebrow">' + name + '</p>';
  const result = name => '<p class="result">' + name + '</p>';
  const paragraph = text => "<p>"+text+"</p>";
  function mirror(word) {
    return [...word].map(l => ({A:"B", B:"A", C:"C"})[l]).join("");
  }
  function scan(word, init="C", log=null) {
    let f = init;
    if (log) log.push(["Start", f]);
    for (const l of word) {
      if (l !== "C") {
        if (f === "C") f = l;
        else if (l === f[0]) f += l;
        else f = f.slice(1) || "C";
      }
      if (log) log.push([l, f]);
    }
    return f;
  }
  function copies(recipe, x) {
    return [...recipe].map(l => ({A:x, B:mirror(x), C:"C"})[l]);
  }
  const act = (p,x) => scan(copies(scan(p),scan(x)).join(""));
  function power(row) {
    let form = scan(row), count = 0;
    while (form !== "C") {
      count += form[0] === "A" ? 1 : -1;
      form = form.slice(1) || "C";
    }
    return count;
  }
  const form = n => n === 0 ? "C" : (n > 0 ? "A" : "B").repeat(Math.abs(n));
  function detect(detector, reduced) {
    switch (detector) {
      case "zero": return reduced === "C";
      case "blank": return false;
      case "toggle": return reduced !== "C" && reduced.length % 2 === 1;
      case "first": return reduced === "A";
      case "third": return reduced === "AAA";
      case "quartet": return reduced === "C" || reduced.length % 4 === 0;
      default: throw Error("Unknown detector");
    }
  }
  function trial(d,x,y,z,q) {
    const inner = act(x,y);
    const product = act(d,inner);
    const tested = scan(z,product);
    return {d,inner,product,tested,bit:typeof q === "function" ? q(tested) : detect(q,tested)};
  }
  const actions = {
    split:["C","AB"], take:["BC","B"], finish:["AB","C"],
    absorb:["AC","A"], grow:["A","AC"], growB:["B","BC"]
  };
  const target = () => s.puzzle === "CC" ? "C" : "A";
  function move(name) {
    const word = s.hands.at(-1);
    const reject = note => change({note,warning:true});
    if (name === "erase") return reject("No rule allows erasing a card. You have to trade for another nonempty row.");
    const [need, give] = actions[name];
    let left = word;
    for (const l of need) {
      if (!left.includes(l)) return reject("The trade needs " + need + ". You have " + word + ". Your hand stays the same.");
      left = left.replace(l, "");
    }
    // The last C in the first step stays on the right, as in the drawing.
    const next = name==="take" ? left + give : give + left;
    if (next.length > 6) return reject("This desk shows six cards. This trade is legal on paper. Undo a step to continue here.");
    const note = "Trade " + need + " for " + give + ". " +
      (word === "CC" ? "Now the spare C has a B beside it." :
       next === target() ? "You have the requested card." : "Every card still has a place.");
    change({hands:[...s.hands,next],note,warning:false});
  }
  function desk() {
    const word = s.hands.at(-1), won = word === target();
    show("hand",[...word].map((l,i) => card(l, i===word.length-1 && s.puzzle==="CC" &&
      (s.hands.length===1 || (s.hands.length===2 && word==="ABC")) ? "held" : "")).join(""));
    $("hand").setAttribute("aria-label","Cards on the desk, " + word);
    notify("goal",won ? "You did it. One "+target()+" remains." : "Finish with just one "+target()+".");
    for (const button of all("[data-trade]")) button.disabled = won;
    $("undo").disabled = s.hands.length < 2;
    $("guide").disabled = won;
    notify("different", s.puzzle==="CC" ? "Try AC instead" : "Try CC instead");
    const recent = s.hands.slice(-5).join(" → ");
    const note = s.note || "Pick a move. The underline marks the spare card. This desk holds up to six cards.";
    // Feedback is text, including any spellings from a previous history entry.
    $("move-note").replaceChildren();
    const msg = document.createElement("span");
    msg.className = s.warning ? "err" : "";
    msg.textContent = note;
    $("move-note").append(msg);
    if (s.hands.length > 1) {
      const row = document.createElement("strong");
      row.textContent = (s.hands.length > 5 ? "… " : "") + recent;
      $("move-note").append(document.createElement("br"), row);
    }
  }
  function suggest() {
    const w = s.hands.at(-1);
    if (w.includes("C") && w.includes("B")) return "take";
    if (w.includes("C") && w.includes("A")) return "absorb";
    if (w.includes("A") && w.includes("B")) return "finish";
    return "split";
  }
  function scanDesk() {
    const word = validate("word",12), start = validate("origin",12);
    if (scan(start) !== start) {
      $("origin").setAttribute("aria-invalid","true");
      throw new RangeError("Start at C or enter a run containing only A or only B.");
    }
    const trace = [];
    const end = scan(word,start,trace);
    show("scan-out", label(s.extra ? "Old scan for comparison" : "After each letter") +
      '<div class="trail">'+trace.map(([l,f]) =>
        '<span class="state"><small>'+l+'</small>'+ card(f)+'</span>').join('<span class="arrow">→</span>')+'</div>' +
      (s.extra ? result("One class remains") +
        paragraph("The old scan ends at "+end+". Under the extra rule this row, C and every other nonempty row are interchangeable. Compare AB and AAB.")
        : result("Final form · "+end) +
          paragraph("Start at "+start+". Reading the written row "+word+" gives the same form as reducing "+start+word+" in one go.")));
  }
  function counting() {
    $("prev-step").disabled = $("next-step").disabled = true;
    const seed = validate("seed");
    const rows = [];
    let previous = "C", mark = "C";
    $("prev-step").disabled = s.turns === 0;
    $("next-step").disabled = s.turns === 6;
    rows.push(["Start",card(previous),card(mark)]);
    for (let i=1; i<=s.turns; ++i) {
      previous = scan(seed,previous);
      mark = scan("A",mark);
      rows.push(["Step "+i,card(previous),card(mark)]);
    }
    const note = scan(seed) === "C" ?
      "This input conceals every change. The readings at A separate the devices." :
      s.turns ? "The last step appends "+seed+" to the previous answer. The column at A writes down the whole recipe." :
      "Start with the same zero on every input. Try one change.";
    show("count-out",label("One machine, two test inputs") +
      table("The left labels count your moves.",["Machine","On "+seed,"On A"],rows) +
      paragraph(note) + (s.turns===6 ? paragraph("The display stops at six. The construction goes on.") : ""));
  }
  function recipe() {
    const p=validate("recipe"), data=validate("data"), guess=validate("prediction",6,true);
    const rows=copies(p,data);
    let body=label("Recipe on "+data) + chips(p);
    if (!s.showCopy) {
      show("copy-out",body+paragraph("Start with "+p[0]+". Keep a fresh copy of "+data+" ready for each letter. Predict the first written row.")); return;
    }
    if (guess) body+=paragraph((guess===rows[0] ? "Correct. " : "You wrote "+guess+". ") +
      "The first slot writes "+rows[0]+".");
    let state="C";
    body+=table("The running form starts at C.", ["Slot","Write","Running form"], rows.map((r,i)=>{
      state=scan(r,state);
      return [card(p[i]),card(r),card(state)];
    }));
    show("copy-out",body+result("Final form · "+act(p,data))+
      paragraph("All copies together give "+rows.join(" ")+". Reducing the recipe first gives "+scan(p)+". Acting with this shorter or equal recipe gives the same answer."));
  }
  function boxes() {
    $("open-box").disabled=true;
    notify("open-box","See hidden rows");
    const x=validate("x"), y=validate("y"), z=validate("side");
    const items=["A","B"].map(d=>trial(d,x,y,z,s.detector));
    $("open-box").disabled=!s.readBox;
    notify("open-box",s.showBox ? "Hide calculation" : "See hidden rows");
    const common = label("Both boxes · X "+x+" · Y "+y+" · Z "+z);
    if (!s.readBox) {
      show("box-out", common + result("What will each light say?") +
        paragraph("The first input acts on the second. Keep "+z+" aside until each box has finished. Choose Read both lights to compare.")); return;
    }
    const same = items[0].bit === items[1].bit;
    const hidden = s.showBox ? table("Inside the maker’s calculation",
      ["Table","Product","After "+z,"Light"],
      items.map(t=>[card(t.d),card(t.product),card(t.tested),light(t.bit)])) :
      table("Alternative reports on this trial",["Table","Light"],items.map(t=>[card(t.d),light(t.bit)]));
    let why = same ? "These reports agree. They do not identify the box." :
      "A player who knows this light can distinguish the boxes with this trial.";
    if (s.detector==="toggle" || s.detector==="blank") why += " This detector misses the choice at every setting.";
    if (s.detector==="zero" && scan(z)==="C") why += " Opposite products are zero together.";
    show("box-out",common+hidden+result(same ? "Same reading" : "Different readings")+
      paragraph(why) + (s.showBox ? paragraph("First "+x+" acts on "+y+", giving "+items[0].inner+
      ". Box B swaps the types. Only now is "+z+" added.") : ""));
  }

  function screen(u,v,w,trace=null) {
    const d=scan(v+mirror(u)), k=scan(d+d), r=scan(w+mirror(u));
    function test(p) {
      const image=act(k,p);
      if (trace) trace.push([p,image]);
      return image===r;
    }
    if (test("C")) return true;
    if (k==="C") return false;
    for (let stop=1;stop<=r.length;stop++) {
      const prefix=r.slice(0,stop);
      if (test(prefix) || test(mirror(prefix))) return true;
    }
    return false;
  }
  function along(u,v) {
    const base=power(u), query=power(v);
    const labels=[base-1,base,base+1].map(n=>card(form(n),n===query ? "placed" : ""));
    return '<div class="railmap" role="img" aria-label="Neighbours of '+form(base)+' are '+form(base-1)+' and '+form(base+1)+
      '"><span class="ellipsis">…</span>'+labels.join('<span class="bridge"></span>')+'<span class="ellipsis">…</span></div>'+
      paragraph("At U the two links go to "+form(base-1)+" and "+form(base+1)+". "+
        (Math.abs(base-query)<=1 ? "The outline locates V." : "V lies outside this window.")+" The drawing can be read either way.");
  }
  function pairExperiment() {
    show("pair-detail","");
    const u=validate("u"), v=validate("v"), w=validate("offered",12), side=validate("customSide",6,true);
    if (!s.testPair) {
      show("pair-out",label("Keep both settings fixed")+result("Does "+u+" link to "+v+"?")+
        paragraph("Swap all types in U. Adjoin the result to V. Which letters survive? Test the pair to compare your calculation.")); return;
    }
    const d=scan(v+mirror(u)), k=scan(d+d), r=scan(w+mirror(u)), a=scan(u+"A");
    const good=d==="A" || d==="B", guess=s.edgeGuess;
    const judgement=guess ? ((guess==="yes")===good ? "Correct. " : "Reconsider your guess. ") : "";
    const why=good ? "One A or B remains. Any detectable difference can be seen in one of the complete rows." :
      (d==="C" ? "The settings are the same after trading. Only the anchor itself lights." :
       "A longer run remains. We can build a light that misses both settings.");
    const trail=[];
    const q=x=>screen(u,v,x);
    const bit=screen(u,v,w,trail);
    const settings = [["U",u],["V",v]];
    if (!good) settings.push(["UA",a]);
    if (side) settings.push(["T",side]);
    // The lamp checks the remainder relative to U, not the finished row by itself.
    const traceCell=t=>card(t.tested)+" → "+card(scan(t.tested+mirror(u)))+" "+light(t.bit);
    const samples = settings.map(([name,z])=>{
      const l=trial("A","A","A",z,q), t=trial("B","A","A",z,q);
      return [name+" = "+z,
        traceCell(l),traceCell(t)];
    });
    const method = k==="C" ? "The only possible output is C." :
      "Look for C or whole blocks of "+k+" in either direction. Try C first. Then take the first letter of the reduced row, its first two letters and so on. Try each piece both as written and with its types swapped. Stop at the first match.";
    show("pair-out",label("Remove U by adjoining "+mirror(u))+
      result(v+" · "+mirror(u)+" → "+d)+result((good ? "Link" : "No link")+" · "+scan(u)+" and "+scan(v))+
      paragraph(judgement+why)+along(u,v));
    show("pair-detail",'<div class="twocol"><div>'+label("One fixed light · A,A in both boxes")+
      table("Read each cell as finished row → remainder after undoing U, then the light.",["Setting","Box A","Box B"],samples)+
      paragraph(good ? "Here the doubled-block light is blind everywhere. The pair criterion covers every allowed light." :
      "At the omitted setting UA the boxes differ. The same light misses every input at U and V.")+
      '</div><div>'+label("Inside the light")+
      paragraph("The difference D is "+d+". After doubling it the instruction K is "+k+". "+method)+
      paragraph("Undo U in W. Read "+w+mirror(u)+" to get "+r+".")+
      result("Light on "+w+" · "+light(bit))+
      table("All candidates tried on this W, in order",["Candidate","K acts","Match"],
        trail.map(([p,t])=>[p,t,t===r ? "yes" : "no"]))+"</div></div>");
  }

  function labels() {
    for (const button of all("[data-answer]")) button.setAttribute("aria-pressed", "false");
    notify("maker","See maker’s rule");
    const x=validate("probe",8);
    const model=examples[s.sealed];
    const ask=(left,side)=>trial(model.table,left,"A",side,model.detector).bit;
    const pa=ask(x+"A","C"), pb=ask(x+"B","C"), actual=ask(x,"A");
    const choice = pa===pb ? "tie" : pa===actual ? "A" : "B";
    const why = choice==="tie" ? "Both predictions fit. This one comparison leaves the table open." :
      "The answer at A matches only the prediction for box "+choice+".";
    for (const button of all("[data-answer]")) button.setAttribute("aria-pressed", String(button.dataset.answer===s.choice));
    notify("maker",s.maker ? "Close the box" : "See maker’s rule");
    show("read-out",label("Three indexed readings · Y is A")+
      table("Answers from a single fixed maker",["Input","Setting","Reading","Role"],[
        [x+"A","C",light(pa),"If box A"],[x+"B","C",light(pb),"If box B"],[x,"A",light(actual),"Actual"]])+
      (s.choice ? result(s.choice===choice ? "Correct" : "Check the two predictions") + paragraph(why) :
       paragraph("Which predictions match the last reading? Choose a verdict.")) +
      (s.maker ? '<p class="answer">The maker used box '+model.table+" and a detector where "+model.explanation+
        ". "+why+"</p>" : ""));
  }
  function render() {
    for (const node of fields) {
      const v=s[node.dataset.field];
      if (node.type==="checkbox") node.checked=v;
      else if (node.value!==v) node.value=v;
      node.removeAttribute("aria-invalid");
    }
    desk();
    guarded("scan-out",scanDesk);
    guarded("count-out",counting);
    guarded("copy-out",recipe);
    guarded("box-out",boxes);
    guarded("pair-out",pairExperiment);
    guarded("read-out",labels);
  }
  function remember(replace) {
    history[replace ? "replaceState" : "pushState"]({splitting:s},"");
  }
  function change(patch,replace=false) {
    s=Object.assign({},s,patch);
    render();
    remember(replace);
  }
  function reset(group) { change({...exercises[group]}); }
  function setField(node, replace) {
    const key=node.dataset.field;
    const value=node.type==="checkbox" ? node.checked : node.value;
    if (s[key]===value) return;
    const patch={[key]:value};
    const group=owner(key);
    if (group==="copy") Object.assign(patch,{showCopy:false}, key==="prediction"?{}:{prediction:""});
    if (group==="boxes") Object.assign(patch,{readBox:false,showBox:false});
    if (group==="partners" && !["offered","customSide"].includes(key)) Object.assign(patch,{testPair:false});
    if (group==="labels") Object.assign(patch,{maker:false,choice:""});
    change(patch,replace);
  }
  function activate() {
    // A short self-check protects the static route if the embedded data is damaged.
    if (!examples.desk || !all("[data-preset]").every(button=>changes[button.dataset.preset]) ||
        !all("#sealed option").every(option=>{
          const model=examples[option.value];
          return model && ["A","B"].includes(model.table) &&
            typeof model.explanation==="string" && typeof detect(model.detector,"C")==="boolean";
        }) ||
        !all("#detector option").every(option=>typeof detect(option.value,"C")==="boolean") ||
        !Object.values(changes).every(patch=>!Object.hasOwn(patch,"detector") ||
          typeof detect(patch.detector,"C")==="boolean") ||
        act("BAA","BB")!=="BB" || !screen("C","AA","AAAA") ||
        screen("C","AA","AA") || !fields.every(node=>owner(node.dataset.field))) {
      throw Error("The paper examples remain available.");
    }
    render();
    remember(true);
    for (const node of fields) {
      let writing=false;
      node.addEventListener("input",()=>{
        setField(node,writing);
        writing=node.type==="text";
      });
      node.addEventListener("change",()=>{setField(node,false);writing=false;});
      node.addEventListener("blur",()=>{writing=false;});
      node.addEventListener("keydown",event=>{if(event.key==="Enter") writing=false;});
    }
    for (const button of all("[data-trade]")) button.onclick=()=>move(button.dataset.trade);
    for (const button of all("[data-reset]")) button.onclick=()=>reset(button.dataset.reset);
    for (const button of all("[data-preset]")) button.onclick=()=>{
      const patch=changes[button.dataset.preset];
      if (patch.u) {
        change({...patch,edgeGuess:"",customSide:"",testPair:false});
        $("u").focus();
      } else change(patch);
    };
    for (const button of all("[data-answer]")) button.onclick=()=>change({choice:button.dataset.answer});
    $("undo").onclick=()=>change({hands:s.hands.slice(0,-1),note:"Restored the preceding hand.",warning:false});
    $("guide").onclick=()=>move(suggest());
    $("different").onclick=()=>{
      const start = s.puzzle==="CC" ? "AC" : "CC";
      change({puzzle:start,hands:[start],note:"Try finishing with just one "+(start==="CC"?"C":"A")+".",warning:false});
    };
    $("prev-step").onclick=()=>change({turns:Math.max(0,s.turns-1)});
    $("next-step").onclick=()=>change({turns:Math.min(6,s.turns+1)});
    $("reveal-copy").onclick=()=>change({showCopy:true});
    $("run-box").onclick=()=>change({readBox:true,showBox:false});
    $("open-box").onclick=()=>change({showBox:!s.showBox});
    $("check-pair").onclick=()=>change({testPair:true});
    $("maker").onclick=()=>change({maker:!s.maker});
    document.querySelector(".reset").onclick=()=>{
      for (const element of all("details[open]")) element.open=false;
      change(initial());
    };
    window.addEventListener("popstate",event=>{
      if (event.state && event.state.splitting) { s=event.state.splitting; render(); }
    });
    window.addEventListener("hashchange",()=>{if (!history.state?.splitting) remember(true);});
    document.documentElement.classList.add("ready");
  }
  try { activate(); }
  catch (error) { document.documentElement.classList.remove("ready"); }
})();
