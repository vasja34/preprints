"use strict";
(() => {
  try {
    const {lineTest, Fraction, units, range, result, decode, masks, threshold} = experiment;
    Fraction.parse("1/3");
    const el = id => document.getElementById(id);
    const put = (id,value) => { el(id).textContent = String(value); };
    const defaults = Object.freeze({
      cover:4, aux:"1/3", h:2,k:2,den:8,panel:"XYZ",i:1,j:5, signal:"300",error:"0",
      leftCut:"1/4",allowance:"0",thirdLine:10, n:5,site:3,d:4, hidden:false,guess:"",checked:false
    });
    let state = {...defaults};
    const clamp = (v,min,max) => Math.max(min,Math.min(v,max));
    function options(id,low,high,selected) {
      const field = el(id);
      if (field.length !== high-low+1 || Number(field.options[0]?.value) !== low) {
        const nodes = Array.from({length:high-low+1},(_,i)=>new Option(String(i+low),String(i+low)));
        field.replaceChildren(...nodes);
      }
      field.value = String(selected);
    }
    function strips(s) {
      const a = 24-s.cover, diff = Math.abs(a-21);
      el("cover").value = s.cover;
      el("move").disabled = s.cover === 24;
      put("countB",a); put("restB",s.cover); put("covered",s.cover);
      el("firstB").setAttribute("width",String(14*a));
      el("secondB").setAttribute("width",String(14*s.cover));
      put("stripsDesc","Both keep 72. Plan A keeps 21 on the first strip and 3 on the second. Plan B keeps "+a+" and "+s.cover+".");
      put("paperCount","Plan B keeps "+a+" + "+s.cover+" + 24 + 24 = 72. "+
        (diff === 0 ? "Both first strips now match." : "Its first strip has "+diff+
        (diff === 1 ? " square " : " squares ")+(a < 21 ? "fewer" : "more")+" than A’s."));
    }
    function comparison(s) {
      const point = el("parPoint");
      try {
        const b = Fraction.parse(s.aux);
        if (b.cmp(0) <= 0 || b.cmp(1) >= 0) throw RangeError("Choose b strictly between zero and one.");
        const loss = b.times(b).over(2);
        const raw = b.minus(loss.times(3));
        const lower = raw.cmp(0) >= 0 ? raw : new Fraction(0);
        const gap = lower.minus(new Fraction(1,8));
        const reason = gap.cmp(0) > 0 ? "This proves a gap of at least "+gap+"." :
          gap.cmp(0) === 0 ? "The estimate ties A. It cannot certify separation." :
          "This estimate is too weak to distinguish the two.";
        point.setAttribute("cx",String(38+296*b.approx()));
        point.setAttribute("cy",String(154-678*lower.approx()));
        point.removeAttribute("visibility");
        put("lossProof","At b = "+b+" each misses "+loss+". The lower bound on t is "+lower+
          (raw.cmp(0) < 0 ? " after replacing "+raw+" by zero" : "")+". B keeps at most "+
          new Fraction(1).minus(lower)+". "+reason);
        el("aux").removeAttribute("aria-invalid");
      } catch (e) {
        point.setAttribute("visibility","hidden");
        el("aux").setAttribute("aria-invalid","true"); put("lossProof",e.message);
      }
    }
    function readings(s) {
      const last = s.panel.length+2;
      options("height",2,12,s.h); options("depth",1,s.h,s.k);
      options("from",0,last,s.i); options("to",s.i,last,s.j);
      el("mass").value = String(s.den);
      for (const x of "XYZ") el(x).checked = s.panel.includes(x);
      const t = result(s), left = t.leftA, right = t.rightA;
      const divisor = 3**s.k, coeff = 3**(s.h-1);
      put("chosen","R"+s.panel+"  ·  depth "+s.k+" of "+s.h+"  ·  stages "+s.i+" → "+s.j+
        "  ·  masses 1/"+s.den+" and 1/2");
      put("divisibility","Modulo "+divisor+" the separate columns "+3**s.h+" vanish. The common column "+
        coeff+(s.j < last ? " has not arrived by stage "+s.j+"." : s.k < s.h ?
        " also vanishes." : " acts in the last layer."));
      put("suffix","Filled rows "+(left.prefix || "∅")+". Remaining rows "+(left.suffix || "∅")+
        ". Initial shortages in the filled rows are "+units(left.lost)+" on the left and "+units(right.lost)+" on the right.");
      const channel = (a,b) => "add "+units(a.initial)+", subtract "+range(a.after)+
        (range(a.after) === range(b.after) ? " in both cases" : " for A or "+range(b.after)+" for B");
      put("work",left.active ? "Left, "+channel(left,t.leftB)+". Right, "+channel(right,t.rightB)+"." :
        "No common gain enters this reading. Add just the two shortages.");
      put("ab",range(t.ab)); put("ba",range(t.ba));
      put("separation",t.apart ? "BA exceeds AB by at least "+units(t.ba[0]-t.ab[1])+"." :
        (s.den === 2 ? "The sum is unchanged by swapping cables. The same unknown rank is used in both orders." :
        "The orders give exactly the same sum. No unknown triple enters."));
      put("count",(t.apart ? "This is the only revealing reading." : "This reading hides the order.")+
        " At h = "+s.h+", "+(204*s.h-1)+" of "+(204*s.h)+" labelled sums coincide.");
      return t.apart;
    }
    function display(s,available) {
      const marker = el("signalMarker");
      marker.setAttribute("visibility","hidden");
      el("restore").hidden = available;
      for (const id of ["signal","error"]) el(id).disabled = !available;
      let inference = "No cable identity is certified by this input. No rate is assigned.";
      if (!available) {
        put("decision","The chosen reading hides the order. Select the key reading before interpreting a loss.");
      } else try {
        const {loss,error,order} = decode(s.signal,s.error);
        const inView = loss.cmp(160) >= 0 && loss.cmp(400) <= 0;
        if (inView) {
          marker.removeAttribute("visibility");
          marker.setAttribute("transform","translate("+String(20+4*(loss.approx()-160)/3)+" 0)");
        }
        const z = new Fraction(s.h).minus(loss.over(1536));
        const note = "L = "+loss+", error ≤ "+error+", h = "+s.h+". Reported sum "+z+". ";
        const message = order === "unsupported" ?
          "No uniform guarantee. At 43/2 the bands touch at 475/2. Leave a tie unresolved." :
          order === "reject" ? "Reject. Neither interval fits the stated error." :
          "Only "+order+" fits. The left cable carries "+order.charAt(0)+".";
        put("decision",note+message+(inView ? "" : " The point lies outside the drawing."));
        if (order === "AB" || order === "BA") {
          inference = "At h = "+s.h+", L = "+loss+" with error at most "+error+" selects "+order+
            " under the promise. The first cable carries "+order[0]+", predicting rate "+
            (order === "AB" ? "three" : "two")+" under the all-threshold comparison.";
        }
      } catch (e) { put("decision",e.message); }
      put("prediction",inference);
    }
    function scale(s) {
      const dot = el("scalePoint");
      el("wordTable").hidden = true;
      dot.setAttribute("visibility","hidden");
      for (const id of ["leftCut","allowance"]) el(id).removeAttribute("aria-invalid");
      let name = "leftCut";
      try {
        const raw = Fraction.parse(s.leftCut);
        if (raw.cmp(0) > 0 && raw.times(2).cmp(1) <= 0) name = "allowance";
        const {p,error,t,ab,ba,gap,safe,counts,total,midpoint} = threshold(s.leftCut,s.allowance);
        const visible = error.times(48).cmp(1) <= 0;
        if (visible) {
          dot.setAttribute("cx",String(34+600*p.approx()));
          dot.setAttribute("cy",String(136-5184*error.approx()));
          dot.removeAttribute("visibility");
        }
        const summary = safe ? "Guaranteed. The error must stay below "+gap.over(2)+"." :
          gap.cmp(0) === 0 ? "No guarantee. One pair already ties with exact data." :
          "No guarantee. Both losses can be reported as "+midpoint+".";
        put("safeDecision","At p = "+p+" with e = "+error+" the least gap is "+gap+". "+summary+
          (visible ? "" : " The error is above the graph."));
        put("scaleDesc","For positive p the error must lie strictly below the curve, ending near 0.23309. "+
          (visible ? "Point at p = "+p+" and e = "+error+". " : "")+summary);
        put("scaleProof","Take B’s raised triple to be "+t+" and its central triple to be 1/6. AB loses "+
          ab+" and BA loses "+ba+". "+(safe ? "Use the midpoint "+midpoint+" as the decision boundary." :
          "Every other reading agrees in the two orders."));
        counts.forEach((row,i)=>row.forEach((v,j)=>put("weight"+i+j,v)));
        put("squares",total);
        const subtotal = BigInt(counts[2][2]) + BigInt(counts[3][2]) + BigInt(counts[3][3]);
        put("pairCount","Count HHO, HHM and HHH. They give "+counts[2][2]+" + "+counts[3][2]+" + "+counts[3][3]+
          " = "+subtotal+" of "+total+" squares, exactly the pair rank "+p.times(p)+
          ". The "+counts[3][3]+" marked HHH stay in all three rows.");
        el("wordTable").hidden = false;
      } catch (e) {
        el(name).setAttribute("aria-invalid","true");
        put("safeDecision",e.message); put("scaleProof","");
        put("scaleDesc","The allowed error lies strictly below the curve. "+e.message);
      }
    }
    function lines(s) {
      const select = el("thirdLine");
      select.value = String(s.thirdLine);
      const label = select.selectedOptions[0].text;
      const {sum,xz,yz,rz,aux,inPlane,valid} = lineTest(s.thirdLine);
      for (const point of document.querySelectorAll("[data-vector]")) {
        const active = inPlane.includes(Number(point.dataset.vector));
        point.classList.toggle("onLine",active);
        point.setAttribute("aria-label",point.textContent+(active ? ", on the chosen line" : ", off the chosen line"));
      }
      put("planePoints",inPlane.length === 1 ? "Only zero lies in this plane. The other two points lie outside it." :
        "All three points lie in the plane. The outlined cells give the line through "+label+".");
      put("sameLine","X with Z has dimension "+xz+" and Y with Z has dimension "+yz+
        ". The reference meets Z in dimension "+rz+". The larger auxiliary cut meets Z in dimension "+aux+".");
      const issues = [];
      if (xz!==1 || yz!==1) issues.push("a pair shares an extra direction");
      if (rz) issues.push("the reference meets Z outside zero");
      if (sum!==3) issues.push("the span is too large");
      if (aux!==2) issues.push("the second comparison fails");
      put("lineAnswer","With "+label+" the D block spans "+sum+" dimensions. The total rank is (3 + 4 + "+
        sum+")/12 = "+new Fraction(7+sum,12)+". "+(valid ?
        "Pass. The smaller span preserves the required intersections." : "Reject. Here "+issues.join(" and ")+"."));
    }
    function search(s) {
      options("n",1,16,s.n); options("site",1,s.n,s.site);
      el("site").parentNode.hidden = s.hidden;
      put("hideSite",s.hidden ? "Show position" : "Hide position");
      el("copies").value = String(s.d);
      const {rows,label,position} = masks(s);
      put("searchPlan","At h = "+s.h+" and d = "+s.d+", "+s.n+
        (s.n === 1 ? " position needs no queries." : " positions need "+rows.length+
        (rows.length === 1 ? " query." : " queries.")+" Filled numbers with ↑ are raised. Each row gives exact sums in layer units."));
      const output = el("masks");
      output.replaceChildren();
      rows.forEach((r,i) => {
        const line = document.createElement("div"), heading = document.createElement("b");
        line.className = "mask-row";
        heading.textContent = "Digit "+(i+1);
        const sites = document.createElement("div");
        sites.className = "sites";
        r.raised.forEach((up,j) => {
          const item = document.createElement("span");
          item.textContent = String(j+1)+(up ? "↑" : "");
          if (up) item.className = "raised";
          sites.append(item);
        });
        const observation = document.createElement("span");
        observation.className = "observation";
        observation.textContent = "F = "+units(r.F)+" · S = "+units(r.S)+". Extra loss "+r.residual+
          (r.digit === "1" ? " · low → 1" : " · high → 0");
        line.append(heading,sites,observation); output.append(line);
      });
      const guess = Number(s.guess.trim());
      const valid = /^\d+$/.test(s.guess.trim()) && guess >= 1 && guess <= s.n;
      put("found",!s.checked ? "Read the digits from top to bottom. Add one to the binary value for the position." :
        !valid ? "Enter a position from 1 through "+s.n+"." :
        (guess === position ? "Correct. " : "Check the labels. ")+
        (label ? "Binary "+label+" means "+(position-1)+", so B is at position "+position+"." :
        "There is only position 1. The label is empty."));
    }
    function show(s) {
      for (const id of ["aux","signal","error","guess","leftCut","allowance"]) {
        if (el(id).value !== s[id]) el(id).value = s[id];
      }
      strips(s); comparison(s); display(s,readings(s)); scale(s); lines(s); search(s);
    }
    const store = (s,replace) => {
      if (replace) history.replaceState({lab:s},"",location.href);
      else history.pushState({lab:s},"",location.href);
    };
    function change(updates,replace=false) {
      const next = {...state,...updates};
      next.k = clamp(next.k,1,next.h);
      next.i = clamp(next.i,0,next.panel.length+2);
      next.j = clamp(next.j,next.i,next.panel.length+2);
      next.site = clamp(next.site,1,next.n);
      if (JSON.stringify(state) === JSON.stringify(next)) return;
      state = next;
      show(state); store(state,replace);
    }
    function on(id,fn,event="click") { el(id).addEventListener(event,fn); }
    function key() { return {k:state.h, panel:"XYZ",i:1,j:5,den:8}; }
    function useExample(signal,error="0") { change({...key(),signal,error}); }
    function revise(id) {
      let editing = false;
      on(id,() => {
        const updates = {[id]:id === "cover" ? Number(el(id).value) : el(id).value};
        if (id === "guess") updates.checked = false;
        change(updates,editing); editing = true;
      },"input");
      for (const event of ["change","blur"]) on(id,()=>{editing=false;},event);
    }
    for (const id of ["aux","signal","error","cover","guess","leftCut","allowance"]) revise(id);
    for (const button of document.querySelectorAll("[data-mass]")) {
      button.addEventListener("click",()=>change({leftCut:button.dataset.mass,allowance:button.dataset.error || "0"}));
    }
    on("thirdLine",()=>change({thirdLine:Number(el("thirdLine").value)}),"change");
    on("outside",()=>change({thirdLine:3}));
    on("repeatLine",()=>change({thirdLine:1}));
    on("tilt",()=>change({thirdLine:10}));
    on("move",()=>change({cover:Math.min(24,state.cover+1)}));
    on("resetPaper",()=>change({cover:4}));
    on("tryHalf",()=>change({aux:"1/2"}));
    on("best",()=>change({aux:"1/3"}));
    on("height",()=>{
      const h = Number(el("height").value);
      change({h,k:state.k === state.h ? h : Math.min(h,state.k)});
    },"change");
    for (const [id,field] of Object.entries({depth:"k",mass:"den",from:"i",to:"j"}))
      on(id,()=>change({[field]:Number(el(id).value)}),"change");
    for (const x of "XYZ") on(x,()=>{
      const panel = Array.from("XYZ").filter(k=>el(k).checked).join("");
      change({panel,j:state.j === state.panel.length+2 ? panel.length+2 : state.j});
    },"change");
    on("equal",()=>change({...key(),den:2}));
    on("shallow",()=>change({...key(),k:state.h-1}));
    on("omit",()=>change({...key(),panel:"XZ",j:4}));
    on("size",()=>change({...key(),i:5}));
    on("late",()=>change({...key(),i:2}));
    for (const id of ["restore","reveal"]) on(id,()=>change(key()));
    on("example",()=>useExample("300")); on("bad",()=>useExample("230"));
    on("tie",()=>useExample("475/2","43/2"));
    const clearGuess = {guess:"",checked:false};
    for (const [id,field] of Object.entries({n:"n",site:"site",copies:"d"}))
      on(id,()=>change({...clearGuess,[field]:Number(el(id).value)}),"change");
    on("check",()=>change({checked:true}));
    on("guess", e=>{if (e.key === "Enter") change({checked:true});},"keydown");
    on("hideSite",()=>change({...clearGuess,hidden:!state.hidden}));
    on("quiz",()=>change({...clearGuess,site:1+Math.floor(Math.random()*state.n),hidden:true}));
    on("five",()=>change({...clearGuess,n:5,d:4,site:3,hidden:false}));
    document.querySelector(".rail .reset").addEventListener("click",()=>change(defaults));
    window.addEventListener("popstate",e=>{
      if (e.state?.lab) {state = e.state.lab; show(state);}
      else store(state,true);
    });
    state = history.state?.lab ?? {...defaults};
    show(state); store(state,true);
    document.documentElement.classList.add("ready");
  } catch (e) {
    console.error("Interactive controls unavailable. The worked examples remain readable.", e);
  }
})();
