"use strict";
(() => {
  const el = id => document.getElementById(id);
  const initial = {card:1, prime:"13"};
  let current;
  const answer = raw => {
    if (!/^\d+$/.test(raw) || Number(raw)<8 || Number(raw)>1000000)
      return ["Enter an integer from 8 to 1,000,000."];
    const p = Number(raw);
    for (let a=2; a*a<=p; a++) if (p%a===0)
      return ["Composite input. "+p+" = "+a+" × "+p/a+". Use a prime."];
    if (![3,5].includes(p%8)) return ["Prime outside the family. Its remainder modulo 8 is "+(p%8)+"."];
    const out = ["p = "+p+" · remainder "+(p%8)+" modulo 8"];
    let rc = 3;
    for (const {d,m,absent,count} of squareTests) {
      let s=1;
      while (2*s<p && (s*s-d)%p!==0) s++;
      const missing = 2*s>=p;
      if (missing!==absent.includes(p%m)) throw Error("Inconsistent square test");
      const line = "Test for "+d+" — "+p+" mod "+m+" = "+(p%m)+" — ";
      if (missing) out.push(line+"no root");
      else {
        rc=4;
        const trace=traceWitness(p,d,s);
        if(trace.counts[1]!==count || trace.counts[2]!==1) throw Error("Unexpected survivor count");
        out.push(line+s+"² ≡ "+d+" (mod "+p+"). Fourth motion c = ("+trace.lift.join(", ")+"). "
          +"Candidates after cards 4, 3, 2, 1: "+trace.counts.join(" → ")+".");
      }
    }
    out.push(rc===3 ? "Three positions suffice. Pairs can fail." : "Four positions are needed. Triples can fail.");
    return out;
  };
  function draw(state) {
    const rows = answer(state.prime);
    const card=state.card;
    el("value").value=state.prime;
    for (const b of el("cards").children) b.setAttribute("aria-pressed",String(+b.dataset.card===card));
    for (const [i,row] of [...el("matches").rows].entries()) {
      for (const [j,cell] of [...row.cells].entries()) {
        cell.classList.toggle("cut",card>0 && j===card);
        cell.classList.toggle("pass",card>0 && i===card && j!==card);
      }
    }
    el("answer").textContent = card ? "Hide "+card+". Motion "+["","1","a","b","c"][card]+" meets all three visible requests." :
        "None of these four works. Could a fifth motion succeed? Check every candidate below.";
    el("result").replaceChildren(...rows.map(line=>{
      const p=document.createElement("p"); p.textContent=line; return p;
    }));
    current=state;
  }
  function update(change) {
    const next={...current,...change};
    if (next.card===current.card && next.prime===current.prime) { draw(next); return; }
    history.replaceState(current,"");
    history.pushState(next,""); draw(next);
  }
  for (const b of el("cards").children) b.onclick=()=>{
    const pending = el("value").value;
    update({card:+b.dataset.card});
    if (current.prime!==pending) {
      el("value").value=pending;
      el("value").oninput();
    }
  };
  for (const b of el("samples").children) b.onclick=()=>update({prime:b.dataset.prime});
  el("check").onclick=()=>update({prime:el("value").value.trim()});
  el("value").oninput=()=>{el("result").textContent="Press Check for the new input.";};
  el("value").onkeydown=e=>{if (e.key==="Enter") el("check").click();};
  el("reset").onclick=el("again").onclick=()=>update(initial);
  addEventListener("popstate",e=>{ if (e.state && typeof e.state.prime==="string") draw(e.state); });
  addEventListener("hashchange",()=>{ if(!history.state) history.replaceState(current,""); });
  draw(history.state || initial);
  history.replaceState(current,"");
  document.documentElement.classList.add("ready");
})();
