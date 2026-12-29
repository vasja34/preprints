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
  const ids = ["c11","c12","c13","c22","c23","c33"];
  function setCounts(values) {
    change(Object.fromEntries(ids.map((key,i) => [key, String(values[i])])));
  }
  function gcd(a,b) { return b ? gcd(b,a % b) : a; }
  function ratio(a,b) {
    const g = gcd(a,b);
    return g === b ? String(a/b) : a/g + "/" + b/g;
  }
  function drawPair() {
    const moved = get("parent").value === "3";
    const shape = moved ? "Three together, two together" : "Four together, one alone";
    put("pair",shape);
    const x = moved ? 242 : 132, y = moved ? 83 : 142;
    const text = (a,b,n,color) => '<text x="'+a+'" y="'+b+'" text-anchor="middle" dy="5" fill="'+color+'" font-size="16">'+n+'</text>';
    function disc(a,b,n,root) {
      return '<circle cx="'+a+'" cy="'+b+'" r="17" stroke="#bce3f8" stroke-width="2" fill="'+(root?"#192b36":"#bce3f8")+'"/>'+text(a,b,n,root?"white":"#192b36");
    }
    const leaves = moved ? 91 : 50;
    const link = moved ? "M242 24V83" : "M91 83L132 142";
    const path = '<path d="M91 24V83L'+leaves+' 142 '+link+'" stroke="#c0d8e1" stroke-width="2.5" fill="none"/>';
    drawing("trees",shape+". The outlined node is attached to "+get("parent").value+".",
      path + disc(91,24,3,true) + disc(242,24,3,true) + disc(91,83,2,false) + disc(leaves,142,1,false) +
      '<rect x="'+(x-17)+'" y="'+(y-17)+'" width="34" height="34" rx="2" fill="#38273a" stroke="#ffbdeb" stroke-width="3"/>'+
      text(x,y,1,"#ffdeef")+text(91,192,moved?"3 × 2 = 6":"4 × 2 = 8","#fcfaf4")+
      text(242,192,moved?"2 × 2 = 4":"1 × 2 = 2","#fcfaf4"));
    put("answer",moved ? "Three picks lead to 6 dimensions. Two lead to 4. Chance of needing at least eight = 0." :
      "Four picks lead to 8 dimensions. One leads to 2. Chance of needing at least eight = 4/5.");
    put("trade",moved ? "There is one child of type 12 and one of type 13. The measured corner T(0,2) is 1/10." :
      "There are two children of type 12 and none of type 13. The measured corner T(0,2) is 2/10.");
  }
  function drawCounts() {
    const counts = ids.map(key => integer(key,0,99));
    const [a,b,c,d,e,f] = counts;
    const s = a+b+c+d+e+f;
    const fault = !Number.isFinite(s) ? "Enter six whole counts from 0 through 99." :
      !s ? "No nodes. A positive number is required to define a probability." :
      c+e > f ? "Impossible at label 3. Requests "+(c+e)+" exceed "+f+" slots." :
      b > d+2*e ? "Impossible at label 2. Requests "+b+" exceed "+(d+2*e)+" slots." : "";
    get("groups").parentElement.hidden = Boolean(fault);
    if (fault) {
      put("countsOut",fault,true);
      put("sizes","");
      drawing("groups","No grouping",""); return;
    }
    const double = Math.max(0,b-d-e);
    const byRoot = Math.min(b,d);
    const single = b-byRoot-2*double;
    const sizes = [a+d-byRoot+f-c-e, c+byRoot+e-single-double, single, double];
    const total = sizes.reduce((v,n,i) => v+n*(i+1),0);
    if (total!==s || sizes.some(x=>x<0)) throw Error("Invalid group count");
    put("countsOut",s+" nodes. At 3, requests / slots = "+(c+e)+" / "+f+". At 2, requests / slots = "+b+" / "+(d+2*e)+
      ". Excess = max(0, "+b+" − "+d+" − "+e+") = "+double+". Minimum chance = "+ratio(4*double,s)+".");
    put("sizes","Counts in order 11, 12, 13, 22, 23, 33 are ("+counts.join(", ")+"). Normalize by "+2*s+
      ". The least dimension in one space is "+2*s/counts.reduce(gcd)+".");
    drawing("groups","Number of groups of sizes one to four, in order, is "+sizes.join(", ")+".",
      sizes.map((n,i) => {
        const mass = n*(i+1), width=134*mass/s;
        return '<g transform="translate(0 '+(i*37+3)+')"><text x="3" y="19" font-size="14" fill="#192b36">'+
          n+' × '+(i+1)+'</text><rect x="87" y="3" width="134" height="20" fill="#e1e8ee" stroke="'+
          (i===3?"#71426e":"none")+'"/><rect x="87" y="3" width="'+width+'" height="20" fill="'+
          (i===3?"#71426e":"#244d88")+'"/><text x="237" y="19" font-size="14" fill="#192b36">'+ratio(mass,s)+'</text></g>';
      }).join(""));
  }
  function drawSupport() {
    const erase = get("erase").value;
    const words = erase ? [drops[erase]] : parents;
    const total = ij => words.reduce((v,w) => v+prefix(w,+ij[0],+ij[1]),0);
    const mistakes = Object.keys(pins).filter(ij => total(ij)!==words.length*pins[ij]);
    if (mistakes.join("")!==erase) throw Error("Bad deletion witness");
    put("pinOut",erase ? "Erased "+erase+". All 13 other counts agree. Minimum 7 outcomes. Least single dimension 28." :
      "All 14 answers kept. Every row needs two marks. Minimum 14 outcomes. Least single dimension 56.");
    put("pinCheck",erase ? "Word "+words[0]+" gives "+total(erase)+" at "+erase+" instead of "+pins[erase]+". The count at 33 is "+total("33")+"." :
      "The two lists 4137526 and 2561374 have three marks inside 33. Its total is 3/2.");
    let lines = "";
    for(let i=0;i<=7;i++){
      const a = 28+i*34;
      lines += '<path d="M28 '+a+'h238 M'+a+' 28v238" stroke="#97a3af"/>';
      if(i<7) lines+='<g font-size="13" fill="#192b36"><text x="'+(a+13)+'" y="17">'+(i+1)+'</text><text x="8" y="'+(a+22)+'">'+(i+1)+'</text></g>';
    }
    words.forEach((word,j)=>[...word].forEach((digit,i)=>{
      const x=11+34*(+digit), y=45+34*i;
      if(erase) lines+='<circle cx="'+x+'" cy="'+y+'" r="11" stroke="#244d88" stroke-width="2" fill="none"/>';
      lines += j ? '<rect x="'+(x-7)+'" y="'+(y-7)+'" width="14" height="14" fill="#71426e"/>' :
        '<circle cx="'+x+'" cy="'+y+'" r="'+(erase?5:8)+'" fill="#244d88"/>';
    }));
    drawing("board",get("pinCheck").textContent,lines+'<rect x="28" y="28" width="102" height="102" fill="none" stroke="#196e70" stroke-width="3"/>');
  }
  get("move").onclick = () => change({parent:get("parent").value==="2" ? "3" : "2"});
  get("seven").onclick = () => setCounts([0,3,0,1,1,2]);
  get("ten").onclick = () => setCounts([1,4,0,1,2,2]);
  get("defect").onclick = () => setCounts([0,1,0,0,1,1]);
  get("bad").onclick = () => setCounts([0,0,2,0,1,2]);
  function drawDistance() {
    const k = integer("copies",1,1000), ok = Number.isFinite(k);
    get("packGraphic").hidden = !ok;
    if (!ok) {
      put("packOut","Enter a whole number from 1 to 1000.",true);
      put("packWhy",""); put("packCost","");
      return;
    }
    const n = 4*k, w = ratio(n,n+1), p = ratio(n+1,2*n), x = 34+262*n/(n+1);
    put("packOut",k+(k===1?" copy.":" copies.")+" P uses "+(2*n+2)+" dimensions. Its F share is "+w+". Pick P with chance "+p+". Excess over 1/2 = 1/"+(2*n)+".");
    put("packWhy","The product ("+w+")("+p+") is 1/2. The mean share of Z is 1/2, including its share inside P.");
    put("packCost","Total variation = "+p+". Transport distance = 1/"+(n+1)+". Distance divided by excess = "+ratio(2*n,n+1)+".");
    const title = "F shares in the optimal and packed laws. P lies at "+w+" with probability "+p+".";
    const s = '<g fill="#192b36" font-size="14"><text x="34" y="18">Optimal draws</text>'+
      '<text x="34" y="44">Z · 1/2</text><text x="296" y="44" text-anchor="end">F · 1/2</text>'+
      '<text x="50" y="103">Packed draws</text><text x="34" y="157">Z · '+ratio(n-1,2*n)+'</text>'+
      '<text x="'+x+'" y="157" text-anchor="end">P · '+p+'</text>'+
      '<text x="34" y="192" text-anchor="middle">0</text><text x="165" y="192" text-anchor="middle">1/2</text>'+
      '<text x="296" y="192" text-anchor="middle">1</text></g>'+
      '<path d="M34 62 H296 M34 128 H296 M34 170 V176 M165 170 V176 M296 170 V176" stroke="#465765" stroke-width="1.4"/>'+
      '<path d="M34 62 V128 M296 62 V128" stroke="#196e70" stroke-width="1.6" stroke-dasharray="4 4"/>'+
      '<g fill="#244d88"><circle cx="34" cy="62" r="7"/><circle cx="296" cy="62" r="7"/></g>'+
      '<circle cx="34" cy="128" r="6" stroke="#71426e" fill="white" stroke-width="2"/>'+
      '<rect x="'+(x-7)+'" y="121" width="14" height="14" fill="#71426e"/>';
    drawing("packLine",title,s);
  }
  get("packTen").onclick = () => change({copies:"10"});
  function draw() {
    drawDistance();
    drawPair();
    drawCounts();
    drawSupport();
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
