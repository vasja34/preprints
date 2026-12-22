"use strict";
(() => {
  const byId = id => document.getElementById(id);
  const all = selector => Array.from(document.querySelectorAll(selector));
  const write = (id, value) => { byId(id).textContent = value; };
  const {operations, lines, tails} = window.shtukaData;
  const sign = value => value.replace("-", "−");
  const decimal = millionths => sign((millionths / 1e6).toFixed(6));
  const elements = ["0", "1", "θ", "θ²"];
  const square = x => operations[4 * x + x][3];
  const row = (a, b) => "(" + elements[a] + ", " + elements[b] + ")";

  function clear(name) {
    write("answer-" + name, "");
    for (const button of all('[data-guess="' + name + '"]')) button.setAttribute("aria-pressed", "false");
  }

  function showThirds() {
    const bits = byId("bits").valueAsNumber;
    const n = 2 ** bits;
    // Count cells whose left endpoint is below each boundary.
    const a = Math.ceil(n / 3), ab = Math.ceil(2 * n / 3);
    const cell = 480 / n;
    write("bit-count", bits);
    write("letter-counts", n + " strings · A gets " + a + ", B gets " + (ab - a) + ", C gets " + (n - ab) + ".");
    write("letter-share", "1/" + n);
    byId("letter-a").setAttribute("width", a * cell);
    byId("letter-b").setAttribute("x", a * cell);
    byId("letter-b").setAttribute("width", (ab - a) * cell);
    byId("cells").setAttribute("d", Array.from({length: n - 1}, (_, i) => "M" + ((i + 1) * cell) + " 44v62").join(""));
  }
  byId("bits").oninput = showThirds;
  showThirds();

  let announce;
  function cut(j, prime) {
    byId("prime").value = prime;
    clear("cut");
    byId("z").value = j;
    const [, prob, threshold] = tails[j + 300];
    const z = j / 100;
    const zText = (j > 0 ? "+" : "") + sign(z.toFixed(2));
    const measure = j === 0 ? "1/2" : "≈ " + decimal(prob);
    const x = 336 + 72 * z;
    const y = 248 - 520 * Math.exp(-z * z / 2) / Math.sqrt(2 * Math.PI);
    byId("area").setAttribute("x", x);
    byId("area").setAttribute("width", 624 - x);
    byId("cutline").setAttribute("x1", x);
    byId("cutline").setAttribute("x2", x);
    byId("cutpoint").setAttribute("cx", x);
    byId("cutpoint").setAttribute("cy", y);
    for (const text of all("#tail-label text")) text.setAttribute("x", z > 0 ? 150 : 525);
    write("area-label", measure);
    write("chart-description", "Cut at " + zText + ". Area to its right " + measure + ".");
    write("z-value", zText);
    byId("z").setAttribute("aria-valuetext", zText + " standard deviations");
    for (const button of all("[data-z]")) button.setAttribute("aria-pressed", Number(button.dataset.z) === j);
    for (const button of all("[data-overlap-z]")) button.setAttribute("aria-pressed", Number(button.dataset.overlapZ) === j);
    write("mass", j === 0 ? "½" : measure);
    write("precision", j === 0 ? "Exact measured dimension" : "Measured dimension, rounded to six decimals");
    write("meaning", j === 0 ? "Symmetry places half the mass on each side. The point at the cut has mass zero."
      : (j > 0 ? "Moving right from zero removes area. Less than half remains." :
          "Moving left from zero adds area. More than half remains."));
    for (const id of ["rational", "local", "reduced"]) write(id, measure);
    write("b-value", "b = z √(log 2) " + (j === 0 ? "= 0" : "≈ " + decimal(threshold)));
    for (const p of all(".p")) p.textContent = prime;
    clearTimeout(announce);
    announce = setTimeout(() => {
      write("cut-status", "At prime " + prime + ", all three readings are " +
        (j === 0 ? "exactly one half." : "approximately " + decimal(prob) + "."));
    }, 200);
  }

  function scalar(p, mode) {
    const k = {p, square:p*p, three:3, one:1}[mode];
    let unit = k, depth = 0;
    while (unit % p === 0) {
      unit /= p;
      ++depth;
    }
    return {k, depth};
  }

  function gap(prime, mode) {
    clear("gap");
    byId("place").value = prime;
    byId("multiplier").value = mode;
    const p = Number(prime);
    const {k, depth} = scalar(p, mode);
    const lost = depth > 0;
    const localCost = ["0", "1/2", "1"][depth];
    write("upper-route", k + "U = U over ℚ");
    write("lower-route", k + " ≡ " + (k % p) + " (mod " + p + ")");
    write("last-mass", lost ? "0" : "½");
    write("loss-title", ["Both routes agree", "Exactly half a unit", "One half hidden from reduction"][depth]);
    write("loss-reason", depth === 2 ?
      "The first multiplication by " + p + " already sends the reduced space to zero. A second multiplication cannot lower zero. The lattice records both steps, each of size 1/2." :
      lost ? "Division by " + k + " recovers every rational vector. In characteristic " + p +
        ", multiplying by " + k + " kills every vector. The local lattice records exactly the half that vanished." :
      k === 1 ? "Multiplication by one leaves the input and the local lattice unchanged." :
        k + " is invertible modulo " + p + ". Multiplication preserves both images. The lattice records no shift.");
    write("cost-test", (lost ? "1/2" : "0") + (depth === 2 ? " < " : " = ") + localCost);
    write("depth-count", depth + (depth === 1 ? " layer" : " layers"));
    write("gap-sum", lost ? "1/2 − 0 = 1/2" : "1/2 − 1/2 = 0");
    write("mod-caption", "A finite illustration modulo " + p);
    const rows = byId("mod-rows");
    rows.replaceChildren();
    for (let i = 0; i < p; ++i) {
      const row = rows.insertRow();
      for (const value of [i, k*i, (k*i)%p]) row.insertCell().textContent = value;
    }
  }

  function overlap(j, support) {
    clear("overlap");
    byId("support").value = support;
    const [, r, , half] = tails[j + 300];
    const same = support === "same";
    const first = j === 0 ? "1/2" : "≈ " + decimal(r);
    const result = same ? (j <= 0 ? "1/2" : first) :
      (j === 0 ? "1/4" : "≈ " + (half / 1e7).toFixed(7));
    write("left-size", first);
    write("common-size", result);
    byId("left-bar").value = r / 1e6;
    byId("common-bar").value = same ? Math.min(r, 500000) / 1e6 : half / 1e7;
    const rule = j === 0 ? (same ? "min(1/2, 1/2) = 1/2" : "1/2 × 1/2 = 1/4")
      : (same ? "min(r, 1/2) " + (j < 0 ? "= " : "") : "r / 2 ") + result;
    write("intersection-rule", rule);
    write("intersection-reason", same ?
      "Both cuts lie in one nested family. The smaller one is the intersection." :
      "The two labels use disjoint coordinates. The product rule for one row and one column gives their intersection.");
  }

  function budget(a, b) {
    clear("budget");
    for (const [id, q] of [["first", a], ["second", b]]) {
      byId(id).value = q;
      write(id + "-value", q);
    }
    const column = 2 ** a * 3 ** b;
    const power = ["⁰", "¹", "²"];
    write("column-formula", "2" + power[a] + " × 3" + power[b] + " = " + column);
    write("column-name", "[" + column + "]");
    for (const button of all("[data-column]"))
      button.setAttribute("aria-pressed", Number(button.dataset.column) === column);
    for (const [place, n] of [["two", a], ["three", b]]) {
      write("share-" + place, ["0", "1/2", "1"][n]);
      byId("at-" + place).value = n / 2;
    }
    const piece = (n, p) => ["0", "½ log " + p, "log " + p][n];
    const total = column === 1 ? "0" : "½ log " + column;
    write("sum-result", piece(a, 2) + " + " + piece(b, 3) + " = " + total);
    write("bound-result", "Bound = log 2" + (column === 1 ? "" : " + " + total));
  }

  function field(s, a, b) {
    clear("field");
    byId("slope").selectedIndex = s;
    byId("a").selectedIndex = a;
    byId("b").selectedIndex = b;
    const [, , , y, z, rank, twistedRank] = lines[16 * s + 4 * a + b];
    const equation = (u, v, result) => elements[u] + " + " + elements[v] + " × " + elements[s] + " = " + elements[result];
    write("generator", row(1, s));
    write("row", row(a, b));
    write("twist", row(square(a), square(b)));
    write("calc", equation(a, b, y));
    write("squared", equation(square(a), square(b), z));
    write("rank", "Rank " + rank);
    write("rank-t", "Rank " + twistedRank);
    let reason;
    if (rank !== twistedRank) {
      reason = (rank ? "The image shrinks from a line to zero." : "The image grows from zero to a line.") +
        " This slope fails the test.";
    } else if (a === 0 && b === 0) {
      reason = "The zero row always gives zero. It cannot distinguish slopes.";
    } else if (s <= 1) {
      reason = "Squaring fixes this slope. The new value is the square of the first. Both vanish or both survive.";
    } else {
      reason = "This row keeps its rank. Another row may detect a change on the same line.";
    }
    write("interpretation", reason);
  }

  // All prime controls are views of one value. The order experiment always
  // uses the central half, independently of the moving cut. A local reset
  // changes only the inputs named on that button.
  const defaults = Object.freeze({probes:"2 3 18", expose:false, originOpen:false, notebook:2, wa:8, wb:10, level:2, scene:"loss",view:"space",turn:28,layers:1, power:1, mask:2, swapped:false, ringCut:1, sizes:Object.freeze([0,2,0,0,0]), shift:0, third:"plane", prime:"3", z:0, multiplier:"p", support:"fresh", first:1, second:1, slope:2, a:2, b:1});
  let state = {...defaults};
  const primes = all("[data-double]").map(button => button.dataset.double);
  const fractions = ["0", "¼", "½", "¾", "1", "1¼", "1½", "1¾", "2"];

  // Orthographic projection of a unit rectangle at each reading.
  // Its coloured area is always the stated fraction, at every camera angle.
  function drawStructure() {
    const {scene, view, prime, turn, mask, sizes, multiplier} = state;
    const i = primes.indexOf(prime);
    const double = Boolean(mask & (1 << i)), q = sizes[i];
    const {k, depth} = scalar(Number(prime), multiplier);
    const spatial = view === "space";
    const angle = turn * Math.PI / 180;
    const sin = Math.sin(angle), cos = Math.cos(angle);
    const root = byId("plates");
    root.replaceChildren();
    const draw = (tag, attrs, value) => {
      const el = document.createElementNS("http://www.w3.org/2000/svg",tag);
      for (const [key,v] of Object.entries(attrs)) el.setAttribute(key,v);
      if (value !== undefined) el.textContent = value;
      root.appendChild(el);
    };
    function plate(level, share, color, title, text, copies=1) {
      const cy = 54 + level * 104;
      for (let j = 0; j < copies; ++j) {
        const y = cy + (j - (copies - 1)/2) * (spatial ? 25 : 33);
        const point = (u,v) => {
          const x = (u - 0.5)*178, z = (v - 0.5)*81;
          return spatial ? [116 + x*cos - z*sin, y + (x*sin + z*cos)*0.33] :
            [116 + x, y + (v - 0.5)*(copies === 1 ? 50 : 26)];
        };
        const corners = (start,end) => [point(start,0),point(end,0),point(end,1),point(start,1)].join(" ");
        draw("polygon", {points:corners(0,1), fill:"#f5f3ed",stroke:color,"stroke-width":1.6});
        if (share) draw("polygon",{points:corners(0,share),fill:color});
        if (spatial) {
          const edge = turn >= 0 ? 1 : 0;
          const a = point(1,1), b = point(0,1), d = point(edge,0), e = point(edge,1);
          const down = xy => [xy[0], xy[1]+5];
          for (const [l,r] of [[a,b],[d,e]]) draw("polygon",
            {points:[l,r,down(r),down(l)].join(" "),fill:color,opacity:0.7});
        }
      }
      draw("text",{x:237,y:cy-6,class:"atlas-label",fill:color},title);
      draw("text",{x:237,y:cy+21},text);
    }
    plate(0,0.5,"#244d88","Rational input","One marked half");
    let summary;
    if (scene === "loss") {
      plate(1,depth/2,"#176c64","Cost at " + prime,depth + (depth === 1 ? " layer" : " layers") + "  →  " + fractions[depth*2]);
      plate(2,depth ? 0 : 0.5,"#814974","Reduce first","Then × " + k + "  →  " + (depth ? "0" : "½"));
      summary = "At " + prime + ", multiplying by " + k + " first gives ½ after reduction. " +
        (depth ? "Reversing the order gives 0. The gap is ½ and the local cost is " + fractions[depth*2] + "." :
         "Both orders agree. No local layer is lost.");
    } else if (scene === "mask") {
      plate(1,0.5,"#176c64","Local at " + prime,"Unchanged half");
      plate(2,0.5,"#814974",double ? "Two copies" : "One copy",double ? "(½ + ½) / 2 = ½" : "Marked size ½",double ? 2 : 1);
      summary = double ? "At " + prime + ", two copies give the same rank. The marks cannot generate a subspace in just one copy." :
        "At " + prime + ", the original marks generate the entire special system. The measured half stays a half.";
    } else {
      plate(1,q/4,"#176c64","Kernel at " + prime,"Size killed  " + fractions[q]);
      plate(2,0.5,"#814974","Fixed reduction","Marked size ½");
      summary = "At " + prime + ", the whole local module has kernel size " + fractions[q] +
        " for multiplication by " + prime + ". The prescribed reduced ranks stay fixed. This is a separate family.";
    }
    write("structure-title", scene === "profile" ? "A local kernel and the fixed marked half" :
      scene === "mask" ? "Doubling a fibre preserves the marked half" : "One rational input, two ways to examine it");
    write("structure-desc",summary);
    if (byId("atlas-reading").textContent !== summary) write("atlas-reading",summary);
    byId("atlas-prime").value = prime;
    byId("atlas-factor").value = multiplier;
    byId("atlas-size").value = q;
    byId("atlas-size").setAttribute("aria-valuetext",fractions[q]);
    write("atlas-request",fractions[q]);
    byId("atlas-double").setAttribute("aria-pressed",double);
    byId("turn-label").hidden = !spatial;
    byId("turn").value = turn;
    byId("turn").setAttribute("aria-valuetext",turn + " degrees");
    for (const b of all("[data-view]")) b.setAttribute("aria-pressed",view === b.dataset.view);
    for (const b of all("[data-scene]")) {
      const selected = scene === b.dataset.scene;
      b.setAttribute("aria-pressed",selected);
      byId("scene-" + b.dataset.scene).hidden = !selected;
    }
  }

  function families() {
    const {prime, mask, swapped, sizes} = state;
    const index = primes.indexOf(prime);
    const doubled = i => Boolean(mask & (1 << i));
    const on = doubled(index);
    const selected = primes.filter((_,i) => doubled(i));
    all("[data-double]").forEach((button,i) => {
      button.setAttribute("aria-pressed", String(doubled(i)));
      button.querySelector("small").textContent = doubled(i) ? "Double" : "Single";
    });
    all("[data-edit]").forEach((button,i) => {
      button.setAttribute("aria-pressed", String(i === index));
      button.querySelector("small").textContent = fractions[sizes[i]];
    });
    const status = !mask ? "All fibres are original. Generation holds everywhere." :
      (selected.length === 1 ? "Only " + selected[0] + " is doubled." : "Doubled at " + selected.join(", ") + ".") +
      " Generation fails exactly at the doubled primes.";
    write("mask-state", status);
    write("onto-result", "At " + prime + (on ?
      " the comparison misses the one-sided summands." :
      " the comparison reaches every distinguished subspace."));
    const active = primes.filter((_,i) => sizes[i] > state.ringCut);
    byId("ring-cut").value = state.ringCut;
    write("ring-value", fractions[state.ringCut]);
    byId("ring-cut").setAttribute("aria-valuetext", fractions[state.ringCut]);
    write("ring-product", active.length ? active.map(p => "F(" + p + ")").join(" × ") : "One-element ring");
    write("ring-test", prime + (active.includes(prime) ?
      " has no inverse. Its factor is present." : " is a unit. Its factor is absent."));
    const diff = sizes.findIndex(x => x > 0);
    const witness = sizes[index] ? index : diff;
    write("bridge-result", witness < 0 ? "The profile agrees with the all-zero baseline at every displayed prime." :
      "At " + primes[witness] + " the torsion-free widths 1 and " + fractions[4 + sizes[witness]] +
      " rule out every chain to the all-zero profile.");
    byId("copies").classList.toggle("single", !on);
    byId("swap").disabled = !on;
    byId("swap").setAttribute("aria-pressed", String(swapped));
    write("piece", swapped ? "Right alone" : "Left alone");
    write("piece-a", swapped ? "0" : "1");
    write("piece-b", swapped ? "1" : "0");
    write("mean", on ? "(½ + ½) / 2 = ½" : "Original rank = ½");
    write("swap-result", !on ? "One copy at " + prime + ". The marks generate every distinguished subspace here." :
      swapped ? "The left summand has moved to the right. The marked half is unchanged." :
        "The marked half stays fixed. The left side alone has the same size, yet exchanging sides moves it.");
    const k = sizes[index];
    byId("profile-size").value = k;
    byId("profile-size").setAttribute("aria-valuetext", fractions[k]);
    write("request", fractions[k]);
    write("kernel-size", fractions[k]);
    write("width-size", fractions[4 + k]);
    byId("kernel-bar").value = k / 4;
    byId("width-bar").value = 1 + k / 4;
  }

// Fixed example at p=3. The editable consecutive depths below are independent.
  function notebooks(n) {
    const a = Math.min(2, n), b = Math.min(4, n);
    for (const button of all("[data-power]"))
      button.setAttribute("aria-pressed", Number(button.dataset.power) === n);
    for (const [lab, size] of [["a",a],["b",b]]) {
      all(".book-" + lab + " .book-bars i").forEach((node,i) => node.classList.toggle("filled",i < size));
      write("read-" + lab, size);
      byId("read-" + lab).setAttribute("aria-label", lab.toUpperCase() + ", kernel size " + size);
    }
    write("book-answer", "At ×" + 3**n + (a === b ? " both kernels measure " + a + "." :
        " the readings split, " + a + " and " + b + "."));
    write("book-pairs", "Full pairs at ×" + 3**n + " · A (" + a + ", " + (n+a) + ") · B (" + b + ", " + (n+b) + ")");
    write("book-reason", [
      "Only one layer is tested. Try adding another factor of 3.",
      "Two factors of 3 reach the last layer in A. Try ×27 to see if B has another layer.",
      "This is the first difference. Three factors of 3 expose an extra layer in B.",
      "B has now used all four layers. One more factor will confirm its depth.",
      "Neither kernel can grow further. The two depths are now certified."
    ][n - 1]);
  }

  // Inputs and all thresholds share the same exact denominator, 16.
  function fraction(i) {
    let d = 16;
    while (d > 1 && i % 2 === 0) { i /= 2; d /= 2; }
    return d === 1 ? String(i) : i + "/" + d;
  }

  function measureGrid() {
    const {wa,wb,level} = state;
    const step = 16 >> level;
    const rows = ["ticks","answers-a","answers-b"].map(byId);
    for (const row of rows) row.replaceChildren(row.firstElementChild);
    for (const [lab,w] of [["a",wa],["b",wb]]) {
      const control = byId("weight-" + lab);
      control.value = w;
      control.setAttribute("aria-valuetext",fraction(w));
      write("value-" + lab, fraction(w));
    }
    for (const b of all("button[data-level]"))
      b.setAttribute("aria-pressed",Number(b.dataset.level) === level);
    let first;
    byId("grid-table").dataset.level = level;
    for (let q=0; q<=16; q+=step) {
      const diff = (wa < q) !== (wb < q);
      if (diff && first === undefined) first = q;
      const tick = document.createElement("th");
      tick.scope = "col";
      const value = document.createElement("span");
      value.textContent = fraction(q);
      tick.append(value);
      if (diff) tick.classList.add("diff");
      rows[0].append(tick);
      for (const [row,w] of [[rows[1],wa],[rows[2],wb]]) {
        const cell = row.insertCell();
        cell.textContent = w < q ? "●" : "○";
        cell.setAttribute("aria-label",w < q ? "yes" : "no");
        cell.title = fraction(w) + (w < q ? " < " : " ≥ ") + fraction(q);
        if (diff) cell.className = "diff";
      }
    }
    const band = w => {
      const lo = w - w % step;
      return lo === 16 ? "{1}" : "[" + fraction(lo) + ", " + fraction(lo+step) + ")";
    };
    if (first !== undefined) {
      write("verdict","First difference at " + fraction(first) + ".");
      write("grid-reading", (wa < wb ? "A" : "B") + " is below this threshold. " +
        (wa < wb ? "B" : "A") + (Math.max(wa,wb) === first ? " is equal to it." : " is above it."));
      write("grid-next","The answers locate A in " + band(wa) + " and B in " + band(wb) + ".");
    } else {
      write("verdict","All " + (1 + 16/step) + " answers agree.");
      write("grid-reading", wa === 16 ? "Both weights must equal 1. The final answer is no." :
        "Both weights lie in " + band(wa) + ". Their difference is less than " + fraction(step) + ".");
      if (wa === wb) write("grid-next","The two inputs are equal. No finer threshold can separate them.");
      else {
        let finer = step / 2;
        const small = Math.min(wa,wb);
        while (Math.floor(small/finer) === Math.floor(Math.max(wa,wb)/finer)) finer /= 2;
        write("grid-next","Try " + fraction(finer) + ". The threshold " +
          fraction(small - small%finer + finer) + " separates them.");
      }
    }
  }

  function showPlan() {
    const p = Number(state.prime);
    const raw = state.probes.trim().replaceAll("−", "-");
    const tokens = raw ? raw.split(/[\s,]+/) : [];
    const invalid = tokens.length > 12 || tokens.some(t => !/^[+-]?[0-9]+$/.test(t) ||
                     !Number(t) || Math.abs(Number(t)) > 1e9);
    byId("probes").value = state.probes;
    byId("probes").setAttribute("aria-invalid", String(invalid));
    write("probes-prime", p);
    byId("probe-result").hidden = invalid;
    const rows = byId("probe-rows");
    rows.replaceChildren();
    if (invalid) {
      write("probes-explanation", tokens.some(t => /^[+-]?0+$/.test(t)) ?
        "Zero has no finite factor count. Replace it with a nonzero integer." :
        "Use nonzero integers separated by spaces, within the limits above.");
      write("probe-status", "Check the list before choosing depths.");
      return;
    }
    let depth = 1, sample = "", high = -1;
    const list = tokens.map(t => {
      const a = Number(t);
      let left = a, count = 0;
      while (left % p === 0) {left /= p; count++;}
      if (count > high) {
        high = count;
        sample = count ? [left, ...Array(count).fill(p)].join(" × ") + " = " + a + ". " :
                         "No test contains a factor of " + p + ". ";
      }
      depth = Math.max(depth, count);
      return [a,count];
    });
    const next = p ** (depth+1);
    write("probes-explanation", sample + "Choose the largest count, at least one, to cover the prime itself. Then add one layer to make the second tower.");
    write("probe-a","Depth " + depth);
    write("probe-b","Depth " + (depth+1));
    if (state.expose) list.push([next,depth+1]);
    for (const [a,n] of list) {
      const row = rows.insertRow();
      const reading = h => {const k = Math.min(n,h); return "(" + k + ", " + (k+n) + ")";};
      for (const v of [a,n,reading(depth),reading(depth+1)]) row.insertCell().textContent = v;
      if (n > depth) row.className = "separating";
    }
    const add = byId("probes-add");
    const full = tokens.length >= 12 || next > 1e9 || (raw+" "+next).length > 160;
    add.hidden = !state.expose || full;
    write("probe-status", state.expose ?
      "At " + next + " the shorter tower stops at " + depth + ". The taller one absorbs one more factor." +
      (full ? " Shorten the list or use smaller tests to rebuild here." : "") :
      "Depths " + depth + " and " + (depth+1) + " pass every test on the list. Predict the two readings at " + next + ".");
    write("probes-test",state.expose ? "Hide the extra test" : "3 · Test " + next + " on this pair");
    add.textContent = "4 · Add " + next + " and rebuild";
    add.onclick = () => update({probes:(raw+" "+next).trim(),expose:false});
  }

  byId("probes").oninput = e => update({probes:e.target.value,expose:false});
  byId("probes-test").onclick = () => update({expose:!state.expose});
  byId("probes-reset").onclick = () => update({prime:"3",probes:defaults.probes,expose:false});

  function update(changes) {
    if (Object.hasOwn(changes,"prime") && !Object.hasOwn(changes,"expose")) changes = {...changes,expose:false};
    if (Object.hasOwn(changes, "prime") && changes.prime !== state.prime && !Object.hasOwn(changes, "swapped"))
      changes = {...changes, swapped:false};
    state = {...state, ...changes};
    const changed = (...names) => names.some(name => Object.hasOwn(changes, name));
    if (changed("prime","probes","expose")) showPlan();
    if (changed("originOpen")) {
      byId("origin-toggle").setAttribute("aria-expanded", String(state.originOpen));
      write("origin-toggle", state.originOpen ? "Hide both full indices" : "Reveal both full indices");
    }
    if (changed("notebook")) notebooks(state.notebook);
    if (changed("wa","wb","level")) measureGrid();
    if (changed("scene","view","turn","prime","mask","sizes","multiplier")) drawStructure();
    if (changed("prime","layers","power")) {
      const {prime, layers, power} = state;
      byId("depth-prime").value = prime;
      byId("layers").value = layers;
      byId("power").value = power;
      write("depth-pair", layers + " and " + (layers + 1));
      write("factor-power", prime + "⁰¹²³⁴⁵"[power] + " = " + Number(prime) ** power);
      const a = Math.min(layers, power), b = Math.min(layers + 1, power);
      write("d-amount", a);
      write("e-amount", b);
      byId("d-bar").value = a;
      byId("e-bar").value = b;
      write("depth-proof", power <= layers ?
        "Both depths fit. The first separating multiplier is " + Number(prime) ** (layers + 1) + "." :
        "The smaller depth is certified as " + layers + ". " + (power > layers + 1 ?
          "The larger depth is also certified as " + (layers + 1) + "." :
          "The second kernel still fits every depth of at least " + (layers + 1) + "."));
      write("depth-result", a === b ?
        "Both kernels have size " + a + ". Multiply by " + Number(prime) ** (layers+1) + " to expose the next layer." :
        "The kernels differ by one. The full image indices are " + (a+power) + " and " + (b+power) + ".");
    }
    if (changed("ringCut","mask","swapped","sizes","prime")) families();
    if (changed("shift")) {
      const n = state.shift;
      all(".orbit-row b").forEach((cell,i) => {
        cell.textContent = i === 5 - n ? "●" : "0";
        cell.classList.toggle("active", i === 5 - n);
      });
      byId("back-shift").disabled = n === 0;
      byId("next-shift").disabled = n === 5;
      write("orbit-value", (n ? "After " + n + (n === 1 ? " shift" : " shifts") + " the vector is at −" + n + "." : "Start at 0.") +
        " The reduction stays fixed as a subspace." + (n === 5 ? " The orbit continues beyond this window." : ""));
    }
    if (changed("third")) {
      const vertical = state.third === "space";
      byId("third-line").value = state.third;
      byId("third-direction").setAttribute("d",vertical ? "M148 9L148 129" : "M31 89L264 89");
      write("span-count",vertical ? "3" : "2");
      write("span-reading",vertical ? "The vertical axis adds a direction. The three lines span a space of dimension 3." :
        "The diagonal adds no direction. The three lines span a plane of dimension 2.");
    }
    if (changed("prime", "z")) cut(state.z, state.prime);
    if (changed("prime", "multiplier")) gap(state.prime, state.multiplier);
    if (changed("support", "z")) overlap(state.z, state.support);
    if (changed("first", "second")) budget(state.first, state.second);
    if (changed("slope", "a", "b")) field(state.slope, state.a, state.b);
  }

  const predictions = {
    cut: ["3", {z:100}, "All three decrease. The same smaller tail appears in each reading."],
    gap: ["last", {multiplier:"p"}, "Reduce first and multiplication by the prime kills every vector. Multiply first over the rationals and the image is still U."],
    overlap: ["half", {z:0, support:"same"}, "Intersecting a subspace with itself returns it. Change the label to see a quarter."],
    budget: ["yes", {first:1, second:1}, "Both primes contribute one half before weighting. Their weighted sum is ½ log 6."],
    field: ["same", {slope:1, a:2, b:1}, "The values are θ² and θ. Both are nonzero, so both ranks are one."]
  };
  for (const button of all("[data-guess]")) {
    button.onclick = () => {
      const {guess, answer} = button.dataset;
      const [correct, changes, why] = predictions[guess];
      update(changes);
      button.setAttribute("aria-pressed", "true");
      write("answer-" + guess, (answer === correct ? "Correct. " : "Incorrect. ") + why);
    };
  }
  for (const button of all("[data-z]")) button.onclick = () => update({z:Number(button.dataset.z)});
  for (const button of all("[data-overlap-z]")) button.onclick = () => update({z:Number(button.dataset.overlapZ)});
  for (const key of ["z","first","second","layers","power"]) {
    byId(key).oninput = () => update({[key]:byId(key).valueAsNumber});
  }
  for (const b of all("[data-scene]")) b.onclick = () => update({scene:b.dataset.scene});
  for (const b of all("[data-view]")) b.onclick = () => update({view:b.dataset.view});
  byId("turn").oninput = e => update({turn:e.target.valueAsNumber});
  byId("atlas-factor").onchange = e => update({multiplier:e.target.value});
  byId("atlas-double").onclick = () => toggleCopy(state.prime);
  for (const key of ["prime","place","depth-prime","atlas-prime"]) byId(key).onchange = () => update({prime:byId(key).value});
  byId("multiplier").onchange = () => update({multiplier:byId("multiplier").value});
  for (const key of ["slope","a","b"]) byId(key).onchange = () => update({[key]:byId(key).selectedIndex});
  byId("support").onchange = () => update({support:byId("support").value});
  byId("reset-overlap").onclick = () => update({z:defaults.z,support:defaults.support});
  for (const button of all("[data-column]")) button.onclick = () => {
    const n = Number(button.dataset.column);
    update({first:Number(n % 2 === 0),second:n === 9 ? 2 : Number(n % 3 === 0)});
  };
  byId("reset-cut").onclick = () => update({z:defaults.z});
  byId("reset-gap").onclick = () => update({multiplier:defaults.multiplier});
  byId("reset-budget").onclick = () => update({first:defaults.first,second:defaults.second});
  byId("fixed").onclick = () => update({slope:1});
  byId("zero").onclick = () => update({a:0,b:0});
  byId("reset-field").onclick = () => update({slope:defaults.slope,a:defaults.a,b:defaults.b});
  byId("next-shift").onclick = () => update({shift:Math.min(5,state.shift+1)});
  byId("back-shift").onclick = () => update({shift:Math.max(0,state.shift-1)});
  byId("reset-shift").onclick = () => update({shift:0});
  byId("third-line").onchange = () => update({third:byId("third-line").value});
  for (const button of all("[data-double]")) button.onclick = () => toggleCopy(button.dataset.double);
  function toggleCopy(prime) {
    update({prime, mask:state.mask ^ (1 << primes.indexOf(prime)), swapped:false});
  };
  for (const button of all("[data-edit]")) button.onclick = () => update({prime:button.dataset.edit});
  byId("swap").onclick = () => update({swapped:!state.swapped});
  byId("profile-size").oninput = byId("atlas-size").oninput = event => {
    const sizes = [...state.sizes];
    sizes[primes.indexOf(state.prime)] = event.currentTarget.valueAsNumber;
    update({sizes});
  };
  byId("reset-depth").onclick = () => update({layers:1,power:1,probes:defaults.probes, expose:false});
  byId("reset-mask").onclick = () => update({mask:0,swapped:false});
  byId("ring-cut").oninput = event => update({ringCut:event.currentTarget.valueAsNumber});
  byId("origin-toggle").onclick = () => update({originOpen:!state.originOpen});
  byId("reset-profiles").onclick = () => update({sizes:defaults.sizes,ringCut:defaults.ringCut,originOpen:false});
  for (const button of all("[data-power]"))
    button.onclick = () => update({notebook:Number(button.dataset.power)});
  for (const button of all("button[data-level]"))
    button.onclick = () => update({level:Number(button.dataset.level)});
  byId("weight-a").oninput = event => update({wa:event.currentTarget.valueAsNumber});
  byId("weight-b").oninput = event => update({wb:event.currentTarget.valueAsNumber});
  byId("reset-grid").onclick = () => update({wa:defaults.wa,wb:defaults.wb,level:defaults.level});
  byId("reset-all").onclick = () => update(defaults);

  // Fragment navigation keeps one live experiment. On leaving the document,
  // retain its full state, including the five profiles and the doubling mask.
  window.addEventListener("pagehide", () => {
    history.replaceState({...history.state, shtukaData:state}, "");
  });
  window.addEventListener("pageshow", () => {
    // The browser may restore only native inputs after the first layout.
    // Redraw all values together, even when the page came from the back cache.
    const saved = history.state?.shtukaData ?? state;
    update(saved);
    requestAnimationFrame(() => update(state));
  });

  let collapsed = [];
  window.addEventListener("beforeprint", () => {
    collapsed = all("details:not([open])");
    for (const node of collapsed) node.open = true;
  });
  window.addEventListener("afterprint", () => {
    for (const node of collapsed) node.open = false;
  });
  update(history.state?.shtukaData ?? defaults);
  document.documentElement.classList.add("ready");
})();

// A guide link can be reached by scrolling from a URL with no fragment.
// Restore the corresponding keyboard position on Back. Leave scroll to the browser.
(() => {
  const entries = Array.from(document.querySelectorAll('a[href="#rules"]'));
  entries.forEach((link, index) => link.addEventListener("click", event => {
    if (event.defaultPrevented || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    if (location.hash === "#rules") return;
    history.replaceState({...history.state, ruleOrigin:index}, "");
  }));
  addEventListener("hashchange", event => {
    if (location.hash === "#rules") {
      document.getElementById("rules")?.focus({preventScroll:true});
      return;
    }
    if (new URL(event.oldURL).hash !== "#rules") return;
    const origin = entries[history.state?.ruleOrigin];
    if (origin) origin.focus({preventScroll:true});
  });
})();
