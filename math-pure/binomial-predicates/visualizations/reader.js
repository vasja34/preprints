"use strict";
(() => {
  const NS = "http://www.w3.org/2000/svg";
  const get = id => document.getElementById(id);
  const set = (id, text) => { get(id).textContent = text; };
  const attr = (id, k, v) => get(id).setAttribute(k, v);
  const el = (tag, attrs = {}, text = null) => {
    const n = document.createElementNS(NS, tag);
    for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, String(v));
    if (text !== null) n.textContent = text;
    return n;
  };
  const h = (tag, text, cls = "") => {
    const n = document.createElement(tag);
    if (cls) n.className = cls;
    if (text !== null && text !== undefined) n.textContent = String(text);
    return n;
  };

  let state = history.state?.bp ? { ...initialLabState, ...history.state.bp } : { ...initialLabState };

  function minFac(n) {
    if (n <= 1) return 1;
    if (n % 2 === 0) return 2;
    for (let d = 3; d * d <= n; d += 2) if (n % d === 0) return d;
    return n;
  }
  function gcd(a, b) {
    a = Math.abs(a); b = Math.abs(b);
    while (b) { const t = a % b; a = b; b = t; }
    return a;
  }
  function binomModBig(n, k) {
    const N = BigInt(n);
    let num = 1n, den = 1n;
    for (let j = 1n; j <= BigInt(k); j++) {
      num *= N + j;
      den *= j;
    }
    return Number((num / den) % N);
  }
  function divisorMass(n, k) {
    let s = 0;
    for (let i = 2; i <= k; i++) if (n % i === 0) s += Math.floor(n / i);
    return s;
  }
  function facGcd(n, k) {
    let a = 1;
    for (let i = 1; i <= k; i++) a = (a * i) % n;
    return gcd(n, a);
  }
  function bitLen(n) { return n.toString(2).length; }
  function modPow(base, exp, mod) {
    let b = BigInt(((base % mod) + mod) % mod), e = BigInt(exp), m = BigInt(mod), acc = 1n;
    while (e > 0n) {
      if (e & 1n) acc = (acc * b) % m;
      b = (b * b) % m;
      e >>= 1n;
    }
    return Number(acc);
  }
  function modInv(a, p) { return modPow(a, p - 2, p); }

  function traceSharp(n) {
    let cur = n;
    const factors = [], steps = [];
    let bill = 0;
    while (cur >= 2) {
      const p = minFac(cur);
      let t = 1;
      while (true) {
        const k = (1 << (t + 1)) - 1;
        const yes = p <= k;
        bill += k;
        steps.push({
          j: cur, k, lim: 2 * p, yes,
          action: yes ? `Sweep hit: p*(${cur}) ∈ [${1 << t}, ${k}]` : `Sweep miss: p*(${cur}) ≥ ${k + 1}`
        });
        if (yes) break;
        t++;
      }
      let lo = 1 << t, hi = (1 << (t + 1)) - 1;
      while (lo < hi) {
        const mid = lo + Math.floor((hi - lo) / 2);
        const yes = p <= mid;
        bill += mid;
        if (yes) hi = mid; else lo = mid + 1;
        steps.push({
          j: cur, k: mid, lim: 2 * p, yes,
          action: lo === hi ? `Found prime factor ${lo}; divide ${cur}/${lo} = ${cur / lo}` : `Bisect: p*(${cur}) ∈ [${lo}, ${hi}]`
        });
      }
      factors.push(lo);
      cur /= lo;
    }
    return { factors, steps, queries: steps.length, bill };
  }

  function traceBaseline(n) {
    let cur = n, queries = 0, bill = 0;
    while (cur >= 2) {
      const p = minFac(cur);
      let a = 1;
      while (true) {
        const k = 2 * a;
        queries++; bill += k;
        if (p <= k) break;
        a = k;
      }
      for (let step = Math.floor(a / 2); step > 0; step = Math.floor(step / 2)) {
        const k = a + step;
        queries++; bill += k;
        if (p > k) a = k;
      }
      cur /= a + 1;
    }
    return { queries, bill };
  }

  function renderBet() {
    const b = state.bet;
    attr("betReveal", "visibility", b ? "visible" : "hidden");
    for (const [id, key] of [["bet35", "35"], ["bet85", "85"], ["betBoth", "both"]]) {
      attr(id, "aria-pressed", String(b === key));
    }
    if (!b) {
      set("answer", "Choose a prediction to reveal C(35, 10) mod 35 and C(85, 10) mod 85.");
    } else if (b === "85") {
      set("answer", "Yes — only 85 collapses! C(85, 10) ≡ 1 (mod 85) because no prime lies in (5, 10) and 5 | (17 + 3). Meanwhile C(35, 10) ≡ 6 (mod 35) survives thanks to the extra factor 7 in (5, 10).");
    } else {
      set("answer", "Not quite — only 85 collapses. For N = 35, the second prime factor 7 lies in (5, 10) and keeps C(35, 10) ≡ 6 (mod 35), whereas C(85, 10) ≡ 1 (mod 85) falls silent.");
    }
  }

  function renderStaircase() {
    const n = Math.max(2, Math.min(500, Math.round(Number(state.n) || 35)));
    state.n = n;
    const p = minFac(n);
    const maxK = 2 * p;
    const k = Math.max(0, Math.min(maxK, Math.round(Number(state.k) || 0)));
    state.k = k;
    get("inputN").value = String(n);
    get("sliderK").max = String(maxK);
    get("sliderK").value = String(k);
    set("valK", String(k));
    for (const btn of get("presets").querySelectorAll("button[data-n]")) {
      btn.setAttribute("aria-pressed", String(Number(btn.dataset.n) === n));
    }

    const rows = [];
    for (let i = 0; i <= maxK; i++) {
      const res = binomModBig(n, i);
      const mass = divisorMass(n, i);
      const g = facGcd(n, i);
      rows.push({ k: i, res, mass, g, bit: res !== 1 ? 1 : 0, safe: i < maxK });
    }
    const cur = rows[k];
    const bdry = rows[maxK];
    const isComposite = p < n;
    const collapsed = isComposite && bdry.res === 1;

    set("stairSummary", `N = ${n} (${isComposite ? "composite, p* = " + p : "prime"}) · safe window 0 ≤ k < ${maxK} · C(${n}, ${k}) ≡ ${cur.res} (mod ${n})`);
    if (cur.safe) {
      set("stairStatus", `Safe probe inside [0, ${maxK - 1}]: mass(${n}, ${k}) = ${cur.mass} < ${n}, gcd(${n}, ${k}!) = ${cur.g}, binomial bit = ${cur.bit} (${cur.bit === (k >= p ? 1 : 0) ? "matches p* ≤ k exactly" : "mismatch"}).`);
    } else if (collapsed) {
      set("stairStatus", `Boundary k = 2p* = ${maxK}: SILENT COLLAPSE! C(${n}, ${maxK}) ≡ 1 (mod ${n}) gives bit 0 even though gcd(${n}, ${maxK}!) = ${cur.g} > 1.`);
    } else if (isComposite) {
      set("stairStatus", `Boundary k = 2p* = ${maxK}: survives with C(${n}, ${maxK}) ≡ ${cur.res} (mod ${n}) (excess ${(cur.res + n - 1) % n}), though unsafe skips are disallowed in general.`);
    } else {
      set("stairStatus", `Prime N = ${n}: at k = 2p* = ${maxK}, C(${n}, ${maxK}) ≡ ${cur.res} (mod ${n}).`);
    }

    const warn = get("unsafeMsg");
    if (state.unsafeAttempt) {
      warn.hidden = false;
      warn.textContent = collapsed
        ? `Rejected unsafe skip to k = ${maxK}: on N = ${n}, C(${n}, ${maxK}) ≡ 1 (mod ${n}) silently returns 0 and would misdirect an unbounded search past p* = ${p}.`
        : `Unsafe skip to k = ${maxK} is outside [0, ${maxK - 1}]: even though N = ${n} happens to give residue ${bdry.res}, the same jump k = 2p* fails silently on composites like 9, 10, and 85.`;
    } else {
      warn.hidden = true;
    }

    const svg = get("stairSvg");
    svg.replaceChildren();
    const x0 = 42, x1 = 568, y0 = 148, y1 = 22;
    const dx = (x1 - x0) / Math.max(1, maxK);
    const boundaryX = x0 + (maxK - 0.35) * dx;
    svg.append(
      el("rect", { x: x0, y: y1, width: Math.max(8, boundaryX - x0), height: y0 - y1, fill: "#eef4fa" }),
      el("rect", { x: boundaryX, y: y1, width: x1 - boundaryX + 14, height: y0 - y1, fill: "#fbe9ed" }),
      el("line", { x1: boundaryX, y1: y1, x2: boundaryX, y2: y0, stroke: "#842f42", "stroke-dasharray": "5 3", "stroke-width": 1.6 }),
      el("line", { x1: x0, y1: y0, x2: x1 + 14, y2: y0, stroke: "#65788f" }),
      el("line", { x1: x0, y1: y0, x2: x0, y2: y1 - 4, stroke: "#65788f" })
    );
    const maxVal = Math.max(2, ...rows.map(r => r.res));
    const py = v => y0 - 10 - (v / maxVal) * (y0 - y1 - 24);
    svg.append(el("line", { x1: x0, y1: py(1), x2: x1 + 12, y2: py(1), stroke: "#196e70", "stroke-dasharray": "3 3" }));
    let dPath = "";
    rows.forEach((r, idx) => {
      const cx = x0 + idx * dx, cy = py(r.res);
      dPath += (idx === 0 ? `M${cx.toFixed(1)} ${cy.toFixed(1)}` : `L${cx.toFixed(1)} ${cy.toFixed(1)}`);
    });
    svg.append(el("path", { d: dPath, fill: "none", stroke: "#244d88", "stroke-width": 2.2 }));
    rows.forEach((r, idx) => {
      const cx = x0 + idx * dx, cy = py(r.res);
      const isSelected = idx === k;
      const fill = !r.safe && collapsed ? "#842f42" : isSelected ? "#71426e" : "#244d88";
      svg.append(el("circle", { cx, cy, r: isSelected ? 5.5 : 3.2, fill }));
      if (maxK <= 16 || idx === 0 || idx === p || idx === maxK || idx === k) {
        svg.append(el("text", { x: cx, y: 166, "text-anchor": "middle", "font-size": 11, fill: idx === maxK ? "#842f42" : "#202737" }, String(idx)));
      }
    });
    svg.append(
      el("text", { x: x0 + 6, y: 15, "font-size": 11.5, fill: "#244d88", "font-weight": 700 }, `Safe window 0 ≤ k < ${maxK}`),
      el("text", { x: x1 + 10, y: 15, "text-anchor": "end", "font-size": 11.5, fill: "#842f42", "font-weight": 700 }, `2p* = ${maxK}`)
    );

    const tbody = get("stairRows");
    tbody.replaceChildren();
    for (const r of rows) {
      const tr = document.createElement("tr");
      if (r.k === k) tr.setAttribute("aria-current", "true");
      if (!r.safe) tr.className = "cliff";
      tr.append(
        h("td", r.k), h("td", r.res), h("td", r.mass), h("td", r.g),
        h("td", r.bit ? "1 (ringing)" : "0 (silent)", "txt"),
        h("td", r.safe ? "Safe" : !isComposite ? "Cliff (prime)" : collapsed ? "Cliff: collapse" : "Cliff: survives", "txt")
      );
      tbody.append(tr);
    }
  }

  function renderFactor() {
    const n = Math.max(2, Math.min(12000, Math.round(Number(state.factorN) || 35)));
    state.factorN = n;
    get("factorInput").value = String(n);
    const sharp = traceSharp(n);
    const base = traceBaseline(n);
    const cap = 2 * (bitLen(n) - 1);
    const idx = Math.max(1, Math.min(sharp.queries, Math.round(Number(state.stepIdx) || 1)));
    state.stepIdx = idx;
    get("stepSlider").max = String(sharp.queries);
    get("stepSlider").value = String(idx);
    set("stepOut", `${idx} / ${sharp.queries}`);
    get("stepPrev").disabled = idx <= 1;
    get("stepNext").disabled = idx >= sharp.queries;

    set("factorHeadline", `${n} = ${sharp.factors.join(" × ")} · ${sharp.queries} sharp queries (cap ${cap}) · direct tariff ${sharp.bill}`);
    const diff = base.queries - sharp.queries;
    const cmpText = diff > 0
      ? `saves ${diff} ${diff === 1 ? "query" : "queries"}`
      : diff < 0
        ? `uses ${-diff} more ${-diff === 1 ? "query" : "queries"} on even factors to protect worst-case 2(b−1)`
        : "ties on query count";
    set("factorCompare", `Baseline power-of-two schedule needs ${base.queries} queries (tariff ${base.bill}). Sharp doubling-minus-one ${cmpText} and satisfies ${sharp.queries} ≤ 2(${bitLen(n)}−1) = ${cap}.`);

    const st = sharp.steps[idx - 1];
    set("stepDetail", `Step ${idx} on J = ${st.j}: query k = ${st.k} (safe limit 2p* = ${st.lim}) → ${st.yes ? "Yes" : "No"}. ${st.action}.`);

    const tbody = get("factorRows");
    tbody.replaceChildren();
    sharp.steps.forEach((s, i) => {
      const tr = document.createElement("tr");
      if (i + 1 === idx) tr.setAttribute("aria-current", "true");
      tr.append(h("td", i + 1), h("td", s.j), h("td", s.k), h("td", s.lim), h("td", s.yes ? "Yes (1)" : "No (0)", "txt"), h("td", s.action, "txt"));
      tbody.append(tr);
    });
  }

  function renderPacking() {
    const M = Math.max(2, Math.min(12, Math.round(Number(state.branchesM) || 3)));
    const d = Math.max(1, Math.min(6, Math.round(Number(state.wiresD) || 2)));
    state.branchesM = M; state.wiresD = d;
    get("branchesM").value = String(M);
    get("wiresD").value = String(d);
    set("outM", String(M));
    set("outD", String(d));

    const maxBlock = Math.ceil(M / d);
    const sens = Math.min(1, d / M);
    const pack = 1 / maxBlock;
    const g = gcd(d, M);
    const sensStr = d >= M ? "1" : `${d / g}/${M / g}`;
    set("packFormula", `M = ${M}, d = ${d} · Sensitivity bound ${sensStr} ≈ ${sens.toFixed(4)} vs. linear packing cap 1/${maxBlock} ≈ ${pack.toFixed(4)}`);
    if (pack < sens - 1e-12) {
      set("packExplain", `Strict packing gap (1/${maxBlock} < ${sensStr}): partitioning ${M} branches across ${d} linear wires forces at least one block of size ${maxBlock}, capping simultaneous visibility at 1/${maxBlock} by Lavi's vector-packing theorem.`);
    } else {
      set("packExplain", `Exact match (${sensStr} = 1/${maxBlock}): ${M} branches divide evenly across ${d} wires with ${maxBlock} branch${maxBlock > 1 ? "es" : ""} per wire.`);
    }

    const svg = get("packSvg");
    svg.replaceChildren();
    const usedWires = Math.min(d, M);
    const baseSize = Math.floor(M / usedWires);
    const rem = M % usedWires;
    const boxW = Math.min(165, (576 - (usedWires - 1) * 10) / usedWires);
    let nextP = 1;
    for (let w = 0; w < usedWires; w++) {
      const sz = baseSize + (w < rem ? 1 : 0);
      const x = 12 + w * (boxW + 10);
      const color = w % 2 === 0 ? "#244d88" : "#71426e";
      const fill = w % 2 === 0 ? "#eef4fa" : "#f5ecf4";
      svg.append(el("rect", { x, y: 18, width: boxW, height: 92, rx: 4, fill, stroke: color, "stroke-width": 1.6 }));
      svg.append(el("text", { x: x + boxW / 2, y: 38, "text-anchor": "middle", "font-size": 12, "font-weight": 700, fill: color }, `Wire ${w + 1} (cap 1/${sz})`));
      const names = [];
      for (let j = 0; j < sz; j++) names.push(`p${nextP++}`);
      svg.append(el("text", { x: x + boxW / 2, y: 74, "text-anchor": "middle", "font-size": 12, fill: "#202737" }, `{${names.join(", ")}}`));
    }
  }

  function renderWalsh() {
    const e = [state.e2, state.e5, state.e7].map(v => Math.max(-4, Math.min(3, Math.round(Number(v) || 0))));
    [state.e2, state.e5, state.e7] = e;
    get("selE2").value = String(e[0]);
    get("selE5").value = String(e[1]);
    get("selE7").value = String(e[2]);

    let num = 1, den = 1;
    for (let j = 0; j < 3; j++) {
      if (e[j] >= 0) num *= WALSH_SUPPORT[j] ** e[j];
      else den *= WALSH_SUPPORT[j] ** (-e[j]);
    }
    const fracStr = den === 1 ? String(num) : `${num}/${den}`;

    const acc = [0, 0, 0];
    const groups = [];
    const tbody = get("walshRows");
    tbody.replaceChildren();
    for (let k = 0; k < 3; k++) {
      const m = 1 << (k + 2);
      let dNum = 1;
      for (let j = 0; j < 3; j++) dNum *= WALSH_SUPPORT[j] ** acc[j];
      const delta = [e[0] - acc[0], e[1] - acc[1], e[2] - acc[2]];
      const rawBits = WALSH_PRIMES.map(p => {
        let u = 1;
        for (let j = 0; j < 3; j++) {
          const r = WALSH_SUPPORT[j];
          if (delta[j] >= 0) u = (u * modPow(r, delta[j], p)) % p;
          else u = (u * modPow(modInv(r, p), -delta[j], p)) % p;
        }
        return modPow(u, (p - 1) / m, p) === 1 ? 0 : 1;
      });
      const decoded = WALSH_INV.map(row => (row[0] * rawBits[0] + row[1] * rawBits[1] + row[2] * rawBits[2]) & 1);
      for (let j = 0; j < 3; j++) acc[j] += decoded[j] << k;
      groups.push(rawBits.join(""));
      const tr = document.createElement("tr");
      tr.append(
        h("td", k), h("td", m), h("td", `2^${acc[0] - (decoded[0] << k)}·5^${acc[1] - (decoded[1] << k)}·7^${acc[2] - (decoded[2] << k)} = ${dNum}`, "txt"),
        h("td", `(${rawBits.join(", ")})`, "txt"), h("td", `(${decoded.join(", ")})`, "txt"), h("td", `(${acc.join(", ")})`, "txt")
      );
      tbody.append(tr);
    }
    const signed = acc.map(v => (v >= 4 ? v - 8 : v));
    set("walshTarget", `Target a = ${fracStr} = 2^(${e[0]}) · 5^(${e[1]}) · 7^(${e[2]}) → recovered (${signed.join(", ")}) in 9 bits`);
    set("walshCode", `9-bit codeword: ${groups.join(" · ")} (all 512 codewords distinct; lifted modulus m_k = 2^(k+2) avoids Grunwald–Wang collapse at p = 401).`);
  }

  function renderAll(push = false) {
    renderBet();
    renderStaircase();
    renderFactor();
    renderPacking();
    renderWalsh();
    if (push) history.pushState({ bp: state }, "");
    else history.replaceState({ bp: state }, "");
  }

  for (const id of ["selE2", "selE5", "selE7"]) {
    const sel = get(id);
    for (let v = -4; v <= 3; v++) {
      const opt = document.createElement("option");
      opt.value = String(v);
      opt.textContent = String(v);
      sel.append(opt);
    }
  }

  get("bet35").onclick = () => { state.bet = "35"; renderAll(true); };
  get("bet85").onclick = () => { state.bet = "85"; renderAll(true); };
  get("betBoth").onclick = () => { state.bet = "both"; renderAll(true); };
  get("betReset").onclick = () => { state.bet = ""; renderAll(true); };

  for (const btn of get("presets").querySelectorAll("button[data-n]")) {
    btn.onclick = () => {
      const n = Number(btn.dataset.n);
      state.n = n; state.k = minFac(n); state.unsafeAttempt = false;
      renderAll(true);
    };
  }
  get("inputN").onchange = () => {
    const n = Math.max(2, Math.min(500, Math.round(Number(get("inputN").value) || 35)));
    state.n = n; state.k = minFac(n); state.unsafeAttempt = false;
    renderAll(true);
  };
  get("sliderK").oninput = () => {
    state.k = Number(get("sliderK").value);
    state.unsafeAttempt = false;
    renderStaircase();
  };
  get("sliderK").onchange = () => renderAll(true);
  get("tryUnsafe").onclick = () => {
    state.k = 2 * minFac(state.n);
    state.unsafeAttempt = true;
    renderAll(true);
  };

  get("factorInput").onchange = () => { state.factorN = Number(get("factorInput").value); state.stepIdx = 1; renderAll(true); };
  for (const [id, val] of [["fac35", 35], ["fac85", 85], ["fac243", 243], ["fac1001", 1001], ["fac8137", 8137]]) {
    get(id).onclick = () => { state.factorN = val; state.stepIdx = 1; renderAll(true); };
  }
  get("stepPrev").onclick = () => { state.stepIdx = Math.max(1, state.stepIdx - 1); renderAll(true); };
  get("stepNext").onclick = () => { state.stepIdx = state.stepIdx + 1; renderAll(true); };
  get("stepSlider").oninput = () => { state.stepIdx = Number(get("stepSlider").value); renderFactor(); };
  get("stepSlider").onchange = () => renderAll(true);

  get("branchesM").oninput = () => { state.branchesM = Number(get("branchesM").value); renderPacking(); };
  get("branchesM").onchange = () => renderAll(true);
  get("wiresD").oninput = () => { state.wiresD = Number(get("wiresD").value); renderPacking(); };
  get("wiresD").onchange = () => renderAll(true);
  get("packReset").onclick = () => { state.branchesM = 3; state.wiresD = 2; renderAll(true); };

  get("selE2").onchange = () => { state.e2 = Number(get("selE2").value); renderAll(true); };
  get("selE5").onchange = () => { state.e5 = Number(get("selE5").value); renderAll(true); };
  get("selE7").onchange = () => { state.e7 = Number(get("selE7").value); renderAll(true); };
  get("walsh20_7").onclick = () => { state.e2 = 2; state.e5 = 1; state.e7 = -1; renderAll(true); };

  window.addEventListener("popstate", ev => {
    state = ev.state?.bp ? { ...initialLabState, ...ev.state.bp } : { ...initialLabState };
    renderAll(false);
  });

  renderAll(false);
  document.documentElement.classList.add("ready");
})();
