(() => {
  const byId = (id) => document.getElementById(id);

  const revealBet = (mode) => {
    const ans = byId("answer");
    const box = byId("betReveal");
    if (mode === "reset") {
      box.setAttribute("visibility", "hidden");
      ans.textContent = "Choose a prediction to compare the shorter route and the adaptive 6-smooth clock.";
      return;
    }
    box.setAttribute("visibility", "visible");
    if (mode === "shorter") {
      ans.textContent = "Not quite: A pays 100 × 10 = 1,000 while 20%-shorter B pays 80 × 13 = 1,040 (+4% slower because v/u = 1.30 > 1.25 = a/b). And on order 60, x = 16 never returns under any 6-smooth tick.";
    } else if (mode === "adaptive") {
      ans.textContent = "Not quite: gcd(5, 6) = 1 forces 5 | tx ⇔ 5 | x for EVERY 6-smooth tick t, even with an adaptive oracle! So x = 16 never returns (12/60 survival), and B = 1,040 > A = 1,000.";
    } else {
      ans.textContent = "Spot on! Route B is slower (1,040 > 1,000 since v/u = 1.30 > 1.25 = a/b), and coprime factor 5 cancels identically on order 60 so x = 15 returns while x = 16 never returns (12/60 = 1/5).";
    }
  };

  byId("betShorter").addEventListener("click", () => revealBet("shorter"));
  byId("betAdaptive").addEventListener("click", () => revealBet("adaptive"));
  byId("betBothFail").addEventListener("click", () => revealBet("both"));
  byId("betReset").addEventListener("click", () => revealBet("reset"));

  const updateCost = () => {
    const a = Math.max(1, Number(byId("costA").value) || 100);
    const u = Math.max(1, Number(byId("costU").value) || 10);
    const b = Math.max(1, Number(byId("costB").value) || 80);
    const v = Math.max(1, Number(byId("costV").value) || 13);
    const base = a * u;
    const next = b * v;
    const pctCost = (((next - base) / base) * 100).toFixed(2);
    const pctStart = (((b - a) / a) * 100).toFixed(2);
    const vu = (v / u).toFixed(3);
    const ab = (a / b).toFixed(3);
    const verdict = next > base ? "SLOWER" : next < base ? "FASTER" : "TIED";
    const cmp = next > base ? ">" : next < base ? "<" : "=";
    const signC = next >= base ? "+" : "";
    const signS = b >= a ? "+" : "";
    byId("costReadout").textContent =
      `Base au = ${base.toLocaleString()} vs. New bv = ${next.toLocaleString()} (${signC}${pctCost}% ${verdict} with ${signS}${pctStart}% starts: v/u = ${vu} ${cmp} a/b = ${ab}).`;
  };
  ["costA", "costU", "costB", "costV"].forEach((id) => byId(id).addEventListener("input", updateCost));

  const updateDepth = () => {
    const t = Math.max(1, Number(byId("depthT").value) || 4);
    byId("depthTVal").textContent = String(t);
    const denom = (12 + 3 * t) * (12 + 3 * t);
    const val = (t / denom).toFixed(6);
    const peakTag = t === 4 ? " = 1 / 144 (EXACT UNIQUE PEAK at t* = a/b = 4)" : " < 1 / 144 = 0.006944 (suboptimal vs. t* = 4)";
    byId("depthReadout").textContent = `f(${t}) = ${t} / (12 + 3·${t})² = ${t} / ${denom} = ${val}${peakTag}.`;
  };
  byId("depthT").addEventListener("input", updateDepth);

  const updatePaired = () => {
    const key = byId("pairedSelect").value;
    const rec = LAB_DATA.pairedCases[key];
    const total = rec.both + rec.onlyBase;
    const flips = rec.onlyBase + rec.onlyNew;
    const pct = ((flips / rec.n) * 100).toFixed(2);
    const union = rec.both + flips;
    const extra = rec.baseAvg > 0 ? ` Mean starts: ${rec.baseAvg.toLocaleString()} → ${rec.newAvg.toLocaleString()}.` : "";
    byId("pairedReadout").textContent =
      `Totals tied: ${total} = ${total} (net = 0), yet ${flips} / ${rec.n.toLocaleString()} (${pct}%) inputs flip (both = ${rec.both}, gained = ${rec.onlyNew}, lost = ${rec.onlyBase}, neither = ${rec.neither}, union = ${union}).${extra}`;
  };
  byId("pairedSelect").addEventListener("change", updatePaired);

  const updateBracket = () => {
    const h = Math.max(8, Number(byId("brkH").value) || 100);
    const a = Math.max(0, Math.min(h - 1, Number(byId("brkA").value) || 0));
    const b = Math.max(0, Math.min(h - 2, Number(byId("brkB").value) || 0));
    const d = Math.max(3, Number(byId("brkD").value) || 5);
    const ab = a * b;
    const z = Math.floor(ab / h);
    const q = Math.floor(z / d);
    const r = z % d;
    const unique = r + 3 <= d;
    const msg = unique
      ? `unique bucket {${q}} (r + 3 = ${r + 3} ≤ ${d})`
      : `two-bucket confinement {${q}, ${q + 1}} (r + 3 = ${r + 3} > ${d})`;
    byId("bracketReadout").textContent =
      `ab = ${ab.toLocaleString()}, z = ⌊${ab}/${h}⌋ = ${z} ⇒ sharp width-3 bracket w ∈ [${z}, ${z + 3}). With D = ${d}: ${z} = ${q}·${d} + ${r} ⇒ ${msg}.`;
    const pills = byId("bracketPills");
    pills.textContent = "";
    const items = unique
      ? [{ label: `Unique bucket q = ${q}`, cls: "pill hit" }, { label: `Range [${q * d}, ${(q + 1) * d})`, cls: "pill" }]
      : [{ label: `Lower bucket q = ${q}`, cls: "pill amber" }, { label: `Upper bucket q + 1 = ${q + 1}`, cls: "pill miss" }];
    items.forEach((it) => {
      const span = document.createElement("span");
      span.className = it.cls;
      span.textContent = it.label;
      pills.appendChild(span);
    });
  };
  ["brkH", "brkA", "brkB", "brkD"].forEach((id) => byId(id).addEventListener("input", updateBracket));
  byId("bracketPresets").querySelectorAll("button").forEach((btn) => {
    btn.addEventListener("click", () => {
      byId("bracketPresets").querySelectorAll("button").forEach((b) => b.classList.remove("active"));
      btn.classList.add("active");
      byId("brkH").value = btn.dataset.h;
      byId("brkA").value = btn.dataset.a;
      byId("brkB").value = btn.dataset.b;
      byId("brkD").value = btn.dataset.d;
      updateBracket();
    });
  });

  const updateClock = () => {
    const rec = LAB_DATA.clockPresets[byId("clockPreset").value];
    const xInput = byId("clockX");
    xInput.max = String(rec.m - 1);
    const x = Math.max(0, Math.min(rec.m - 1, Number(xInput.value) || 0));
    const ret = x % rec.h === 0;
    const status = ret
      ? `state x = ${x} RETURNS at tick t = ${rec.s} (${rec.h} ∣ ${x})`
      : `state x = ${x} NEVER returns under any ${rec.d}-smooth tick (${rec.h} ∤ ${x})`;
    byId("clockReadout").textContent =
      `D = ${rec.d}, order ${rec.m} = ${rec.s} · ${rec.h} (s = ${rec.s} supported, h = ${rec.h} coprime): ${status}; exactly ${rec.returning} / ${rec.m} states return (1/${rec.h}).`;
  };
  byId("clockPreset").addEventListener("change", updateClock);
  byId("clockX").addEventListener("input", updateClock);

  const updateWindow = () => {
    const horizon = 7;
    const a = Math.max(0, Math.min(horizon + 1, Number(byId("winA").value) || 0));
    const b = Math.max(0, Math.min(horizon + 1, Number(byId("winB").value) || 0));
    const k = Math.max(0, Math.min(horizon, Number(byId("winK").value) || 0));
    byId("winKVal").textContent = String(k);
    const lo = Math.min(a, b);
    const hi = Math.max(a, b);
    const hitFn = (j) => (j >= a) !== (j >= b);
    let order = [];
    let dir = "";
    if (hitFn(k)) {
      order = [k];
      dir = "immediate hit at start";
    } else if (k >= a) {
      dir = "(1,1) → scan down";
      for (let j = k; j >= 0; j -= 1) {
        order.push(j);
      }
    } else {
      dir = "(0,0) → scan up";
      for (let j = k; j <= horizon; j += 1) {
        order.push(j);
      }
    }
    const found = order.find(hitFn);
    const winList = [];
    for (let j = lo; j < hi && j <= horizon; j += 1) {
      winList.push(j);
    }
    const hitText = found === undefined ? "no hit (a = b, empty window)" : `first hit at j = ${found}`;
    byId("winReadout").textContent =
      `Window [${lo}, ${hi}) = {${winList.join(", ")}}. Starting at k = ${k} observes ${dir} → ${hitText}.`;
    const pills = byId("winPills");
    pills.textContent = "";
    for (let j = 0; j <= horizon; j += 1) {
      const span = document.createElement("span");
      const st = `${j >= a ? 1 : 0}${j >= b ? 1 : 0}`;
      span.className = hitFn(j) ? "pill hit" : (j >= a ? "pill miss" : "pill");
      span.textContent = `j=${j} (${st})${j === found ? " ★" : ""}`;
      pills.appendChild(span);
    }
  };
  ["winA", "winB", "winK"].forEach((id) => byId(id).addEventListener("input", updateWindow));

  const updateDft = () => {
    const rec = LAB_DATA.dftPresets[byId("dftSelect").value];
    const flatCount = (rec.p - 1) * (rec.q - 1);
    byId("dftReadout").textContent =
      `N = ${rec.n} = ${rec.p} × ${rec.q}: DC f̂(0) = ${rec.dc} (1 freq); non-DC 3-valued: p − 2 = ${rec.posP} (${rec.q - 1} freqs), q − 2 = ${rec.posQ} (${rec.p - 1} freqs), −2 (${flatCount} freqs). Verified across all 276 odd semiprimes 3 ≤ p < q < 100.`;
  };
  byId("dftSelect").addEventListener("change", updateDft);

  const walsh3d = (vec) => {
    const out = [];
    for (let r = 0; r < 8; r += 1) {
      let sum = 0;
      for (let idx = 0; idx < 8; idx += 1) {
        let bits = r & idx;
        let parity = 0;
        while (bits > 0) {
          parity ^= bits & 1;
          bits >>= 1;
        }
        sum += parity ? -vec[idx] : vec[idx];
      }
      out.push(sum);
    }
    return out;
  };

  const renderWalsh = (vec, activeId) => {
    ["walshW8", "walshUnit", "walshConst"].forEach((id) => byId(id).classList.toggle("active", id === activeId));
    const h = walsh3d(vec);
    const sumSq = vec.reduce((acc, val) => acc + val * val, 0);
    const dcSq = h[0] * h[0];
    const detailSq = h.slice(1).reduce((acc, val) => acc + val * val, 0);
    const lhs = 8 * sumSq;
    byId("walshReadout").textContent =
      `x = [${vec.join(", ")}] ⇒ H(x) = [${h.join(", ")}] · Parseval: 8 × ${sumSq} = ${h[0]}² + ${detailSq} = ${lhs} (DC² = ${dcSq}; exact H(H(x)) = 8x).`;
  };
  byId("walshW8").addEventListener("click", () => renderWalsh([3, 1, 4, 1, 5, 9, 2, 6], "walshW8"));
  byId("walshUnit").addEventListener("click", () => renderWalsh([1, 0, 0, 0, 0, 0, 0, 0], "walshUnit"));
  byId("walshConst").addEventListener("click", () => renderWalsh([2, 2, 2, 2, 2, 2, 2, 2], "walshConst"));

  updateCost();
  updateDepth();
  updatePaired();
  updateBracket();
  updateClock();
  updateWindow();
  updateDft();
  renderWalsh(LAB_DATA.walshSample.x, "walshW8");
  history.replaceState(null, "", location.href);
  document.documentElement.classList.add("ready");
})();
