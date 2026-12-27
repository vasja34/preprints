(function () {
  "use strict";
  const D = window.DENSITY_DATA;
  const $ = (id) => document.getElementById(id);

  function gcd(a, b) {
    a = Math.abs(a); b = Math.abs(b);
    while (b !== 0) { const t = a % b; a = b; b = t; }
    return a;
  }

  function modInv(a, m) {
    let t = 0, nt = 1, r = m, nr = ((a % m) + m) % m;
    while (nr !== 0) {
      const q = Math.floor(r / nr);
      [t, nt] = [nt, t - q * nt];
      [r, nr] = [nr, r - q * nr];
    }
    return r === 1 ? ((t % m) + m) % m : null;
  }

  function isPrime(n) {
    if (n < 2) return false;
    if (n % 2 === 0) return n === 2;
    for (let d = 3; d * d <= n; d += 2) if (n % d === 0) return false;
    return true;
  }

  function ceilIsqrt(n) {
    const r = Math.floor(Math.sqrt(n));
    return r * r >= n ? r : r + 1;
  }

  // 1. Opening bet on small-map reachability at X = 262,144
  function setupBet() {
    const reveal = $("betReveal");
    const ans = $("answer");
    const btns = ["betHigh", "betMid", "betLow"];
    function pick(id, msg) {
      btns.forEach((b) => $(b).setAttribute("aria-pressed", String(b === id)));
      reveal.setAttribute("visibility", "visible");
      ans.textContent = msg;
    }
    $("betHigh").addEventListener("click", () =>
      pick("betHigh", "Too high: reachability has already dropped from 100.0% (exhaustive at X = 256) to 48.4% (546/1,128 sampled pairs) at X = 262,144, and decays as X^(−σ/2 + o(1)) → 0."));
    $("betMid").addEventListener("click", () =>
      pick("betMid", "Spot on: reachability falls monotonically from 100.0% (exhaustive at X = 256) to 48.4% (546/1,128 sampled pairs) at X = 262,144, and continues to 0 as X^(−σ/2 + o(1))."));
    $("betLow").addEventListener("click", () =>
      pick("betLow", "Not quite that fast yet: at X = 262,144 the 48-prime sample is 48.4% (546/1,128), halfway down from 100.0% at X = 256 on its way to X^(−σ/2 + o(1)) → 0."));
    $("betReset").addEventListener("click", () => {
      btns.forEach((b) => $(b).setAttribute("aria-pressed", "false"));
      reveal.setAttribute("visibility", "hidden");
      ans.textContent = "Choose a prediction to reveal the X = 262,144 sample point (1,128 pairs).";
    });
  }

  // 2. q-Elimination, Shell K, and Local Clock Explorer
  function renderElimination(p, q) {
    const warn = $("elimWarn");
    if (!isPrime(p) || !isPrime(q) || p < 5 || q <= p) {
      warn.hidden = false;
      warn.textContent = "Enter two distinct odd primes 5 <= p < q (for example 5 and 7, or 10357 and 11443).";
      return;
    }
    warn.hidden = true;
    const n = p * q;
    const h = ceilIsqrt(n);
    const t = Math.floor((p + q) / 2);
    const j = t - h;
    const k = Math.floor(Math.sqrt(j));
    const c = Math.floor((n + 1) / 2) - h;
    const d = 2 * (n % 4 === 3 ? 2 : 1) * (n % 3 === 2 ? 3 : 1);
    const rfMinus = p * p - 1;
    const rfPlus = p * p + 1;
    const gMinus = gcd(q - p, n - 1);
    $("elimSummary").textContent =
      `N = ${p} × ${q} = ${n} · H = ${h} · J = ${j} · shell K = ${k} · clock D = ${d}`;
    $("elimDetail").innerHTML =
      `q-Elimination (u = v = 1): gcd(q − p, N − 1) = ${gMinus} divides R<sub>N−1</sub>(p) = p² − 1 = ${rfMinus} (no q!). ` +
      `Public exponent C = ${c} satisfies D = ${d} | (C − J = ${c - j}) and R<sub>N+1</sub>(p) = p² + 1 = ${rfPlus}.`;
  }

  function setupElimination() {
    const tbody = $("landmarkRows");
    D.landmarks.forEach((row) => {
      const tr = document.createElement("tr");
      tr.innerHTML = `<td>${row.p}</td><td>${row.q}</td><td>${row.n}</td><td>${row.h}</td><td>${row.j}</td><td>${row.k}</td><td>${row.c}</td><td>${row.d}</td>`;
      tbody.appendChild(tr);
    });
    const presets = $("elimPresets");
    presets.querySelectorAll("button").forEach((btn) => {
      btn.addEventListener("click", () => {
        const p = Number(btn.dataset.p), q = Number(btn.dataset.q);
        $("inputP").value = String(p);
        $("inputQ").value = String(q);
        presets.querySelectorAll("button").forEach((b) => b.setAttribute("aria-pressed", String(b === btn)));
        renderElimination(p, q);
      });
    });
    const onCustom = () => {
      presets.querySelectorAll("button").forEach((b) => b.setAttribute("aria-pressed", "false"));
      renderElimination(Number($("inputP").value), Number($("inputQ").value));
    };
    $("inputP").addEventListener("change", onCustom);
    $("inputQ").addEventListener("change", onCustom);
    renderElimination(10357, 11443);
  }

  // 3. Two-table CRT & Haar flatness
  function renderCrtHaar() {
    const u = Number($("crtU").value);
    const v = Number($("crtV").value);
    const s = Number($("crtS").value);
    const wLen = 500;
    const crtWarn = $("crtWarn");
    if (u < 2 || v < 2 || gcd(u, v) !== 1) {
      crtWarn.hidden = false;
      crtWarn.textContent = `U = ${u} and V = ${v} share gcd = ${gcd(u, v)} > 1; choose coprime moduli.`;
    } else {
      crtWarn.hidden = true;
      const l = u * v;
      const a = ((s % u) * modInv(v, u)) % u;
      const b = ((s % v) * modInv(u, v)) % v;
      const t = a * v + b * u;
      const kappa = Math.floor(t / l) === 0 ? Math.floor(s / l) + 1 : Math.floor(s / l);
      const cap = Math.ceil(wLen / l);
      $("crtFormula").textContent =
        `s + UV = ${s} + ${l} = ${a}·${v} + ${b}·${u} + ${kappa}·${l} (unique triple (a,b,κ) = (${a}, ${b}, ${kappa}), cap ⌈500/${l}⌉ = ${cap})`;
    }

    const h = Number($("haarH").value);
    $("haarHOut").textContent = String(h);
    const pat = [1, 0, 1, 0, 0, 0];
    const P = pat.length;
    const k = Math.floor(h / P);
    const r = h % P;
    let L = 0, R = 0;
    for (let i = 0; i < h; i++) {
      L += pat[i % P];
      R += pat[(h + i) % P];
    }
    const diff = Math.abs(L - R);
    const ratio = diff / (L + R);
    const bound = 1 / (2 * k);
    const tv = Math.min(r, P - r) / h;
    $("haarResult").textContent =
      `Period P = 6 (T = 2), window h = ${h} = ${k}·6 + ${r}: L = ${L}, R = ${R}, ` +
      `|L − R|/(L + R) = ${diff}/${L + R} ≈ ${ratio.toFixed(4)} ≤ 1/(2k) = 1/${2 * k} ≈ ${bound.toFixed(4)}; ` +
      `exact uniform-half TV = ${Math.min(r, P - r)}/${h} ≈ ${tv.toFixed(4)}.`;
  }

  function setupCrtHaar() {
    ["crtU", "crtV", "crtS", "haarH"].forEach((id) => {
      $(id).addEventListener("input", renderCrtHaar);
      $(id).addEventListener("change", renderCrtHaar);
    });
    $("crtReset").addEventListener("click", () => {
      $("crtU").value = "15";
      $("crtV").value = "11";
      $("crtS").value = "100";
      $("haarH").value = "31";
      renderCrtHaar();
    });
    renderCrtHaar();
  }

  // 4. Mod-64 3-row dyadic bands & CRT axes
  function setupMod64() {
    const selected = new Set([1, 3, 5]);
    const container = $("mod64Toggles");
    const allOrders = [1, 2, 4, 8, 16, 32, 64];

    function render() {
      const covered = new Set();
      selected.forEach((w) => (D.mod64Bands[w] || []).forEach((o) => covered.add(o)));
      const missing = allOrders.filter((o) => !covered.has(o));
      const list = Array.from(selected).sort((a, b) => a - b);
      $("mod64Formula").textContent =
        `Selected rows w mod 8: {${list.join(", ") || "none"}} · Covered ${covered.size}/7 dyadic orders`;
      if (missing.length === 0) {
        $("mod64Status").innerHTML =
          `Complete span of ℚ<sup>64</sup>! All seven dyadic bands {1, 2, 4, 8, 16, 32, 64} are active` +
          (selected.size === 3 ? " (minimal 3-row generator)." : ` (${selected.size} rows selected; minimal is 3).`);
        $("mod64Status").className = "result";
      } else {
        $("mod64Status").textContent =
          `Incomplete span: missing dyadic order(s) {${missing.join(", ")}}. ` +
          `No two rows ever cover {8, 32, 64} simultaneously.`;
        $("mod64Status").className = "warn";
      }
      container.querySelectorAll("button[data-w]").forEach((btn) => {
        btn.setAttribute("aria-pressed", String(selected.has(Number(btn.dataset.w))));
      });
    }

    container.querySelectorAll("button[data-w]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const w = Number(btn.dataset.w);
        if (selected.has(w)) selected.delete(w); else selected.add(w);
        render();
      });
    });
    $("mod64Minimal").addEventListener("click", () => {
      selected.clear();
      [1, 3, 5].forEach((w) => selected.add(w));
      render();
    });
    $("mod64Two").addEventListener("click", () => {
      selected.clear();
      [1, 5].forEach((w) => selected.add(w));
      render();
    });

    const axisRows = $("crtAxisRows");
    D.crtAxes.forEach((a) => {
      const tr = document.createElement("tr");
      tr.innerHTML = `<td>${a.m}</td><td>${a.rank}</td><td>${a.nnz}</td><td>${a.tables}</td><td>${a.units}</td><td>${a.minRow} / ${a.maxRow}</td>`;
      axisRows.appendChild(tr);
    });
    render();
  }

  // 5. Early-hit & spectral panel
  function setupSpectral() {
    const tbody = $("earlyHitRows");
    D.earlyHit.forEach((row) => {
      const tr = document.createElement("tr");
      tr.innerHTML = `<td>${row.depthPct}%</td><td>${row.t}</td><td>${row.hits} / ${row.total}</td><td>${row.empPct.toFixed(2)}%</td><td>${row.asymPct.toFixed(2)}%</td>`;
      tbody.appendChild(tr);
    });
    const mode = $("spectralMode");
    function renderSpec() {
      if (mode.value === "squareful") {
        $("specHeadline").innerHTML = "Squareful N = 539 = 7² · 11: B<sub>539</sub> = 13,020 / 290,521 ≈ 0.044816";
        $("specNote").textContent = "Ten frequencies k ∈ {49, 98, …, 490} carry gcd(k, 539) = 49 and |χ̂(k)|² = 36/539; 60 other non-invertible frequencies carry 1/539, staying inside [1/(11(1+log₂539)⁴), 1/11].";
      } else if (mode.value === "squarefree") {
        $("specHeadline").innerHTML = "Squarefree N = 35 = 5 · 7: non-invertible Jacobi mass B<sub>35</sub> = 0";
        $("specNote").innerHTML = "For any squarefree odd semiprime N = pq, all visible Jacobi Fourier mass lies on invertible frequencies gcd(k, N) = 1; B<sub>N</sub> vanishes identically.";
      } else {
        $("specHeadline").textContent = "Smooth rank-6 torus split: N = 118,515,151 = 10,357 × 11,443";
        $("specNote").innerHTML = "With a = 0, d = 2, x = 1 + z + w and 6397-bit exponent m (B = 729), u<sub>num</sub><sup>m</sup> − u<sub>den</sub><sup>m</sup> yields (0, 0, 0, 96071532, 54053183, 41966564) and gcd = 10,357 in one probe because p²−p+1 is 729-smooth while q²−q+1 is not.";
      }
    }
    mode.addEventListener("change", renderSpec);
    renderSpec();
  }

  function init() {
    setupBet();
    setupElimination();
    setupCrtHaar();
    setupMod64();
    setupSpectral();
    if (window.history && window.history.replaceState) {
      window.history.replaceState(window.history.state || { db: true }, "");
    }
    document.documentElement.classList.add("ready");
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
