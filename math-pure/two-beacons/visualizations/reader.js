(function () {
  "use strict";
  const D = window.BEACONS_DATA;
  const $ = (id) => document.getElementById(id);

  function gcd(a, b) {
    a = Math.abs(a); b = Math.abs(b);
    while (b !== 0) { const t = a % b; a = b; b = t; }
    return a;
  }

  function bigGcd(a, b) {
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    while (b !== 0n) { const t = a % b; a = b; b = t; }
    return a;
  }

  function modPow(base, exp, mod) {
    let res = 1n, b = ((BigInt(base) % BigInt(mod)) + BigInt(mod)) % BigInt(mod), e = BigInt(exp), m = BigInt(mod);
    while (e > 0n) {
      if (e & 1n) res = (res * b) % m;
      b = (b * b) % m;
      e >>= 1n;
    }
    return Number(res);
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

  function legendre(a, p) {
    const x = ((a % p) + p) % p;
    if (x === 0) return 0;
    const v = modPow(x, (p - 1) / 2, p);
    return v === p - 1 ? -1 : v;
  }

  function jacobi(a, n) {
    let x = ((a % n) + n) % n, m = n, result = 1;
    while (x !== 0) {
      while (x % 2 === 0) {
        x /= 2;
        if (m % 8 === 3 || m % 8 === 5) result = -result;
      }
      [x, m] = [m, x];
      if (x % 4 === 3 && m % 4 === 3) result = -result;
      x %= m;
    }
    return m === 1 ? result : 0;
  }

  function multOrder(a, p) {
    const x = ((a % p) + p) % p;
    if (x === 0) return 0;
    let d = p - 1;
    let tmp = d;
    const primes = [];
    for (let f = 2; f * f <= tmp; f++) {
      if (tmp % f === 0) {
        primes.push(f);
        while (tmp % f === 0) tmp /= f;
      }
    }
    if (tmp > 1) primes.push(tmp);
    for (const q of primes) {
      while (d % q === 0 && modPow(x, d / q, p) === 1) d /= q;
    }
    return d;
  }

  function v2(n) {
    let k = 0;
    while (n > 0 && n % 2 === 0) { n /= 2; k++; }
    return k;
  }

  function oddPart(n) {
    while (n > 0 && n % 2 === 0) n /= 2;
    return n;
  }

  function oddLcmDivides(oddVal, B) {
    let x = oddVal;
    for (let p = 3; p * p <= x; p += 2) {
      if (x % p === 0) {
        let pk = 1;
        while (x % p === 0) { x /= p; pk *= p; }
        if (pk > B) return false;
      }
    }
    if (x > 1 && x > B) return false;
    return true;
  }

  function powModOddLcm(base, B, mod) {
    let acc = ((base % mod) + mod) % mod;
    for (let p = 3; p <= B; p += 2) {
      if (!isPrime(p)) continue;
      let pk = p;
      while (pk * p <= B) pk *= p;
      acc = modPow(acc, pk, mod);
    }
    return acc;
  }

  function iroot(val, k) {
    if (k === 1) return val;
    let lo = 1n, hi = 1n;
    while (hi ** BigInt(k) < val) hi <<= 1n;
    while (lo < hi) {
      const mid = (lo + hi) >> 1n;
      if (mid ** BigInt(k) < val) lo = mid + 1n; else hi = mid;
    }
    return lo;
  }

  // 1. Opening frequency-one prediction puzzle
  function setupBet() {
    const reveal = $("betReveal");
    const chart = $("betChart");
    const ans = $("answer");
    const btns = ["betZero", "betAll", "betTwo"];
    const hiddenLabel = "Unrevealed frequency chart on N = 8,137 (c = 5): standard DFT is 0 percent at k = 1 and 1.99 percent at k = 103 against a 50 percent floor; choose a prediction to reveal k = 206 and triangular k = 1";
    const revealedLabel = "Revealed frequency chart on N = 8,137 (c = 5): standard DFT jumps from 1.99 percent at k = 103 to 99.92 percent at k = 206, while the triangular wave at k = 1 returns A(1) = -2 from two beacons (20, 59), recovering 79";
    function pick(id, msg) {
      btns.forEach((b) => $(b).setAttribute("aria-pressed", String(b === id)));
      reveal.setAttribute("visibility", "visible");
      chart.setAttribute("aria-label", revealedLabel);
      ans.textContent = msg;
    }
    $("betZero").addEventListener("click", () =>
      pick("betZero", "Surprise: swapping the cosine for the integer triangular wave K_N turns fixed k = 1 into A(1) = −2 from just two beacons (20, 59), giving gcd(4 − 320, 8137) = 79 (and doubling the DFT jumps 1.99% → 99.92%)."));
    $("betAll").addEventListener("click", () =>
      pick("betAll", "Closer than you might think: odd-class telescoping cancels s = 103 completely, so A(1) = 2(v − 3u) = −2 depends ONLY on the first two beacons (u, v) = (20, 59), giving gcd(−316, 8137) = 79."));
    $("betTwo").addEventListener("click", () =>
      pick("betTwo", "Spot on! Under the triangular wave at fixed k = 1, odd-class telescoping collapses all 206 marks onto the first two beacons (20, 59), giving A(1) = 2(59 − 60) = −2 and gcd(−316, 8137) = 79—while the cost moves into locating (u, v)."));
    $("betReset").addEventListener("click", () => {
      btns.forEach((b) => $(b).setAttribute("aria-pressed", "false"));
      reveal.setAttribute("visibility", "hidden");
      chart.setAttribute("aria-label", hiddenLabel);
      ans.textContent = "Choose a prediction to reveal frequency k = 1 and the harmonic pair (103, 206) on N = 8,137.";
    });
  }

  // 2. Two beacons, Bernoulli branch swap, and idempotent vs proxy
  function renderBeacons(p, q) {
    const warn = $("beaconWarn");
    if (!isPrime(p) || !isPrime(q) || p <= 3 || q <= 3 || p === q || p * q > 20000) {
      warn.hidden = false;
      warn.textContent = "Enter two distinct odd primes p, q > 3 with N = pq ≤ 20,000 (for example 79 and 103).";
      return;
    }
    warn.hidden = true;
    const n = p * q;
    let c = 2;
    while (jacobi(c, n) !== -1) c += 1;
    const r = legendre(c, p) === 1 ? p : q;
    const s = r === p ? q : p;
    let u = 1;
    while (u < r && ((u * u - c) % r + r) % r !== 0) u++;
    const v = r - u;
    const a1 = 2 * (v - 3 * u);
    const a2 = 2 * Math.abs(a1) - 2 * r;
    const g1 = gcd(a1 * a1 - 64 * c, n);
    const s2 = 2 * s * (6 * u * u - 6 * r * u + r * r);
    const g2 = gcd(s2, n);
    const dft1 = Math.abs(Math.cos(2 * Math.PI * u / r)) * 100;
    const dft2 = Math.abs(Math.cos(4 * Math.PI * u / r)) * 100;

    // Exact W_res, D_res, idempotent e, and X^N - X proxy
    const half = (n - 1) / 2;
    let wRes = 1n;
    const nb = BigInt(n), cb = BigInt(c);
    for (let x = 1n; x <= BigInt(half); x++) {
      let term = (cb - (x * x) % nb) % nb;
      if (term < 0n) term += nb;
      wRes = (wRes * term) % nb;
    }
    const twoN = BigInt(modPow(2, n, n));
    const cHalf = BigInt(modPow(c, half, n));
    const dRes = Number((twoN * cHalf) % nb);
    const dInv = modInv(dRes, n);
    const e = Number((wRes * BigInt(dInv)) % nb);
    const diff = (cHalf - 1n + nb) % nb;
    let proxy = (-cb * diff * diff) % nb;
    if (proxy < 0n) proxy += nb;
    const proxyNum = Number(proxy);
    const gProxy = gcd(proxyNum, n);

    $("beaconFormula").textContent =
      `N = ${n.toLocaleString()} (r = ${r}, s = ${s}, c = ${c}) · beacons (u, v) = (${u}, ${v}) · A(1) = ${a1} ⇒ gcd(${a1 * a1 - 64 * c}, ${n}) = ${g1}`;
    $("beaconDetail").textContent =
      `A(2) = ${a2} (|A(1)| − A(2)/2 = ${Math.abs(a1) - a2 / 2}) · Bernoulli S₂ = ${s2.toLocaleString()} ⇒ gcd = ${g2} · ` +
      `DFT pair: ${dft1.toFixed(2)}% → ${dft2.toFixed(2)}% (max ≥ 50%) · Idempotent e = ${e.toLocaleString()} (gcd = ${gcd(e, n)}) vs. X^N − X proxy P̃ = ${proxyNum.toLocaleString()} (gcd = ${gProxy}).`;
  }

  function setupBeacons() {
    const tbody = $("beaconLandmarkRows");
    D.beaconLandmarks.forEach((row) => {
      const tr = document.createElement("tr");
      tr.innerHTML = `<td>${row.n.toLocaleString()}</td><td>${row.r} × ${row.s}</td><td>${row.c}</td><td>(${row.u}, ${row.v})</td><td>${row.a1}</td><td>${row.s2.toLocaleString()}</td><td>${row.dft1.toFixed(2)}% → ${row.dft2.toFixed(2)}%</td><td>${row.e} / ${row.proxy}</td>`;
      tbody.appendChild(tr);
    });
    const presets = $("beaconPresets");
    presets.querySelectorAll("button").forEach((btn) => {
      btn.addEventListener("click", () => {
        const p = Number(btn.dataset.p), q = Number(btn.dataset.q);
        $("inputP").value = String(p);
        $("inputQ").value = String(q);
        presets.querySelectorAll("button").forEach((b) => b.setAttribute("aria-pressed", String(b === btn)));
        renderBeacons(p, q);
      });
    });
    const onCustom = () => {
      presets.querySelectorAll("button").forEach((b) => b.setAttribute("aria-pressed", "false"));
      renderBeacons(Number($("inputP").value), Number($("inputQ").value));
    };
    $("inputP").addEventListener("change", onCustom);
    $("inputQ").addEventListener("change", onCustom);
    renderBeacons(79, 103);
  }

  // 3. Divisor sphere & continuous two-phase arc half-width
  function renderSphere() {
    const n = Math.max(2, Math.min(512, Math.floor(Number($("sphereN").value) || 77)));
    const d = Math.max(1, Math.min(512, Math.floor(Number($("sphereD").value) || 14)));
    const scale = Number($("etaScale").value);
    $("etaScaleOut").textContent = scale.toFixed(2);
    const g = gcd(n, d);
    const onSphere = d < 2 * g;
    const ratio = d / g;
    const excess = Math.log(ratio);
    $("sphereFormula").textContent =
      `N = ${n}, d = ${d}: gcd = ${g} · ${d} ${onSphere ? "<" : "≮"} ${2 * g} (${onSphere ? "ON sphere S_N" : "OUTSIDE S_N"}) · ` +
      `shadow P_N v(${d}) = v(${g}) · excess Δ = log(${ratio}) ≈ ${excess.toFixed(4)}`;

    const etaStar = 0.5 * Math.log(1 + 1 / n);
    const eta = scale * etaStar;
    const mLo = Math.max(1, Math.floor(n * Math.exp(-2 * eta)) + 1);
    const mHi = Math.ceil(n * Math.exp(2 * eta)) - 1;
    let leaks = 0, maxH = 0, worstM = 0;
    for (let m = mLo; m <= mHi; m++) {
      if (m === n) continue;
      const h = 1 - Math.abs(Math.log(m / n)) / (2 * eta);
      if (h > 1e-12) {
        // Count divisor pairs (a, b) with a*b = m
        let divs = 0;
        for (let a = 1; a * a <= m; a++) {
          if (m % a === 0) divs += (a * a === m ? 1 : 2);
        }
        leaks += divs;
        if (h > maxH) { maxH = h; worstM = m; }
      }
    }
    $("sphereResult").textContent =
      `η*(${n}) = ${etaStar.toFixed(7)} · At ${scale.toFixed(2)} η*: ${leaks} alien peak${leaks === 1 ? "" : "s"}` +
      (leaks > 0 ? ` (tallest height ${maxH.toFixed(4)} from ab = ${worstM}).` : " (zero leaks: clean divisor separation!).");
  }

  function setupSphere() {
    ["sphereN", "sphereD", "etaScale"].forEach((id) => {
      $(id).addEventListener("input", renderSphere);
      $(id).addEventListener("change", renderSphere);
    });
    const setScale = (val, btnId) => {
      $("etaScale").value = String(val);
      ["eta075", "eta150", "eta400"].forEach((b) => $(b).setAttribute("aria-pressed", String(b === btnId)));
      renderSphere();
    };
    $("eta075").addEventListener("click", () => setScale(0.75, "eta075"));
    $("eta150").addEventListener("click", () => setScale(1.50, "eta150"));
    $("eta400").addEventListener("click", () => setScale(4.00, "eta400"));
    renderSphere();
  }

  // 4. Orthogonal channels, variance barrier, and smooth-order chain iff
  function renderChannels() {
    const key = $("smoothPreset").value;
    const item = D.smoothPresets[key];
    const B = Math.max(1, Math.min(100, Math.floor(Number($("smoothB").value) || item.defaultB)));
    const { r, s, c } = item;
    const n = r * s;
    const t1 = (r - 1) * (s - 1);
    const ta = (r - 1) * (s + 1);
    const variance = n * n - 2 * n * s - s * s;
    const lamR = legendre(-3, r), lamS = legendre(-3, s);
    const deltaCub = 2 * lamS * (2 * r - 1 - 2 * lamR);

    $("channelFormula").textContent =
      `Lag-1 channels (${item.label}): C_U(1) = ${-s}, C_V(1) = ${-r} · T(1) = ${t1.toLocaleString()}, T(${c}) = ${ta.toLocaleString()} · ` +
      `Var(Ξ) = ${variance.toLocaleString()} · cubic Δ^cub = ${deltaCub}`;

    const ordR = multOrder(c, r), ordS = multOrder(c, s);
    const beta = v2(s - 1);
    const iffHolds = oddLcmDivides(oddPart(ordR), B) && oddLcmDivides(oddPart(ordS), B) && v2(ordR) < beta;
    const groupSuff = oddLcmDivides(oddPart(r - 1), B) && oddLcmDivides(oddPart(s - 1), B) && v2(r - 1) <= beta;
    const z0 = powModOddLcm(c, B, n);
    let z = z0;
    for (let j = 0; j < beta - 1; j++) z = Number((BigInt(z) * BigInt(z)) % BigInt(n));
    const twoInv = (n + 1) / 2;
    const eCand = Number((BigInt((1 - z + n) % n) * BigInt(twoInv)) % BigInt(n));
    const exactHit = (eCand % r === 0) && (eCand % s === 1);

    $("smoothResult").textContent =
      `Smooth-order chain (B = ${B}): ord_${r}(${c}) = ${ordR}, ord_${s}(${c}) = ${ordS}, β = v₂(${s - 1}) = ${beta} · ` +
      `Group sufficient = ${groupSuff ? "TRUE" : "FALSE"}, exact per-c iff = ${iffHolds ? "TRUE" : "FALSE"} ` +
      (exactHit ? `⇒ z_${beta - 1} = ${z} recovers exact idempotent e = ${eCand}! ` : `⇒ no idempotent at B = ${B}. `) + item.note;
    $("smoothResult").className = exactHit ? "result" : "warn";
  }

  function setupChannels() {
    $("smoothPreset").addEventListener("change", () => {
      const item = D.smoothPresets[$("smoothPreset").value];
      $("smoothB").value = String(item.defaultB);
      renderChannels();
    });
    $("smoothB").addEventListener("input", renderChannels);
    $("smoothB").addEventListener("change", renderChannels);
    renderChannels();
  }

  // 5. Optimal divisor route unpack & 1-bit toll
  function factorDesc(n) {
    const primes = [];
    let x = n;
    for (let p = 2; p * p <= x; p++) {
      while (x % p === 0) { primes.push(p); x /= p; }
    }
    if (x > 1) primes.push(x);
    primes.sort((a, b) => b - a);
    return primes;
  }

  function renderRoute(resetTau) {
    const n = Math.max(2, Math.min(2000, Math.floor(Number($("routeN").value) || 539)));
    const primes = factorDesc(n);
    const states = [n];
    let cur = n;
    let M = 1n;
    for (const p of primes) {
      M *= BigInt(cur);
      cur /= p;
      states.push(cur);
    }
    const Q = M * M;
    const pMax = primes[0];
    const thresh = n / pMax;

    // Divisor-free unpack(n, Q)
    const tbody = $("unpackRows");
    tbody.innerHTML = "";
    let un = BigInt(n), uq = Q, round = 0;
    const fmtFactors = [];
    while (un > 1n) {
      round++;
      let j = 0;
      let qRem = uq;
      while (qRem % un === 0n) { qRem /= un; j++; }
      const d = bigGcd(un, qRem);
      const mu = j - 1;
      const b = un / d;
      const p = iroot(b, mu);
      fmtFactors.push(mu === 1 ? `${p}` : `${p}^${mu}`);
      const tr = document.createElement("tr");
      tr.innerHTML = `<td>${round}</td><td>${un}</td><td>${j}</td><td>${d}</td><td>(${b}, ${mu})</td><td>${p}</td>`;
      tbody.appendChild(tr);
      un = d;
      uq = qRem / (d ** BigInt(j - 2));
    }

    const mText = M.toString().length > 24 ? `${M.toString().slice(0, 12)}… (${M.toString().length} digits)` : M.toLocaleString();
    $("routeFormula").textContent =
      `N = ${n} = ${fmtFactors.join(" · ")} · optimal route (${states.join(", ")}) · M(${n}) = ${mText}`;

    const slider = $("tollTau");
    slider.max = String(n - 1);
    if (resetTau || Number(slider.value) >= n) slider.value = String(thresh);
    const tau = Number(slider.value);
    $("tollTauOut").textContent = String(tau);
    const hit = thresh <= tau ? 1 : 0;
    $("tollResult").textContent =
      `Hit(${n}, ${tau}) = ${hit} · threshold jumps 0 → 1 at τ* = ${n} / ${pMax} = ${thresh} (recovering p_max(${n}) = ${pMax}).`;
  }

  function setupRoute() {
    const presets = $("routePresets");
    presets.querySelectorAll("button").forEach((btn) => {
      btn.addEventListener("click", () => {
        $("routeN").value = btn.dataset.n;
        presets.querySelectorAll("button").forEach((b) => b.setAttribute("aria-pressed", String(b === btn)));
        renderRoute(true);
      });
    });
    $("routeN").addEventListener("change", () => {
      presets.querySelectorAll("button").forEach((b) => b.setAttribute("aria-pressed", "false"));
      renderRoute(true);
    });
    $("tollTau").addEventListener("input", () => renderRoute(false));
    renderRoute(true);
  }

  function init() {
    setupBet();
    setupBeacons();
    setupSphere();
    setupChannels();
    setupRoute();
    if (window.history && window.history.replaceState) {
      window.history.replaceState(window.history.state || { tb: true }, "");
    }
    document.documentElement.classList.add("ready");
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
