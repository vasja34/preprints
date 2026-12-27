window.BEACONS_DATA = {
  beaconLandmarks: [
    { r: 79, s: 103, n: 8137, c: 5, u: 20, v: 59, a1: -2, a2: -154, s2: -172834, e: 2370, proxy: 7851, dft1: 1.99, dft2: 99.92 },
    { r: 7, s: 11, n: 77, c: 2, u: 3, v: 4, a1: -10, a2: 6, s2: -506, e: 56, proxy: 3, dft1: 90.10, dft2: 62.35 },
    { r: 11, s: 13, n: 143, c: 5, u: 4, v: 7, a1: -10, a2: -2, s2: -1222, e: 66, proxy: 41, dft1: 65.49, dft2: 14.23 },
    { r: 17, s: 19, n: 323, c: 2, u: 6, v: 11, a1: -14, a2: -6, s2: -4066, e: 153, proxy: 66, dft1: 60.26, dft2: 27.37 },
    { r: 31, s: 29, n: 899, c: 2, u: 8, v: 23, a1: -2, a2: -58, s2: -8294, e: 465, proxy: 201, dft1: 5.06, dft2: 99.49 },
    { r: 31, s: 37, n: 1147, c: 2, u: 8, v: 23, a1: -2, a2: -58, s2: -10582, e: 186, proxy: 1142, dft1: 5.06, dft2: 99.49 }
  ],
  smoothPresets: {
    "8137": { label: "N = 8,137 = 79 × 103, c = 5", r: 79, s: 103, c: 5, defaultB: 52, note: "Standard smooth-order split: odd(78) = 39 and odd(102) = 51 both divide D_52 with v₂(78) = v₂(102) = 1." },
    "77":   { label: "N = 77 = 7 × 11, c = 2", r: 7, s: 11, c: 2, defaultB: 5, note: "Channel & cubic benchmark: C_U(1) = −11, C_V(1) = −7, T(1) = 60, T(2) = 72, Var(Ξ) = 4,114, Δ₂^cub = −22 → 7." },
    "221":  { label: "Counterexample N = 221 = 17 × 13, c = 67", r: 17, s: 13, c: 67, defaultB: 3, note: "Group-order condition fails (v₂(16) = 4 > 2 = β), yet ord₁₇(67) = 2 and ord₁₃(67) = 12 satisfy the exact per-c iff, yielding e = 170!" },
    "589":  { label: "Counterexample N = 589 = 31 × 19, c = 160", r: 31, s: 19, c: 160, defaultB: 3, note: "Group-order smoothness fails (odd(30) = 15 ∤ 3, odd(18) = 9 ∤ 3), yet ord₃₁(160) = 3 and ord₁₉(160) = 6 satisfy the exact per-c iff, yielding e = 248!" }
  },
  sweeps: [
    { name: "Divisor sphere & projection (N, d ≤ 512)", result: "261,632 / 261,632 exact" },
    { name: "Two-phase η*(N) leaks (0.75, 1.5, 4.0)", result: "1,533 / 1,533 exact (N = 77: 0, 14, 41)" },
    { name: "Odd-modulus Gauss sums (N ≤ 255)", result: "127 moduli, 16,383 pairs (< 10⁻⁹)" },
    { name: "14-frequency triangular folding (1,464 semiprimes)", result: "20,496 / 20,496 exact" },
    { name: "Even moments L_m, M_m^mask (0 ≤ m ≤ 8)", result: "13,176 checks (8,660 linear, 1,542 poles)" },
    { name: "Idempotent e vs. X^N − X proxy", result: "1,464 / 1,464 e; proxy 5 exact, 276 splits" },
    { name: "Optimal route unpack & 1-bit tolls", result: "2,000 decodings; 19,900 tolls" }
  ]
};
