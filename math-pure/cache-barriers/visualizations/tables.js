const DATA = {
  cycleCounts: [
    [3, 5], [4, 10], [5, 17], [6, 29], [7, 49], [8, 84],
    [10, 245], [20, 76725], [79, "19,746,989,890,722,951,446 (65 bits)"]
  ],
  corridorPresets: {
    "1891": {
      n: 1891, p: 31, q: 61, b: 11, cells: 132, hit: true,
      firstHit: "(a = 1, j = 6) → T = 92, d = 30, gcd = 61 (also (2, 1) → 31)",
      bandSplit: "31 × 61"
    },
    "3569": {
      n: 3569, p: 43, q: 83, b: 12, cells: 156, hit: true,
      firstHit: "(a = 1, j = 7) → T = 126, d = 40, gcd = 83 (also (2, 1) → 43)",
      bandSplit: "43 × 83"
    },
    "114189877": {
      n: 114189877, p: 10007, q: 11411, b: 27, cells: 756, hit: false,
      firstHit: "NONE — all 756 cells return 1 (machine-checked gap certificate)",
      bandSplit: "10,007 × 11,411 (cracked by Algorithm C)"
    }
  },
  lostBitCases: {
    "183641": {
      n: 183641, p: 409, q: 449, lo: 429, hi: 454, alpha: 3, d: 8, r: 1,
      khOdd: true, khDiff: 5,
      szGlobal: [429, 435, 443, 453],
      unGlobal: [429, 435, 437, 443, 445, 451, 453],
      szRoot: [429],
      unRoot: [429, 437, 445, 453],
      parityRoot: [429]
    },
    "2993": {
      n: 2993, p: 41, q: 73, lo: 55, hi: 58, alpha: 3, d: 8, r: 1,
      khOdd: false, khDiff: 4,
      szGlobal: [57],
      unGlobal: [55, 57],
      szRoot: [57],
      unRoot: [57],
      parityRoot: [57]
    }
  },
  dualPhaseCases: {
    "1891": {
      n: 1891, p: 31, q: 61, d: -1, h: 44, c: 902, j: 2, dloc: 4,
      clockPowers: [4, 9, 25], z: [1601, 1455], zTarget: [1220, 1831],
      trace2: 549, a: 32, b: 20, g: 4, lcm: 160,
      peaks: [15, 145], uniqueHit: 145
    },
    "3569": {
      n: 3569, p: 43, q: 83, d: 3, h: 60, c: 1725, j: 3, dloc: 6,
      clockPowers: [8, 27, 125], z: [1948, 3245], zTarget: [3146, 125],
      trace2: 2723, a: 44, b: 82, g: 2, lcm: 1804,
      peaks: [20, 636, 1168, 1784], uniqueHit: 1784
    }
  },
  montgomeryPaths: {
    "52": {
      title: "Path 1: xADD(5P, 2P; diff = 3P)",
      pCoords: "5P = (19,892,544,722 : 1,273,704,721)",
      qCoords: "2P = (9 : 40)",
      dCoords: "3P = (242 : 5,041)  [242 = 2 · 11², so v₁₁(d₀ e₀) = 2]",
      cOut: 2,
      verdict: "11² | gcd(X₁, Z₁) and 11³ ∤ gcd(X₁, Z₁) — content exponent = 2."
    },
    "61": {
      title: "Path 2: xADD(6P, P; diff = 5P)",
      pCoords: "6P = (642,780,541,615,689 : 124,286,848,883,560)",
      qCoords: "P = (2 : 1)",
      dCoords: "5P = (19,892,544,722 : 1,273,704,721)  [11 ∤ d₀ e₀, so v₁₁ = 0]",
      cOut: 0,
      verdict: "11 ∤ gcd(X₂, Z₂) — content exponent = 0 for the exact same point 7P!"
    }
  }
};
