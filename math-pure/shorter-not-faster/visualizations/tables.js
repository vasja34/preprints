const LAB_DATA = {
  "pairedCases": {
    "g_z3_84": {
      "label": "84-bit G vs Z3 (budget-pairs, n = 512)",
      "n": 512,
      "both": 220,
      "onlyBase": 118,
      "onlyNew": 118,
      "neither": 56,
      "baseAvg": 17636.25,
      "newAvg": 20080.83
    },
    "q_p_20k_84": {
      "label": "84-bit Q vs P at budget 20,000 (paired371, n = 1,024)",
      "n": 1024,
      "both": 533,
      "onlyBase": 36,
      "onlyNew": 36,
      "neither": 419,
      "baseAvg": 0,
      "newAvg": 0
    },
    "q_p_10k_80": {
      "label": "80-bit Q vs P at budget 10,000 (paired371, n = 512)",
      "n": 512,
      "both": 272,
      "onlyBase": 26,
      "onlyNew": 26,
      "neither": 188,
      "baseAvg": 0,
      "newAvg": 0
    }
  },
  "tradeCases": {
    "again84": {
      "label": "again 84-bit Z to P (n = 1,024)",
      "fewerFaster": 643,
      "fewerSlower": 139
    },
    "main80": {
      "label": "main 80-bit Z to P (n = 512)",
      "fewerFaster": 259,
      "fewerSlower": 121
    },
    "main84": {
      "label": "main 84-bit Z to P (n = 512)",
      "fewerFaster": 286,
      "fewerSlower": 84
    }
  },
  "bracketPresets": {
    "w4_d5": { "h": 100, "a": 31, "b": 47, "d": 5, "z": 14, "buckets": [2, 3] },
    "w4_d7": { "h": 100, "a": 31, "b": 47, "d": 7, "z": 14, "buckets": [2] },
    "h64_d5": { "h": 64, "a": 25, "b": 37, "d": 5, "z": 14, "buckets": [2, 3] }
  },
  "clockPresets": {
    "d6_m60": { "d": 6, "m": 60, "s": 12, "h": 5, "returning": 12 },
    "d6_m42": { "d": 6, "m": 42, "s": 6, "h": 7, "returning": 6 },
    "d30_m210": { "d": 30, "m": 210, "s": 30, "h": 7, "returning": 30 }
  },
  "ecmReplay": {
    "n": "11552463190319537703422197",
    "seed": 17,
    "primePower": 797,
    "r": 5,
    "t": 2,
    "diff": 3,
    "gcdDx": "1",
    "gcdDz": "3497844512629",
    "factor": "3497844512629",
    "other": "3302737771393",
    "mBits": 1374
  },
  "dftPresets": {
    "35": { "p": 5, "q": 7, "n": 35, "dc": 10, "posP": 3, "posQ": 5, "flat": -2 },
    "77": { "p": 7, "q": 11, "n": 77, "dc": 16, "posP": 5, "posQ": 9, "flat": -2 },
    "143": { "p": 11, "q": 13, "n": 143, "dc": 22, "posP": 9, "posQ": 11, "flat": -2 }
  },
  "walshSample": {
    "x": [3, 1, 4, 1, 5, 9, 2, 6],
    "h": [31, -3, 5, -1, -13, 13, -7, -1],
    "sumSq": 173,
    "dcSq": 961,
    "detailSq": 423,
    "lhs": 1384
  }
};
