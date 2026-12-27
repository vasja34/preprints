"use strict";
const initialLabState = {
  bet: "",
  n: 35,
  k: 5,
  unsafeAttempt: false,
  factorN: 35,
  stepIdx: 1,
  branchesM: 3,
  wiresD: 2,
  e2: 2,
  e5: 1,
  e7: -1
};
const WALSH_SUPPORT = [2, 5, 7];
const WALSH_PRIMES = [401, 449, 641];
const WALSH_MATRIX = [[1, 0, 1], [1, 0, 0], [1, 1, 1]];
const WALSH_INV = [[0, 1, 0], [1, 0, 1], [1, 1, 0]];
const LANDMARK_PRESETS = [9, 10, 14, 35, 77, 85, 221];
