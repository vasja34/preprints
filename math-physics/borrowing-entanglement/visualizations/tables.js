"use strict";
// Inputs only. All the displayed answers are computed from these choices.
const examples = {
  opening: {kind: "flat"},
  copy: {shape: "sine", size: "256", columns: "4", tolerance: "0.20"},
  match: {weights: "4/5, 3/5", "input-areas": "1", areas: "3/4, 1/4"},
  alloc: {minor: "1/4", position: "126"},
  cells: {m00: "1/2", m01: "1/4", m10: "0", m11: "1/2"},
  gap: {major: "0.75"},
  powers: {slots: "16", bias: "0.001"}
};
const changes = {
  equal: {areas:"1/2, 1/2"},
  tie: {areas:"16/25, 9/25"},
  difficult: {weights:"24/25, 7/25", areas:"576/625, 49/625"},
  new: {weights:"3/5, 4/5", areas:"9/10, 1/10"},
  bad: {areas:"5/4, -1/4"}
};
