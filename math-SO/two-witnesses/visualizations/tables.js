"use strict";
const initial = Object.freeze({order:3, first:1, second:0, shift:0, gap:0, block:1, low:1, req:3, side:1, prime:3, height:3, right:2, left:1, source:2, rivals:12});
const groups = [["order"],["first","second"],["shift","gap","block","low"],["req","side"],["prime","height","right","left"],["source","rivals"]];
const names = ["Base","Source","Left","Right","Other top"];
const worlds = [[1,1],[1,2],[2,2],[1,3],[2,3]];
