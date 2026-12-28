"use strict";
const initialReadings = Object.freeze({mode:"masked",rule:"0110",k:42,m:7,yy:6,ey:-1,ep:1});
const examples = Object.freeze({
  masked:["Parity on heads","R − 1","b > R − 1","At R − 1 the measured triangle fills. One path needs strictly longer. Both times lie above 4/3 and at most 5/3."],
  parity:["Always parity","1","1","A path recording both coins at the same level fills the triangle at 1, just when its last edge appears. The rank rule agrees."],
  independent:["Report S alone","2","2","The three reports are independent. The triangle stays open from 1 up to 2 and both rules fill it at 2."]
});
