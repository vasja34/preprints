"use strict";
function angleTable(d) {
  const counts = Array(8).fill(0);
  for (let j=0;j<360;j++) {
    const a=j<90+d||j>=270+d, b=j<180;
    for(const c of [0,1])counts[4*Number(a)+2*Number(b)+c]++;
  }
  const both=counts[6]+counts[7], either=720-counts[0]-counts[1];
  const twice=360+counts[5], q=1080, seven=1080-counts[7];
  return [d,...counts,both,either,twice,q,seven];
}
function gridTest(m) {
  const a=2/m, b=m*m*Math.sqrt(3e-8)/4;
  return {a,b,bound:Math.min(1,a+b)};
}
function leastGrid() {
  let best=1;
  for(let m=2;m<=100;m++)if(gridTest(m).bound<gridTest(best).bound)best=m;
  return best;
}
function scaleFor(n) {
  const g=8/(n**4), r=Math.sqrt(2-g), gap=g/(Math.SQRT2+r);
  const t=(2+0.6744897501960817*r)/gap;
  const level=Math.ceil(t);
  return {g,t,level,exponent:Math.floor(Math.log10(4)+level*level/Math.LN10)};
}
