"use strict";
const Prices=(()=>{
  function frac(n,d=1){
    if(d===0)throw new Error("zero denominator");
    let a=Math.abs(n),b=Math.abs(d);
    while(b)[a,b]=[b,a%b];
    return d/a===1?String(n/a):(n/a)+"/"+(d/a);
  }
  function grid(D){
    let xs=[Math.ceil(D/4)];
    while(xs.at(-1)>1){
      const q=xs.at(-1);
      for(let k=1;k<q;k+=1){
        let legal=true;
        for(let j=k+1;j<q;j+=1)if(D*(q-j)*(j-k)>j*j*(q-k))legal=false;
        if(legal){xs.push(k);break;}
      }
    }
    return xs;
  }
  function premium(m,d){
    let cap=32-d;
    const skip=Math.min(m,Math.floor(32/cap));
    return {skip,extra:d*(m-skip),q:frac(cap,32),all:frac(cap*m,32)};
  }
  function scan(D,len,ticks,pos){
    const unit=len*8, K=j=>Math.min(j,len)*ticks;
    const xs=[0,1];
    let why;
    for(;;){
      const i=xs.at(-2),j=xs.at(-1), u=unit*(j-i), rise=D*(K(j)-K(i));
      if(rise<=u){why="The last slope is at most 1/"+D+".";break}
      const b=Math.ceil(j*u/(2*rise-u));
      if(j+b>D){why="The proposed next step exceeds "+D+".";break}
      xs.push(j+b);
    }
    const curve=[],price=xs.reduce((x,y)=>x+y);
    let worst=[0,1],where=0;
    for(let x=0;x<=Math.max(len,pos,xs.at(-1))+1;x+=1){
      let j=xs.find(k=>k>x),i=xs.filter(k=>k<=x).at(-1);
      const u=j===undefined?1:j-i, v=j===undefined?K(i):K(i)*(j-x)+K(j)*(x-i);
      const short=K(x)*u-v, scale=unit*u*Math.max(1,x);
      if(short*worst[1]>worst[0]*scale){worst=[short,scale];where=x;}
      curve.push({x,truth:K(x)/unit,est:v/(u*unit),asked:xs.includes(x),
        raw:frac(K(x),unit),guess:frac(v,u*unit),err:frac(short,scale)});
    }
    return {xs:xs.slice(1),price,curve,here:curve[pos],where,why,worst:frac(...worst)};
  }
  function rank(code){
    let edge=code===0?"Two edges of weight 1":code===1?"Only the edge of weight t":"One edge of weight 1 and one of weight t";
    return {edge,components:code===1?2:1,rank:code===1?1:2};
  }
  return {frac,grid,premium,scan,rank};
})();
const BoxGame=(()=>{
  function reduce(n,d) {
    let a=n,b=d;
    while(b)[a,b]=[b,a%b];
    return [n/a,d/a];
  }
  const show=([n,d])=>d===1n?String(n):n+"/"+d;
  function parse(raw){
    const s=raw.trim();
    if(/^\d+\s*\/\s*\d+$/.test(s)){
      const [n,d]=s.split("/").map(BigInt);
      return d?reduce(n,d):null;
    }
    if(!/^(?:\d+\.?\d*|\.\d+)$/.test(s))return null;
    const [m,f=""]=s.split(".");
    return reduce(BigInt(m+f),10n**BigInt(f.length));
  }
  const indices=n=>Array.from({length:n},(_,i)=>i);
  const survivors=({choices,asked,secret})=>asked.includes(secret)?[secret]:indices(choices).filter(i=>!asked.includes(i));
  function score(state){
    const cells=state.shares.map(parse),bad=cells.indexOf(null);
    if(bad>=0)return {note:"Check box "+bad+". Enter a nonnegative decimal or a fraction with positive denominator.",error:"Score pending."};
    const [n,d]=cells.reduce(([n,d],[a,b])=>reduce(n*b+a*d,b*d),[0n,1n]);
    const used="Assigned "+show([n,d])+". ";
    if(n>d)return {note:used+"Over budget by "+show(reduce(n-d,d))+".",error:"These predictions cannot come from one law."};
    const pick=survivors(state).reduce((i,j)=>cells[i][0]*cells[j][1]<=cells[j][0]*cells[i][1]?i:j);
    const [a,b]=cells[pick];
    return {note:used+"Unassigned "+show([d-n,d])+".",error:"Worst error "+show([b-a,b])+". A smallest surviving share is in box "+pick+"."};
  }
  function fresh(n){return {choices:n,secret:n-1,asked:[],shares:indices(n).map(()=>"1/"+n)};}
  function split(state){
    const s=survivors(state);
    return indices(state.choices).map(i=>!s.includes(i)?"0":s.length===1?"1":"1/"+s.length);
  }
  return {score,survivors,fresh,split};
})();
