"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"height":3,"offset":1,"depth":1,"part":0,"digits":3,"power":1,"peek":3,"source":3,"mid":3,"host":3,"fmore":0,"gmore":0,"portion":1,"length":6,"filled":4,"far":3,"units":2,"lag":1};
  const version="survival17b";
  const valid=s=>s && s.v===version && (Object.entries(bounds).every(([k,[a,b]])=>Number.isInteger(s[k])&&s[k]>=a&&s[k]<=b));
  let current, committed;
  const bounds={"height":[1,8],"offset":[0,8],"depth":[1,16],"part":[0,4],"digits":[1,9],"power":[0,9],"peek":[1,9],"source":[0,5],"mid":[0,5],"host":[0,5],"fmore":[0,5],"gmore":[0,5],"portion":[0,2],"length":[1,10],"filled":[0,10],"far":[2,256],"units":[1,24],"lag":[0,2]};

  function render(state) {
    current=state;
    for(const k of Object.keys(initial)){get(k).value=state[k];text(k+"Val",state[k]);}

const {height:h,offset:t,depth:k,part,digits,power,peek,source:a,mid:b,host:c,fmore,gmore,portion,length:L,filled,far}=state;
const {q,lamps,fixed,chain,signTrial,cost,ratios}=OldImage;
const marks=lamps(h,t,k,part);
const n=marks.K;
text("chosen","At depth "+k+". "+(t>h?"K exceeds h. Using K = "+h+". ":n===h?"The delays are equal. ":"First difference at depth "+(n+1)+". ")+"Dial sizes "+(2**(n+h))+" and "+(2**(2*h))+".");
text("histories","Cumulative lights for the old parcel. Early "+marks.e+", late "+marks.l+". "+(marks.e===marks.l?"This reading agrees.":"This reading separates them."));
text("joint","The shared readings are "+marks.both+" for the two dials together and "+marks.fresh+" for the new positions.");
const grid=get("lampGrid");grid.replaceChildren();
for(const [delay,label,style] of [[n,"Early","early"],[h,"Late","late"]]){
 const title=document.createElement("b");title.textContent=label;grid.append(title);
 const row=document.createElement("div");row.className="row17";
 for(let j=1;j<=2*h;j+=1){
   const cell=document.createElement("span");
   const on=(delay<j&&j<=delay+h);
   cell.className=(on?style:"")+(j===k?" chosen":"");
   cell.textContent=(on?"•":"")+j;row.append(cell);
 }
 grid.append(row);
}
text("levelChange","Active layers "+(n+1)+"–"+(h+n)+" and "+(h+1)+"–"+(2*h)+". Total distance "+marks.distance+". "+(k>2*h?"Past the last layer.":"Outlined boxes show the chosen depth."));
text("splitValue","With late share "+q(part,4)+" the old parcel gives "+q(marks.mixed,4)+" so far. The other parcel has the opposite share.");
const diff=marks.e-marks.l;
const bars=get("gapRows");bars.replaceChildren();
bars.style.setProperty("--nc",Math.min(8,2*h));
for(let j=1;j<=2*h;++j){
 const dp=OldImage.shifted(h,n,j)-OldImage.shifted(h,h,j);
 const top=h>n&&dp*h===(h-n)*j;
 const block=document.createElement("div");
 block.className=(top?"topSignal ":"")+(j===k?"atDepth":"");
 const val=document.createElement("small"),col=document.createElement("span"),idx=document.createElement("b");
 val.textContent=q(dp,4*j);
 col.style.height=(72*dp/j)+"px";
 idx.textContent=j+(top?" ★":"");
 block.append(val,col,idx);bars.append(block);
}
text("directGap","At depth "+k+" the early and late probabilities are "+q(marks.e,4*k)+" and "+q(marks.l,4*k)+". Gap "+q(diff,4*k)+". For your selected share the probability is "+q(marks.mixed,16*k)+".");
text("separateGap","At depth "+k+" the probabilities are "+q(32*k+marks.e,64*k)+" and "+q(32*k+marks.l,64*k)+". Gap "+q(diff,64*k)+". For your share the probability is "+q(128*k+marks.mixed,256*k)+".");
if(n===h){
 text("pairCount","No finite number of pairs distinguishes these identical cases.");
 text("retainBit","All gaps vanish. There is no distinguished depth.");
}else{
 const first=OldImage.jointCount(1,n+1),opt=OldImage.jointCount(h-n,h);
 text("pairCount","At 5% error, first depth "+(n+1)+" needs "+first+" pairs. Depth "+h+" needs "+opt+". "+(n===0?"All depths through "+h+" tie.":"Depth "+h+" is uniquely most informative."));
 const den=k*(h-n),keep=h*diff;
 text("retainBit","To simulate depth "+k+" from "+h+", keep the disagreement bit with probability "+q(keep,den)+", force disagreement with probability "+q(32*(den-keep)+marks.l*(h-n),64*den)+" and otherwise force agreement. Give the pair a fresh fair orientation.");
}
const loopAt=(delay,j)=>Math.max(0,j-delay);
const asDifference=delay=>loopAt(delay,k)+" − "+loopAt(delay,k-h)+" = "+(loopAt(delay,k)-loopAt(delay,k-h));
text("loopCheck","Use depths "+k+" and "+Math.max(0,k-h)+", with zero at depth zero. Multiplier "+(2**n)+" gives "+asDifference(n)+". Multiplier "+(2**h)+" gives "+asDifference(h)+".");
const {units,lag}=state;
text("massNow","First weight "+q(units,72)+". Old mass on the first pair "+q(units,2)+".");
for (const bFlag of [false,true]){
 const keys=OldImage.settings(units,lag,bFlag);
 const target=bFlag?"settingsGraph":"settingsJoint";
 const which=bFlag?"Separate graphs":"Joint projections";
 text(target,which+" need "+keys.length+" depths — "+keys.join(", ")+". "+(lag?"Threshold "+(bFlag?8:1)*lag+". "+(keys.includes(72)?"Keep 72.":"Replace 72."):"Keep both ends of the interval from 72 to 80."));
}
text("whySettings",lag?"To replace 72 use depth 80 with probability "+q((72-lag)*80,(80-lag)*72)+". Otherwise a constant bit would need probability "+q(units,2*lag)+" for joint projections or "+q(16*lag+units,32*lag)+" for graphs. A value above one is impossible.":"All depths up to 36 give the same law. Both ends of the next plateau are necessary.");
const line=fixed(digits,power,peek);
text("route","This dial has "+(2**digits)+" positions. The multiplier is "+(2**power)+".");
text("fixedHost","At depth "+peek+" there are "+(2**line.now)+" distinct answers, giving "+line.now+" lights. Multiplication by zero gives no lights.");
text("disappear",line.end?"The first light comes at "+(power+1)+". Final total "+line.end+".":"All traces vanish. Both totals are zero.");
const z=chain(a,b,c,fmore,gmore);
text("arrows","The powers of two have exponents "+z.t+" and "+z.u+". The direct charge is "+z.price+" local units.");
text("known","The two error bounds are "+q(2*z.firstBound,2)+" and "+z.secondBound+".");
text("select",z.first?"Use the midpoint of the available layers.":"Use the clipped second estimate.");
const show=x=>x.length?x.map(t=>q(2*t,2)).join(", "):"empty";
text("truth","True layers — "+show(z.trueLayers)+".");
text("selected","Predicted layers — "+show(z.estimate)+".");
text("errorTotal","Absolute error "+q(2*z.error,2)+". One third of the charge is "+q(z.price,3)+".");
const table=cost(portion);
text("rowMass","The two outer cuts need 6/24 and 8/24. The inner cuts need "+table.innerA+"/24 and "+table.innerB+"/24.");
text("forcedPrice","The two active split columns pay at most 14 × 4 units. The inner columns pay at most "+(table.innerA+table.innerB)+" × 3 more. Each unit is 1/24.");
text("coefficient","Maximum "+table.paid+"/24. Bound "+table.upper+"/24. Slack "+q(table.upper-table.paid,24)+".");
const s=signTrial(L,filled);
text("outcomes","Using "+s.s+" ones in "+L+" places. Counts of |Y| among "+s.n+" sign choices — "+s.counts.map(([k,v])=>k+" occurs "+v+(v===1?" time":" times")).join(", ")+".");
text("meanLoss","Sign rule error "+q(s.n*L-s.sum,s.n*L)+". Zero rule error "+q(s.s,L)+".");
text("mixedLoss","Mixed mean absolute error "+s.mixed.toFixed(4)+".");
text("uniform","Uniform bound ≈ "+s.alpha.toFixed(4)+". The rule uses this probability to select the sign estimate.");
const [tot,lay]=ratios(far);
text("twoTotals","Totals — "+q(far-1,4*far)+" ≈ "+tot.toFixed(4)+". Limit 1/4.");
text("twoProfiles","Layers — "+q(far-1,3*far+1)+" ≈ "+lay.toFixed(4)+". Limit 1/3.");
get("totBar").style.width=(300*tot)+"%";get("layBar").style.width=(300*lay)+"%";
text("asym","The right edge marks 1/3 on both bars. One endpoint pair can be distinguished by a single query at depth two.");

  }
  function update(change,save=true) {
    const next={...current,...change,v:version};
    if(!valid(next))return;
    if(save&&JSON.stringify(next)!==JSON.stringify(committed)){
      history.pushState(next,"",location.href);committed=next;
    }
    render(next);
  }
  function slider(id,key=id){
    get(id).oninput=e=>update({[key]:e.target.valueAsNumber},false);
    get(id).onchange=e=>update({[key]:e.target.valueAsNumber});
  }
  function restore(state){
    const data=valid(state)?state:committed??{...initial,v:version};
    if(!valid(state))history.replaceState(data,"",location.href);
    committed=data;render(data);
  }
  Object.keys(initial).forEach(k=>slider(k));

  const actions={"start":{"height":3,"offset":1,"depth":1,"part":0},"see":{"height":3,"offset":1,"depth":2,"part":0},"halfway":{"height":3,"offset":1,"depth":3,"part":2},"noGap":{"height":3,"offset":3,"depth":4},"finish":{"height":3,"offset":1,"depth":6},"gone":{"digits":3,"power":3,"peek":3},"first":{"digits":3,"power":0,"peek":1},"twice":{"digits":3,"power":1,"peek":3},"exactCase":{"source":3,"mid":3,"host":3,"fmore":0,"gmore":0},"preferHalf":{"source":3,"mid":3,"host":3,"fmore":1,"gmore":2},"emptyCase":{"source":3,"mid":3,"host":0,"fmore":0,"gmore":0},"leftmost":{"portion":0},"even":{"portion":1},"rightmost":{"portion":2},"dense":{"length":6,"filled":6},"sparse":{"length":6,"filled":1},"blank":{"length":6,"filled":0},"near":{"far":3},"large":{"far":32},"further":{"far":256},"bestDepth":{"height":3,"offset":1,"depth":3,"part":0},"twoWays":{"height":6,"offset":3,"depth":4,"part":0},"waitSix":{"height":6,"offset":3,"depth":6,"part":0},"allEqual":{"height":3,"offset":0,"depth":1,"part":0},"atJoint":{"units":2,"lag":1},"pastJoint":{"units":3,"lag":1},"atGraph":{"units":16,"lag":1},"pastGraph":{"units":17,"lag":1},"noWait":{"units":2,"lag":0},"loopFive":{"height":3,"offset":1,"depth":5,"part":0},"loopSix":{"height":3,"offset":1,"depth":6,"part":0}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
