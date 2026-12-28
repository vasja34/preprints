"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"mode":0,"position":11,"units":120,"at":65,"step":134};
  const version="gaussian-feedback-1";
  const valid=s=>s && s.v===version && ([['position',1,48],['mode',0,2],['units',0,144],['at',0,180],['step',80,200]].every(([k,l,h])=>Number.isInteger(s[k])&&s[k]>=l&&s[k]<=h));
  let current, committed;
  function show(x){return x>0?'+'+x:String(x).replace('-','−');}
  function point(i,v){return [29+569*i/48,75-1.5*v];}
  function render(state) {
    current=state;
    
    for(const id of ['position','units','at','step'])get(id).value=state[id];
    const {position:p,units,at,step,mode}=state;
    const z=Switches.trace(mode),v=z.total[p],first=z.total.findIndex(x=>x>0);
    text('positionValue',p+' of 48');
    text('running','Total '+show(v)+(first>=0&&first<=p?' · failed at card '+first:' · rule holds so far'));
    text('card','Card '+p+' goes from '+show(z.base[p-1])+' to '+show(z.cards[p-1])+' in tripled units.');
    text('changes','Change so far '+z.cost[p]+' of '+z.cost[48]+' units. Whole-deck error '+Switches.fraction(z.cost[48],144)+'.');
    get('cards').replaceChildren(...z.cards.map((x,i)=>{
      const a=document.createElement('span');a.textContent=show(x);
      a.className=(i>=p?'future':x>0?'pos':'neg')+(p===i+1?' now':'');return a;
    }));
    get('trail').setAttribute('stroke',first>0?'#a33b18':'#155b6f');
    get('trail').setAttribute('points',z.total.map((n,i)=>point(i,n).join(',')).join(' '));
    const [cx,cy]=point(p,v);get('where').setAttribute('cx',cx);get('where').setAttribute('cy',cy);
    for(const [j,id] of ['pass','reverse','base'].entries())get(id).setAttribute('aria-pressed',String(j===mode));
    const m=Switches.target(units);text('fraction',m.scalar);
    text('answer',m.pass?'Both tests pass':'Only the ordinary law passes');
    text('recipe','Ordinary law · put weight '+m.scalar+' on reversal and the rest on the original table.');
    text('short',m.pass?'Joint rule · put weight '+m.marked+' on the best joint deck. Keep the rest and sort within blocks.':'Even the best joint deck falls short by '+m.missing+'.');
    text('atValue',(at/100).toFixed(2));const b=Switches.branches(at/100);
    if(b.tail){
      text('branches','Use the central interval');text('balance','Draw a new normal score between ±'+b.l.toFixed(5)+'.');
      text('moment','The symmetric choice has conditional mean zero. It maximizes distance. Other choices can improve the price.');
    }else{
      text('branches','−'+b.u.toFixed(4)+' or +'+b.v.toFixed(4));
      text('balance',((1-b.p)*100).toFixed(3)+'% on the negative branch and '+(b.p*100).toFixed(3)+'% on the positive branch.');
      text('moment','Contributions −'+((1-b.p)*b.u).toFixed(5)+' and +'+(b.p*b.v).toFixed(5)+'. They cancel.');
    }
    const w=Switches.walk(step);text('stepValue',(step/100).toFixed(2));
    text('price','C(c) ≈ '+w.cost.toPrecision(6));
    text('median','Upper bound on the median integral ≈ '+w.median.toFixed(6)+'.');
    text('gapNote',step===134?'The walk fails. At d(1.34) both experiments are feasible but the marked price is strictly higher.':w.median<0?'The scalar optimizer fails the median test. Common feasibility must be checked separately.':'This upper bound alone does not decide the median test.');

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
  for(const id of ['position','units','at','step'])slider(id);
  const actions={first:{position:1},second:{position:24},all:{position:48},pass:{mode:0},reverse:{mode:1},base:{mode:2},mix:{units:84},edge:{units:112},bad:{units:120},max:{units:144},tied:{at:0},unequal:{at:120},tail:{at:150},shorter:{step:80},one:{step:100},gap:{step:134}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
