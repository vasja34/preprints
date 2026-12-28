"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"face":3,"order":0,"lights":4,"rate":4,"local":3,"w":1900,"depth":1820,"c1":5,"c2":3,"c3":2,"c4":1,"h":3,"n":4,"size":8,"degree":3,"scale":1,"mask":15,"shift":0};
  const version="gaussian-groups-2";
  const valid=s=>s && s.v===version && (inside(s.face,1,6)&&inside(s.order,0,23)&&inside(s.lights,2,16)&&inside(s.rate,1,7)&&inside(s.local,3,6)&&inside(s.w,1850,1920)&&inside(s.depth,1800,1840)&&[s.c1,s.c2,s.c3,s.c4].every(c=>inside(c,0,8))&&inside(s.h,2,14)&&inside(s.n,s.h,32)&&inside(s.size,4,12)&&inside(s.degree,3,Math.min(7,s.size))&&inside(s.scale,1,2)&&inside(s.mask,0,255)&&inside(s.shift,-20,40));
  let current, committed;
    const inside=(x,a,b)=>Number.isInteger(x)&&x>=a&&x<=b;
  const number=(x,digits=4)=>Number.isInteger(x)?String(x):x.toFixed(digits);
  const range=(id,x,label,high)=>{
    const e=get(id);
    if(high!==undefined)e.max=high;
    e.value=x;
    e.setAttribute("aria-valuetext",String(label));
    e.setAttribute("aria-describedby",id+"Read");
    text(id+"Read",label);
  };
  function putRows(id, entries){
    const out=document.createDocumentFragment();
    for(const values of entries){
      const tr=document.createElement("tr");
      values.forEach((value,j)=>{
        const cell=document.createElement(j?"td":"th");
        if(!j) cell.scope="row";
        cell.textContent=String(value);
        tr.append(cell);
      });
      out.append(tr);
    }
    get(id).replaceChildren(out);
  }
  function strip(id,entries){
    const out=document.createDocumentFragment();
    for(const [label,x,shade] of entries){
      const box=document.createElement("div"),bar=document.createElement("span"),title=document.createElement("b");
      box.className=shade;
      title.textContent=label;
      bar.style.width=Math.max(0,Math.min(1,x))*100+"%";
      bar.setAttribute("aria-hidden","true");
      box.append(title,bar);out.append(box);
    }
    get(id).replaceChildren(out);
  }
  const {q,choose,die,game,laws,proof,tree,counters}=Bounds;
  const show=x=>x===0?"0":x<0.00001||x>9999?x.toExponential(4):String(Number(x.toPrecision(6)));
  function four(s){
    const row=die(s.face,s.order);
    const k=row.filter(x=>x==="F").length;
    range("order",s.order,s.order+1);
    for(let i=1;i<=6;i++)get("face"+i).setAttribute("aria-pressed",String(s.face===i));
    row.forEach((x,i)=>{const e=get("lamp"+i);e.className=x==="F"?"fail":"pass";e.textContent=x;});
    text("seen","Die "+s.face+". From left to right "+row.join(", ")+". Failed pairs "+choose(k,2)+".");
  }
  function lights(s){
    const r=game(s.lights,s.rate);
    const {n,k,t,den,low,mid,high,bill}=r,num=r.s;
    range("lights",n,n);
    range("rate",num,q(num,8));
    text("moment","Average failures "+q(n*num,8)+". Average failed pairs "+q(choose(n,2)*num*num,64)+".");
    text("centre","Mean square count "+q(n*num*t,64)+". Divide by the mean to get "+q(t,8)+". Choose k = "+k+".");
    text("quadratic","Bill (K − "+k+")(K − "+(k+1)+") / "+k*(k+1)+".");
    text("best","Greatest all-pass chance "+q(low,den)+". "+(5*low<den?"One fifth is impossible.":5*low===den?"One fifth is attained.":"The upper bound alone allows one fifth."));
    text("fairness","Under full independence the chance is about "+show((1-num/8)**n)+".");
    putRows("dieLaw",[[0,q(low,den)],[k,q(mid,den)],[k+1,q(high,den)]]);
    putRows("prices",bill.map(([i,y])=>[i,Number(i===0),q(y,k*(k+1))]));
    strip("probBars",[["Maximum · "+q(low,den),low/den,"plum"],["Independent · "+show((1-num/8)**n),(1-num/8)**n,"blue"]]);
  }
  function price(s){
    const h=s.local,w=s.w/100,d=s.depth/100,r=proof(h,w,d);
    range("local",h,h);
    range("w",s.w,"−"+w.toFixed(2));
    range("depth",s.depth,d.toFixed(2));
    const floor=Math.max(0,1-r.F),ceiling=Math.min(1,r.P);
    const difference=1-r.F-r.P;
    text("params","β ≈ "+show(r.beta)+", K₀ ≈ "+show(r.K)+", v ≈ "+show(r.v)+".");
    putRows("charges",[["Outside observed backgrounds",show(r.Uu)],["Outside the references",show(r.Uw)],["Lost inside",show(r.extra)],["Total F",show(r.F)]]);
    putRows("chanceCharges",[["Few low blocks",show(4/r.Lv)],["Many get through",show(2/r.Ld)],["Total P",show(r.P)]]);
    text("inputs","Lower estimates for the two counts are about "+show(r.Lv)+" and "+show(r.Ld)+".");
    text("bounds","Marked lower bound ≈ "+show(floor)+". Ordinary upper bound ≈ "+show(ceiling)+".");
    text("decision",difference>1e-10?"Separated. Margin ≈ "+show(difference)+".":"Inconclusive. The two estimates leave no certified gap.");
    text("reason",r.F>=1?"The loss bound has used up the entire rank.":difference>1e-10?"Try changing only the reference.":"Changing the proof may help.");
    strip("pairBars",[["Rank · lower bound",floor,"plum"],["Probability · upper bound",ceiling,"blue"]]);
    get("command").textContent="python3 src/python/reference.py certify 256 "+h+" 0.4 24 "+w.toFixed(2)+" "+d.toFixed(2);
  }
  function surface(s){
    const {h,n}=s;
    const counts=[s.c1,s.c2,s.c3,s.c4],r=counters(counts),result=tree(h,n);
    counts.forEach((x,i)=>range("c"+(i+1),x,x));
    text("threshold","Third largest t = "+r.t+". Remainders "+r.rest.join(", ")+".");
    text("newTotal","Bound costs 3 × "+r.t+" + "+r.rest.join(" + ")+" = "+r.charged+" against "+r.original+".");
    strip("before",counts.map((x,i)=>["Line "+(i+1)+" · "+x,x/8,"blue"]));
    strip("after",r.rest.map((x,i)=>["Line "+(i+1)+" · "+r.t+" + "+x+" = "+(x+r.t),(x+r.t)/8,"plum"]));
    for(const span of get("after").querySelectorAll("span")){
      const base=document.createElement("i");
      base.style.width=12.5*r.t+"%";
      span.parentElement.append(base);
    }
    range("h",h,h);
    range("n",n,n);
    get("n").min=String(h);
    get("n").value=n;
    text("circuitValue","Disjoint groups of "+result.j+" lines. Squared bounds "+q(...result.lower)+" and "+q(...result.upper)+".");
    text("sharp",n===h?"One basis. All combinations agree.":n===h+1?"One circuit. Exact distance √2/"+n+".":"An interval of bounds. The exact maximum need not be known.");
  }
  function endpoints(s){
    const l=s.size,H=s.degree,d=s.scale*l;
    const {early,late,den}=laws(l,H,d);
    range("size",l,l);range("degree",H,H,Math.min(l,7));range("scale",s.scale,q(1,d));
    const picked=early.map((_,i)=>i).filter(i=>i<=H&&(H-i)%2===0);
    const bill=v=>picked.reduce((sum,i)=>sum+v[i],0);
    const one=bill(early),two=bill(late),tv=one-two;
    if(early.reduce((total,x,i)=>total+Math.abs(x-late[i]),0)!==2*tv) throw new Error("Parity sum");
    putRows("masses",early.flatMap((x,i)=>!x&&!late[i]?[]:[[String(i)+(picked.includes(i)?" ★":""),q(x,den),q(late[i],den)]]));
    text("tvEvent","Add rows "+picked.join(", ")+". The two totals are "+q(one,den)+" and "+q(two,den)+".");
    text("tvDist","Largest gap over all events = "+q(tv,den)+".");
    const lo=Math.min(early[0],late[0]),hi=Math.max(early[0],late[0]);
    text("windowValue","No low blocks. Minimum "+q(lo,den)+", maximum "+q(hi,den)+".");
    text("fullLaw","Independent value ≈ "+show((1-1/d)**l)+". Same moments through order "+H+" in the binomial basis.");
    text("difference","Width "+q(hi-lo,den)+". "+(hi===lo?"Every block is included in the test.":early[0]<late[0]?"The shorter support gives the lower endpoint.":"The shorter support gives the upper endpoint."));
  }
  function resolution(s){
    const c=Bounds.cube(s.mask);
    for(let i=0;i<8;i++)get("pick"+i).setAttribute("aria-pressed",String(Boolean(s.mask&(1<<i))));
    text("bitTotal",c.size+" marked. Column sum modulo two = "+c.word+".");
    text("exactMask","Chance of this pattern before the shuffle "+c.first+", afterwards "+c.second+".");
    text("maskWhich",c.plane?"A plane. Both rules can produce it.":c.size===4?"Only the shuffle can produce it. The count is still four.":c.first==="0"?"Neither rule can make this count. Try zero, four or eight.":"A constant answer. Both rules can give this pattern.");
    const x=s.shift/10,g=Bounds.gap(x);
    range("shift",s.shift,x.toFixed(1));
    strip("resolutionBars",[["Failed sensors · "+g.toFixed(5),g,"blue"],["Failing blocks · 0",0,"plum"]]);
    text("limitText","The largest difference at s = "+x.toFixed(1)+" is about "+g.toFixed(5)+" on sensor labels. On blocks it tends to zero.");
  }
  function render(state) {
    current=state;
    four(state);lights(state);price(state);surface(state);endpoints(state);resolution(state);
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
  for(const id of ["order","lights","rate","local","w","depth","c1","c2","c3","c4","n","degree","scale","shift"])slider(id);
  for(let k=0;k<8;k++)get("pick"+k).onclick=()=>update({mask:current.mask^(1<<k)});
  for(let face=1;face<=6;face++)get("face"+face).onclick=()=>update({face});
  for(const name of ["input","change"]){
    get("h").addEventListener(name,e=>{
      const h=e.target.valueAsNumber;
      update({h,n:Math.max(h,current.n)},name==="change");
    });
    get("size").addEventListener(name,e=>{
      const size=e.target.valueAsNumber;
      update({size,degree:Math.min(size,current.degree)},name==="change");
    });
  }
  const actions={
    fair:{lights:4,rate:4},six:{lights:6,rate:4},five:{lights:5,rate:4},changed:{lights:7,rate:3},
    mainBound:{local:3,w:1900,depth:1820},tighter:{local:3,w:1895,depth:1820},failed:{local:4,w:1900,depth:1820},restored:{local:4,w:1875,depth:1820},
    merge:{c1:5,c2:3,c3:2,c4:1},tie:{c1:4,c2:4,c3:4,c4:3},empty:{c1:0,c2:0,c3:0,c4:0},
    circuit:{h:3,n:4},nothing:{h:3,n:3},larger:{h:4,n:6},
    plane:{mask:15},swapped:{mask:23},diagonal:{mask:153},onlyTwo:{mask:3},
    stricter:{shift:-20},middle:{shift:0},easier:{shift:20},
    three:{size:8,degree:3,scale:1},four:{size:8,degree:4,scale:1},all:{size:6,degree:6,scale:1}
  };
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
