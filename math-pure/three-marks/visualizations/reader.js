"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"rise":36,"two":2,"three":2,"price":12,"depth":2,"lineMass":3,"planeMass":2,"left":2,"right":5};
  const version="marks1";
  const valid=s=>s && s.v===version && (Object.entries(bounds).every(([k,[a,b]])=>Number.isInteger(s[k])&&s[k]>=a&&s[k]<=b));
  let current, committed;
  const bounds={rise:[1,144],two:[1,6],three:[1,4],price:[0,60],depth:[1,33],lineMass:[0,4],planeMass:[0,4],left:[2,12],right:[2,12]};
  function render(state) {
    current=state;
    for (const k of Object.keys(initial)){get(k).value=state[k];text(k+"Val",state[k]);}
 const {rise:m,two,three,price,depth:k,lineMass,planeMass,left:h,right:u}=state;
 const a=Rulers.measure(m,2,two),b=Rulers.measure(m,3,three),N=a.q*b.q;
 const D=(a.seen*Math.log(2)+b.seen*Math.log(3))/Math.log(N);
 text("heights","Remainders · "+m%a.q+" mod "+a.q+" and "+m%b.q+" mod "+b.q);
 text("missed","Lost layers · "+a.loss+" at two and "+b.loss+" at three");
 text("score",(D===0?"Identical readings":"Different readings")+" · N = "+N+" · visible fraction ≈ "+D.toFixed(5));
 get("layers").replaceChildren(...[a,b].map((x,i)=>{const row=document.createElement("div");row.append((i+2)+" · ");for(let j=0;j<x.loss+x.seen;j+=1){const z=document.createElement("span");z.textContent=j<x.loss?"lost":"visible";if(j<x.loss)z.className="delayed";row.append(z);}return row;}));
 const need=(a.loss*Math.log(2)+b.loss*Math.log(3))/2;
 text("minimum","Lower bound on total cost ≈ "+need.toFixed(4)+" · offer "+(price/10).toFixed(1));
 text("accept",price/10<need?"Offer ruled out":"Permitted by this bound alone");
 for(const [key,sc] of [["line",1],["plane",2]]){const w=Rulers.clock(k,sc);text(key,(sc===1?"Line":"Plane")+" · "+w.join(" + ")+" = "+w.reduce((x,y)=>x+y));}
 text("interval",k<=16?"Both clocks active":k<=32?"Only the plane clock remains":"Every cell has stopped");
 const pay=3*(lineMass+planeMass);
 text("payment","3 × ("+lineMass+" + "+planeMass+") = "+pay+" twelfths");
 text("fits",pay>12?"Impossible for clean pairs":pay===12?"Exact fit":(12-pay)+" twelfths unused");
 const a1=(2+9*h)*(2+4*u),a2=(2+4*h)*(2+9*u);
 text("pairing","Cross ratio · "+a1+"/"+a2+" ≈ "+(a1/a2).toFixed(5));
 text("verdict","Below "+(1+N*N)+" · zero intersection. The motion disappears modulo "+N+".");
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
  const actions={extra:{rise:36,two:3,three:2},repair:{rise:72,two:3,three:2},original:{rise:36,two:2,three:2},cheap:{price:10},raise:{price:50},four:{depth:4},five:{depth:5},last:{depth:33},tight:{lineMass:3,planeMass:1},over:{lineMass:3,planeMass:2}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
