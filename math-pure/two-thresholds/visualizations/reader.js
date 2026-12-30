"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"word":144,"six":3,"two":5,"r":1890,"s":0,"fraction":1260};
  const version="streets-1";
  const valid=s=>s && s.v===version && (["word","six","two","r","s","fraction"].every(k=>Number.isInteger(s[k])&&s[k]>=0)&&s.word<512&&s.six<=3&&s.two<=8&&s.r+s.s<=2520&&s.fraction<=2520);
  let current, committed;
  const n=Streets.n,legal=Streets.deck();
  function pretty(a){
    let b=n,x=a;
    while(b){[x,b]=[b,x%b];}
    return n===x?String(a/n):a/x+"/"+(n/x);
  }
  const tiles=Array.from({length:9},(_,i)=>{
    const btn=document.createElement("button");
    btn.type="button";btn.setAttribute("aria-label","Lamp in row "+(Math.floor(i/3)+1)+", column "+(i%3+1));
    btn.onclick=()=>update({word:current.word^(1<<i)});
    get("board").appendChild(btn);return btn;
  });
  const price=x=>x.toFixed(6);
  function render(state) {
    current=state;
    const {word,six,two,r,s,fraction}=state;
    tiles.forEach((btn,i)=>{
      let on=Boolean((word>>i)&1);
      btn.setAttribute("aria-pressed",on);btn.textContent=on?"●":"○";
    });
    const q=Streets.info(word);
    text("counts",q.count+" lit · "+(q.legal?"legal window":"a street fails"));
    text("rule",q.legal?(q.count===0?"The dark window occupies four cards.":"This picture is on one card."):(q.k>=0?"Row "+(q.k+1)+" has exactly two lights.":"Column "+(q.l+1)+" has odd weight."));
    text("enumeration","Rows ("+q.a.join(", ")+"), columns ("+q.b.join(", ")+"). "+legal.length+" of the 512 windows work.");
    for(let id of ["six","two","r","s","fraction"])get(id).value=state[id];
    text("sixN",six);text("twoN",two);
    const top=Streets.choose(six,two);
    get("bars").replaceChildren();
    if(top.ok){
      text("used",six+" bright, "+two+" with a pair, "+top.c+" dark.");
      for(let i=0;i<8;i++){
        let el=document.createElement("span"),k=i<six?6:i<six+two?2:0;
        el.style.height=(25+12*k)+"px";el.textContent=String(k);
        if(!k)el.className="empty";
        get("bars").appendChild(el);
      }
      text("score",top.total+" of 36 lights · "+(top.total===28?"best possible":"room for "+(28-top.total)+" more"));
    }else{
      text("used",top.c<0?"You selected more than eight cards.":"You would need "+top.c+" blank cards. Only four exist.");
      text("score","Try a different selection.");
    }
    text("rv",pretty(r));text("sv",pretty(s));text("tv",pretty(fraction));
    let zone=Streets.area(r,s);
    get("point").setAttribute("cx",36+r/10);get("point").setAttribute("cy",276-s/10);
    text("answer",["Extra cost and no exact realization","No extra cost. Exact realization fails.","Both tests pass."][zone]);
    text("where","Larger reading "+(Math.max(r,s)/n).toFixed(5)+" vs 7/9. Larger of 7r − 2s and 7s − 2r is "+(Math.max(7*r-2*s,7*s-2*r)/n).toFixed(5)+" vs 5. Rounded for display.");
    let a=Streets.price(r,s),b=Streets.profile(r,s,fraction/n);
    text("parameters","Current readings r = "+pretty(r)+", s = "+pretty(s)+".");
    text("allowed","Cheapest interval ["+price(b.low)+", "+price(b.high)+"].");
    text("picked","Chosen common tail "+price(b.value)+". "+(b.err>1e-12?"Charge above minimum at this level "+price(b.err)+".":"Within the interval here."));
    text("charges","Street "+price(a.J)+" · extra "+price(a.D));
    let total=a.J+a.D;
    text("summary","Grid price "+price(total)+" in score units. Indigo gives the separate charge and plum gives the excess. All decimals are rounded.");
    get("localbar").style.width=(total?100*a.J/total:0)+"%";get("extra").style.width=(total?100*a.D/total:0)+"%";
    text("wherecost",zone===0?"Extra charge occurs for t between "+price(r>s?a.p:1-a.q)+" and "+price(r>s?a.q:1-a.p)+".":"The chosen rule works at every threshold without extra cost.");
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
  for(const key of ["six","two","fraction"])slider(key);
  for(const id of ["r","s"]){
    const other=id==="r"?"s":"r";
    function move(e,save){
      let v=e.target.valueAsNumber;
      update({[id]:v,[other]:Math.min(current[other],n-v)},save);
    }
    get(id).oninput=e=>move(e,false);get(id).onchange=e=>move(e,true);
  }
  get("next").onclick=()=>update({word:legal.find(v=>v>current.word)??legal[0]});
  get("mirror").onclick=()=>update({r:current.s,s:current.r});
  const actions={off:{word:0},bad:{word:27},best:{six:3,two:5},trade:{six:2,two:6},short:{six:1,two:1},start:{r:1890,s:0},enter:{r:1890,s:315},scalar:{r:1960,s:0},linear:{r:1800,s:0},corner:{r:1960,s:560},loss:{r:2268,s:0},full:{r:2520,s:0},switch:{r:0,s:2520},middle:{fraction:1260},quarter:{fraction:630}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
