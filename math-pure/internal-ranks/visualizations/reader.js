"use strict";
(() => {
  const get=id=>document.getElementById(id);
  const text=(id,value)=>{get(id).textContent=String(value);};
  const initial={"card":28,"mode":0,"mask":13260,"b":2,"m":101,"x0":1,"x1":-1,"x2":1,"x3":-1,"lambda":49};
  const version="deck-1";
  const valid=s=>s && s.v===version && (["card","mode","mask","b","m","x0","x1","x2","x3","lambda"].every(id=>Number.isInteger(s[id]))&&s.card>=0&&s.card<64&&s.mode>=0&&s.mode<=1&&s.mask>=0&&s.mask<=65535&&s.b>=2&&s.b<=32&&s.m>=2&&s.m<=10001&&s.lambda>=8&&s.lambda<=200&&[0,1,2,3].every(i=>Math.abs(s["x"+i])<=2));
  let current, committed;
  const sets=[Deck.masks(0),Deck.masks(1)];
  function show(i,swap){
    const {a,d,j,r,z}=Deck.decode(i);
    const X="letters "+a+" and "+d, Y="position "+(j+1)+", letter "+z+", spare "+r;
    return "Card "+i+" · "+(swap?[Y,X]:[X,Y]).join(" | ");
  }
  const label=(s,i)=>s===0?"letters "+(i>>2)+" and "+(i&3):"position "+((i>>3)+1)+", letter "+((i>>1)&3)+", spare "+(i&1);
  const group=Array.from({length:16},(_,i)=>{
    let cell=document.createElement("button");
    cell.type="button";cell.onclick=()=>update({mask:current.mask^(1<<i)});
    get("cells").appendChild(cell);
    return cell;
  });
  function render(state) {
    current=state;
    const {card,mask,mode,b,m,lambda}=current;
    for(const id of ["card","b","m","lambda","x0","x1","x2","x3"])get(id).value=current[id];
    text("cv",card);text("bv",b);text("mv",m);text("lv",lambda);
    const p=Deck.decode(card),c=Deck.exchange(card),other=p.j?p.a:p.d;
    text("digits","Exchange ("+((p.a^p.d)&1)+", "+(other>>1)+") with ("+(p.z&1)+", "+p.r+").");
    text("source",show(card,false));text("partner",show(c,true));
    text("check",c===card?"This card stays in place. The average savings come from the whole shuffle.":"Apply the rule again to get card "+Deck.exchange(c)+".");
    get("left").setAttribute("aria-pressed",mode===0);
    get("right").setAttribute("aria-pressed",mode===1);
    text("mapping",mode?"Read across, starting at zero. Positions change every eight cells, letters every two. The spare bit alternates.":"Rows show the first letter, columns the second. Both run from 0 to 3.");
    group.forEach((button,i)=>{
      const yes=Boolean(mask&(1<<i));
      button.setAttribute("aria-label","Answer "+i+", "+label(mode,i));
      button.setAttribute("aria-pressed",yes);button.textContent=i+(yes?" ✓":" ·");
    });
    const t=Deck.tally(mode,mask);
    text("balanced",t.hits+" of 16 marked · "+(t.k<0?"independent and fair":"condition fails"));
    text("witness",t.k<0?"Every possible second report leaves two yes answers among four.":"If the second report gives "+label(1-mode,t.k)+", the chance of yes is "+t.within+"/4.");
    text("total","Enumerating all 65,536 tables gives "+sets[mode].length+" admissible questions, or "+sets[mode].length/2+" up to complement.");
    const r=Deck.prices(b,m),pct=100*r.lower/r.upper;
    text("bounds","Rounded bounds · "+r.lower.toFixed(4)+" to "+r.upper.toFixed(4)+" bits per trial");
    get("guaranteed").style.width=pct+"%";
    text("share","Guaranteed share "+pct.toFixed(2)+"% after rounding.");
    text("which",m>=21?"Mean error allowance for variation at most the exchange price, approximately "+(10/(m-1)).toFixed(5)+".":b===2&&m===2?"The 64-card estimate is separate.":"The large-alphabet estimate starts at 21 digits. Zero here is only the trivial guarantee.");
    const x=[0,1,2,3].map(i=>current["x"+i]);
    x.forEach((a,i)=>text("y"+i,a));
    const g=Deck.grid(x,lambda);
    text("tails","Suffix totals in scale order ("+g.tail.join(", ")+"). Largest magnitude "+g.t+".");
    text("interval","Rounded bounds · "+g.lo.toFixed(3)+" to "+g.hi.toFixed(3)+" bits per trial");
    text("blocks",g.w===0?"The two lists coincide.":g.w+" unmatched blocks. "+(g.t===g.w?"The largest suffix captures every change.":"Some changes can cancel in the suffix totals."));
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
  for(const id of ["card","b","m","lambda","x0","x1","x2","x3"])slider(id);
  get("again").onclick=()=>update({card:Deck.exchange(current.card)});
  get("invert").onclick=()=>update({mask:65535-current.mask});
  const actions={example:{card:28},fixed:{card:0},left:{mode:0},right:{mode:1},columns:{mask:0x33cc},splitmask:{mask:255},tiny:{b:2,m:2},middle:{m:101},far:{m:10001},straight:{x0:1,x1:1,x2:1,x3:1},mixed:{x0:1,x1:-1,x2:1,x3:-1},zero:{x0:0,x1:0,x2:0,x3:0}};
  for(const [id,change] of Object.entries(actions))get(id).onclick=()=>update(change);
  document.querySelector(".rail .reset").onclick=()=>update(initial);
  restore(history.state);
  window.addEventListener("popstate",e=>restore(e.state));
  
  document.documentElement.classList.add("ready");
})();
