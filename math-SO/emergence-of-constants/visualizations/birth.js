"use strict";
// All drawings are computed from the same state as the accessible numeric readings.
function birthChapter(by, put) {
  const purple="#55369e", berry="#8a365c", ink="#231f36", soft="#d9d3e6";
  const fmt=n=>n.toLocaleString("en-US"), sign=n=>n>0?"+"+n:String(n).replace("-","−");
  const tag=(x,y,label,size=15,fill=ink,align="middle")=>
    `<text x="${x}" y="${y}" font-size="${size}" text-anchor="${align}" fill="${fill}">${label}</text>`;
  const line=(a,b,x,y,c=soft,w=1,dash="")=>
    `<path d="M${a} ${b}L${x} ${y}" fill="none" stroke="${c}" stroke-width="${w}" stroke-dasharray="${dash}"/>`;
  const dot=(x,y,r,c,s=c)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${c}" stroke="${s}"/>`;
  const rect=(x,y,w,h,fill,stroke="none",r=0)=>
    `<rect x="${x}" y="${y}" width="${w}" height="${h}" fill="${fill}" stroke="${stroke}" rx="${r}"/>`;
  function draw(id,alt,content){
    by(id).innerHTML=`<svg viewBox="0 0 380 245" role="img" xmlns="http://www.w3.org/2000/svg">${content}</svg>`;
    by(id).firstChild.setAttribute("aria-label",alt);
  }
  const scenes=[...document.querySelectorAll(".journey article")];
  const tabs=[...document.querySelectorAll("[data-scene]")];
  const init={scene:0,matched:false,extraPair:false,flip:false,turns:0,
    generation:3,repeatChild:false,targetLeaves:12,radius:3,people:2,individual:false,splitLaw:false};
  let s=init;
  function chips(){
    const val=s.flip?-1:1, n=s.extraPair?3:1, balance=sign((n-1)*val);
    const chip=(x,y,v)=> (v?dot(x,y,24,purple):rect(x-23,y-23,46,46,berry,"none",3))+
      tag(x,y+6,sign(v?val:-val),18,"white");
    let marks=tag(190,30,"Pieces on the table",15);
    for(let j=0;j<=n;j++) marks+=chip(190+(j-n/2)*68,74,j<n);
    marks+=line(31,119,349,119)+tag(190,151,s.matched?"After the exchange":"Balance before the exchange",15);
    if(s.matched){
      marks+=rect(n===3?216:138,169,104,48,"#f5f4fc",ink,18)+tag(n===3?268:190,198,"0  neutral",15);
      if(n===3) marks+=chip(86,193,true)+chip(154,193,true);
    }else marks+=tag(190,202,Array(n).fill(sign(val)).concat(sign(-val)).join("   ")+"   =   "+balance,23,purple);
    const count=n+1-Number(s.matched);
    const result=`${count} piece${count===1?"":"s"} · balance ${balance}`;
    draw("chipArt",n+" round and one square. "+result,marks);
    put("chipTotal",result);
    put("chipMath",s.matched?"The traded pair is now one neutral piece. The balance stayed the same.":
      n===1?"One +1 and one −1 leave zero. Both pieces are still present.":"After one pair cancels, two circles determine the sign.");
    put("pairUp",s.matched?"Reopen the pair":"Match pairs");
    put("extra",s.extraPair?"Remove two circles":"Add two circles");
  }
  function turns(){
    const pts=[[270,120],[190,40],[110,120],[190,200]], labels=["+1","i","−1","−i"];
    let content=line(58,120,322,120)+line(190,28,190,216)+dot(190,120,80,"none",soft);
    const route=["+1"];
    for(let j=0;j<s.turns;j++){
      const from=pts[(4+s.sense*j)%4], i=(4+s.sense*(j+1))%4, end=pts[i];
      route.push(labels[i]);
      content+=`<path d="M${from.join(" ")}A80 80 0 0 ${s.sense===1?0:1} ${end.join(" ")}" stroke="${purple}" stroke-width="3" fill="none"/>`;
      const a=-s.sense*(j+.5)*Math.PI/2;
      content+=`<path d="M-6 -5 L6 0 L-6 5Z" fill="${purple}" transform="translate(${190+80*Math.cos(a)} ${120+80*Math.sin(a)}) rotate(${a*180/Math.PI-90*s.sense})"/>`;
    }
    const at=(4+s.sense*s.turns)%4;
    pts.forEach(([x,y],i)=>{
      content+=dot(x,y,i===at?10:6,i===at?berry:"white",i===at?berry:purple);
      content+=tag(190+(x-190)*1.37,126+(y-120)*1.32,labels[i],19,ink);
    });
    const msg=`Step ${s.turns} of 4 · ${labels[at]}`;
    content+=tag(190,109,labels[at],21,berry)+tag(190,151,"step "+s.turns,14);
    draw("turnArt",msg+". "+route.join(" then "),content);
    put("quarterRead",msg);
    put("turnRule",s.sense===1?"Swap the two coordinates and reverse the new first sign. (x, y) → (−y, x).":"Swap the two coordinates and reverse the new second sign. (x, y) → (y, −x).");
    put("turnTrack",route.join(" → ")+(s.turns===2?"   ·   The opposite.":s.turns===4?"   ·   Back at the start.":""));
    put("advance",s.turns===4?"Start over":"Turn once");
    by("rewind").disabled=!s.turns;
  }
  function trees(){
    const j=s.generation, size=[1,1], repeat=s.repeatChild;
    while(size.length<=j+1 || size.at(-1)<s.targetLeaves)
      size.push(size.at(-1)+(repeat?size.at(-1):size.at(-2)));
    const leaves=size[j+1], previous=size[j], q=leaves/previous;
    let image="";
    if(leaves<=34){
      // Allocate one horizontal slot per actual leaf, including duplicate names.
      const nodes=[], edges=[];
      function open(t,lo,level){
        const x=16+348*(lo+size[t]/2)/leaves,y=22+198*level/j;
        nodes.push([x,y,t]);
        if(t>1){
          const left=t-(repeat?1:2);
          for(const [child,start,dashed] of [[left,lo,false],[t-1,lo+size[left],true]]){
            const [cx,cy]=open(child,start,level+1);
            edges.push(line(x,y,cx,cy,dashed?berry:purple,1.6,dashed?"5 3":""));
          }
        }
        return [x,y];
      }
      open(j+1,0,0);
      image=edges.join("");
      const r=leaves<=10?13:leaves<=17?8:4;
      for(const [x,y,t] of nodes){
        image+=dot(x,y,r,t<2?purple:"white",purple);
        if(r>=8) image+=tag(x,y+r*.36,String.fromCharCode(65+t),r*1.1,t<2?"white":purple);
      }
      put("treeLegend","Each fork opens both branches. Each solid dot is one leaf. Count repeated names every time.");
    }else{
      const last=size.slice(j-4,j+2);
      last.forEach((v,i)=>{
        const h=151*v/leaves,x=36+i*61;
        image+=rect(x-18,201-h,36,h,i===5?berry:purple)+tag(x,193-h,fmt(v),11)+tag(x,224,j-5+i,13);
      });
      put("treeLegend","The tree no longer fits here. Bar height gives the leaf count at each of the last six steps. Read step numbers below.");
    }
    draw("treeArt",j+" paid steps, "+leaves+" terminal leaves.",image);
    put("leafRead",j+(j===1?" step":" steps")+" · "+fmt(leaves)+" leaves");
    put("ratioRead",fmt(leaves)+" / "+fmt(previous)+" ≈ "+q.toFixed(6)+(repeat?" · exact doubling":" · compare with φ ≈ 1.618034"));
    const target=s.targetLeaves, idx=size.findIndex(v=>v>=target);
    const base=repeat?2:(1+Math.sqrt(5))/2;
    put("inverseRead",`${repeat?"log₂":"logφ"}(${fmt(target)}) ≈ ${(Math.log(target)/Math.log(base)).toFixed(3)}. Exact cost: ${idx-1} steps. The last size below the target is ${fmt(size[idx-1])}. The next is ${fmt(size[idx])}.`);
    by("grow").disabled=j===20;
  }
  function grid(){
    const r=s.radius, w=(2*r+1)**2, cost=2*r*r, d=Math.floor(Math.sqrt(cost));
    const step=198/(2*r), cx=181,cy=119, dots=r<=18, spans=[];
    let a=0, picture=rect(cx-99,cy-99,198,198,"#f3effa",soft);
    for(let y=-r;y<=r;y++){
      const end=Math.floor(Math.sqrt(r*r-y*y)), row=2*end+1, y0=cy+y*step;
      a+=row;
      if(dots){
        const rr=Math.min(6,step*.24);
        for(let x=-r;x<=r;x++){
          const x0=cx+x*step;
          picture+=Math.abs(x)<=end?dot(x0,y0,rr,purple):
            rect(x0-rr,y0-rr,rr*2,rr*2,"white",berry);
        }
        if(r<=6) picture+=tag(315,y0+5,row,13);
      }else spans.push(`M${cx-step*end} ${y0}h${step*2*end}`);
    }
    if(!dots) picture+=`<path d="${spans.join("")}" stroke="#c8b8ec" stroke-width="${step*1.04}"/>`;
    picture+=dot(cx,cy,99,"none",purple)+line(cx,cy,cx+99,cy,ink,2)+line(cx,cy,cx+99,cy-99,berry,2.6)+
      dot(cx,cy,4,"white",ink)+dot(cx+99,cy-99,4,berry)+line(cx,231,cx+99,231,ink)+line(cx,226,cx,236,ink)+line(cx+99,226,cx+99,236,ink)+rect(218,222,26,19,"#f6f4fc")+tag(231,237,"R",15,ink);
    const result=`R = ${fmt(r)} · ${fmt(a)} of ${fmt(w)} tickets fit`;
    draw("gridArt",result+". Corner price "+cost+". Whole-step distance "+d+".",picture);
    put("gridRead",result);
    put("gridLegend",dots?"Dots fit the purse. Open squares cost too much. The diagonal ends at a corner.":
      "At this resolution each stroke joins the affordable tickets on one row. The count still uses every individual ticket.");
    put("areaRead",`4A/W = ${fmt(4*a)} / ${fmt(w)} ≈ ${(4*a/w).toFixed(5)}`);
    put("diagRead",`Corner price ${fmt(cost)}. D = ${fmt(d)}, so D/R = ${d}/${r} ≈ ${(d/r).toFixed(5)}`);
    const reach=Math.sqrt(r), rows=2*Math.floor(reach)+1;
    put("shareScale",`At R = ${fmt(r)}, divide the purse equally. With ${fmt(r)} shopper${r===1?"":"s"} a share reaches ${reach.toFixed(2)} steps (${rows} rows). With ${fmt(r*r)} it reaches one step (3 rows). In the list test the purse stays shared.`);
    put("countTest",`A²/(kR²) at R = ${fmt(r)} gives ${(a*a/r**3).toFixed(2)} for k = R and ${(a*a/r**4).toFixed(2)} for k = R².`);
  }
  const interval=q=>`[${(q/1e6).toFixed(6)}, ${((q+1)/1e6).toFixed(6)})`;
  function curve(changed,focus){
    const xx=i=>27+300*i/(birthCounts.length-1), yy=e=>210-(e-1)*96;
    let chart=line(24,21,24,218)+line(24,218,330,218);
    for(const e of changed?[Math.E,Math.E/2]:[Math.E]){
      chart+=line(25,yy(e),335,yy(e),ink,1,"4 3")+tag(341,yy(e)+4,e===Math.E?"e":"e/2",13,ink,"start");
    }
    for(const id of changed?[1,2]:[1]){
      const c=id===1?purple:berry;
      const series=birthCounts.map((row,i)=>[xx(i),yy(row[id][2]/1e6)]);
      chart+=`<polyline fill="none" stroke="${c}" stroke-width="${id===focus?2.6:1.1}" points="${series.map(pair=>pair.join(",")).join(" ")}"/>`;
      for(const [i,[x,y]] of series.entries()){
        if(birthCounts[i][0]===s.people && id===focus) chart+=dot(x,y,9,"white",c);
        chart+=id===1?dot(x,y,3.4,c):rect(x-3.5,y-3.5,7,7,c);
      }
    }
    birthCounts.forEach(([k],i)=>{ if([1,4,8,16,48,128].includes(k))chart+=tag(xx(i),237,k,12); });
    return chart+tag(25,14,"Normalized reading",12,ink,"start");
  }
  function shops(){
    const [k,plus,minus]=birthCounts.find(row=>row[0]===s.people);
    const [a,b,q]=plus, full=BigInt(a)**BigInt(k), shared=!s.individual;
    const shopRead=`${k} shopper${k>1?"s":""} · ${k*k} credits ${shared?"in all":"each"} · A = ${fmt(a)}`;
    let art="";
    if(k===2){
      const tickets=[0,1,1,1,1,2,2,2,2,4,4,4,4];
      tickets.forEach((v,i)=>{
        art+=tag(89+i*16,17,v,12)+tag(73,35+i*16,v,12);
        tickets.forEach((w,j)=>{art+=rect(82+i*16,23+j*16,14,14,(!shared||v+w<=4)?purple:"#e5dff1","none",1);});
      });
      put("marketKey","One row and one column per ticket, labelled by price. Every dark cell is an admitted ordered pair.");
    }else if(shared){
      art=curve(false,1);
      put("marketKey","The ring follows the selected group size. The dashed level marks e. Horizontal positions show selected sizes in order.");
    }else{
      art=rect(33,101,314,39,purple,"none",5)+tag(190,82,"All lists fit",18)+tag(190,126,"100%",19,"white")+tag(190,182,"E = k = "+k,18);
      put("marketKey","Each shopper has a full purse. Every list fits, so the affordable fraction is one.");
    }
    draw("marketArt",shopRead+". "+(shared?"Shared allowance.":"Every list fits."),art);
    put("shopRead",shopRead);
    put("shopExact",`B = ${shared?b:full}. All lists = ${full}.`);
    by("shareRead").innerHTML=shared?((k===2?"89 of 169 pairs fit. ":"")+"E = k × (B/A<sup>k</sup>)<sup>1/k</sup> lies in "+interval(q)+"."):"Every list fits. The fraction is 1 and the reading is "+k+".";
    const chosen=s.splitLaw?minus:plus, other=s.splitLaw?plus:minus;
    const rule=s.splitLaw?"|x² − y²|":"x² + y²";
    draw("lawArt",rule+" at "+k+" shoppers. "+interval(chosen[2]),curve(true,s.splitLaw?2:1));
    put("lawRead",rule+" · "+k+(k===1?" shopper · ":" shoppers · ")+fmt(chosen[0])+" tickets");
    put("lawCompare",`Selected E lies in ${interval(chosen[2])}. Switch the sign to get ${interval(other[2])}.`);
    put("lawExact",`Selected B = ${chosen[1]} of ${BigInt(chosen[0])**BigInt(k)}. Other B = ${other[1]} of ${BigInt(other[0])**BigInt(k)}.`);
  }
  function worlds(){
    const r=3n**BigInt(s.stage), k=r**4n, R=s.repair?r**6n:k, share=R/(r*r);
    const result=`r = ${fmt(r)} · k = ${fmt(k)} · R = ${fmt(R)}`;
    let obs=line(30,190,350,190)+line(30,120,350,120,ink,1,"4 4")+tag(18,124,"1",12);
    for(const [x,h,color,name] of [[111,3n,purple,"First world"],[265,r**3n,berry,"Second world"]]){
      const height=Math.min(148,70*Number(h)/Number(share));
      const label=h>=share?fmt(h/share):"1/"+fmt(share/h);
      obs+=rect(x-27,190-height,54,height,color)+tag(x,178-height,label,17,color)+tag(x,212,name,15)+tag(x,233,"h = "+fmt(h),12);
      if(height===148)obs+=tag(x,65,"↑",19,"white");
    }
    draw("worldArt",result+". Typical radius "+share+" with spacings 3 and "+r**3n+".",obs);
    put("worldRead",result);
    put("worldScale",`A typical radius is ${fmt(share)}. Row spacings are 3 and ${fmt(r**3n)}. The second spacing is ${s.repair?"1/"+fmt(r):fmt(r)} times this radius.`);
  }
  const mirrors={turnWay:"sense",lawPeople:"people",worldStep:"stage",widen:"repair"};
  const figures=[chips,turns,trees,grid,shops,worlds];
  function render(state){
    s=state;
    for(const [id,key] of Object.entries(mirrors)){
      if(by(id).type==="checkbox")by(id).checked=s[key];else by(id).value=s[key];
    }
    scenes.forEach((node,i)=>{
      node.classList.toggle("chosen",s.scene===i);
      tabs[i].setAttribute("aria-pressed",String(s.scene===i));
    });
    by("previousScene").disabled=s.scene===0;
    put("nextScene",s.scene===scenes.length-1?"Back to first stop ↻":"Next →");
    for(const fn of figures) fn();
  }
  function bind(change,preview){
    function go(i,values={}){
      change({...values,scene:i});
      if(by("birth-title").getBoundingClientRect().top<0)
        by("birth-title").scrollIntoView({block:"start"});
      tabs[i].focus({preventScroll:true});
    }
    tabs.forEach((t,i)=>t.onclick=()=>go(i));
    by("nextScene").onclick=()=>go((s.scene+1)%scenes.length);
    by("previousScene").onclick=()=>go(Math.max(0,s.scene-1));
    by("startOver").onclick=()=>go(0,{...init,sense:1,stage:2,repair:false});
    by("pairUp").onclick=()=>change({matched:!s.matched});
    by("extra").onclick=()=>change({extraPair:!s.extraPair});
    by("advance").onclick=()=>change({turns:(s.turns+1)%5});
    by("rewind").onclick=()=>change({turns:Math.max(0,s.turns-1)});
    by("grow").onclick=()=>change({generation:Math.min(20,s.generation+1)});
    document.querySelectorAll("[data-radius]").forEach(b=>b.onclick=()=>change({radius:Number(b.dataset.radius)}));
    for(const id of ["lawPeople","people"]){
      for(const [k] of birthCounts)by(id).add(new Option(k,k));
    }
    for(const el of by("birth").querySelectorAll("input,select")){
      const id=mirrors[el.id]||el.id;
      const read=()=>({[id]:el.type==="checkbox"?el.checked:Number(el.value)});
      if(el.type==="range")el.oninput=()=>preview(read());
      el.onchange=()=>change(read());
    }
  }
  return {init,bind,render};
}

