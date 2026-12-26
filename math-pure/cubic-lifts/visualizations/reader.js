"use strict";
// Only the observation step sees a supplied lift. Store the exact reply in
// history, so back and forward work even for a randomly drawn exercise.
(() => {
  const Q = id => document.getElementById(id);
  const put = (id,t) => { Q(id).textContent=t; };
  const show = (id,on) => { Q(id).hidden=!on; };
  const count = n => n.toLocaleString("en-US");
  const el = (tag,text="",name="") => {
    const node=document.createElement(tag);
    node.textContent=text;
    if(name) node.className=name;
    return node;
  };
  const say = (id,txt,style="note") => { put(id,txt); Q(id).className=style; };
  const fieldIds={p:"prime",e:"depth",a:"coeffA",b:"coeffB",m:"slope"};
  const presets={
    first:[41,2,1,1,"auto",1,1], second:[41,2,1,1,"auto",42,83],
    last:[5,2,1,1,1,11,16], odd:[5,3,1,1,1,31,61],
    broken:[5,2,1,1,1,"3=5 11=5 12=5"], blocked:[37,2,0,9,"auto"],
    sharp:[43,2,20,40,"auto",63,169]
  };
  function trial(name="first",spec=null) {
    const [p,e,a,b,m]=presets[name]||[];
    return {name,spec:spec||{p,e,a,b,m},stage:0,prediction:"",heightGuess:"",
      terms:null,edit:null,error:"",compare:false,dirty:false};
  }
  function start() {
    return {type:"cubicRuler",guess:null,landing:21,lab:trial(),zero:"1",line:"1",
      direction:"1",field:"43",turn:0,sample:20,tip:[5,0,""]};
  }
  let s=start();
  const cover=Q("counterView").innerHTML;
  const digits=[1,6,11,16,21];
  function renderCover() {
    const seen=s.guess!==null;
    document.documentElement.classList.toggle("covered",!seen);
    Q("counterView").innerHTML=cover;
    const panel=Q("counterView").querySelector("svg");
    Q("move").disabled=!seen;
    const next=s.landing===21?11:21;
    put("move","Move the five to "+next);
    Array.from(Q("guesses").children).forEach((b,i)=>{
      b.setAttribute("aria-pressed",s.guess===digits[i]);
      b.disabled=seen;
    });
    if(!seen) { put("answer","Choose a label to reveal the counts."); return; }
    const ref=s.landing===21?6:1;
    const rows=digits.map(x=>x===s.landing?6:1);
    const clue=rows.slice(0,4).map(x=>x-ref);
    panel.setAttribute("aria-label","Counts "+rows.join(", ")+". Comparisons "+clue.join(", ")+".");
    panel.querySelector("title").textContent="Group on line "+s.landing;
    panel.querySelector("desc").textContent=panel.getAttribute("aria-label");
    const labels=panel.querySelectorAll("text");
    labels[0].textContent=panel.querySelector("title").textContent;
    clue.forEach((v,i)=>{labels[2+2*i].textContent=String(v).replace("-","−");});
    for(let j=1;j<=5;j++) {
      const dot=panel.querySelector("circle").cloneNode(false);
      dot.setAttribute("cx",31+90*digits.indexOf(s.landing)+19*(j%3));
      dot.setAttribute("cy",94+21*Math.floor(j/3));
      dot.setAttribute("fill","none");
      dot.setAttribute("stroke","#a8dcff");
      dot.setAttribute("stroke-width","2");
      panel.append(dot);
    }
    put("answer",(s.landing===21?(s.guess===21?"Right. ":"You chose "+s.guess+". Only 21 makes every comparison negative. "):
      "Now the reference has just one point. ")+"Counts "+rows.join(", ")+". No empty line.");
  }
  function makeTable(id,title,headers,rows) {
    const box=el("div","","table"), table=el("table");
    box.tabIndex=0; box.setAttribute("role","region"); box.setAttribute("aria-label",title);
    const head=table.createTHead().insertRow();
    table.createCaption().textContent=title;
    for(const t of headers) head.append(el("th",t));
    const body=table.createTBody();
    for(const row of rows) {
      const r=body.insertRow();
      for(const x of row) r.append(el("td",x));
    }
    box.append(table); Q(id).append(box);
  }
  function grid(D,marked) {
    const {p,plan}=D, step=350/(p-1);
    const X=x=>38+x*step, Y=y=>364-y*step;
    const r=Math.max(1.22,Math.min(6,step*.32));
    const line=(x,y,a,b)=>'<path d="M'+x+' '+y+'L'+a+' '+b+'" stroke="#d0d9dc"/>';
    const circle=({x,y},radius,style)=>'<circle cx="'+X(x)+'" cy="'+Y(y)+'" r="'+radius+'" '+style+'/>';
    const tick=(x,y,n)=>'<text x="'+x+'" y="'+y+'">'+n+'</text>';
    const ticks=Cubic.range(5).map(i=>Math.round(i*(p-1)/4));
    let drawing='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 410 404" role="img" aria-label="'+
      plan.points.length+' dots modulo '+p+'. '+(marked?"Contact coordinates in the table.":"No contacts marked yet.")+
      '"><g text-anchor="middle" font-family="system-ui" font-size="15" fill="#314758">';
    for(const i of ticks)
      drawing+=line(X(i),14,X(i),364)+line(38,Y(i),388,Y(i))+tick(X(i),389,i)+tick(15,Y(i)+5,i);
    drawing+=tick(405,367,"x")+tick(32,11,"y");
    for(const P of plan.points) drawing+=circle(P,r,'fill="#243844"');
    if(marked) for(const P of D.contacts) {
      if(!P.bend) drawing+='<path d="M'+X(P.x)+' '+(Y(P.y)-9)+'l8 15h-16Z" fill="none" stroke="#814978" stroke-width="2.5"/>';
      else if(D.pair.includes(P)) drawing+=circle(P,r+5,'fill="none" stroke="#245898" stroke-width="3"');
    }
    Q("grid").innerHTML=drawing+"</g></svg>";
  }
  const parameters = D => "p = "+D.p+" · q = "+count(D.q)+" · (a, b) = ("+D.a+", "+D.b+")";
  function reduction(D,l) {
    const {p,m,plan,contacts,pair}=D, known=l.stage>0;
    put("chosen",parameters(D));
    put("smallClue",plan.points.length+" dots. "+(D.auto?
      "Scan x in increasing order. Ignore y = 0, flexes and slope zero. Keep the first repeated slope, choosing the smaller residue if two repeat together.":
      "Test the requested slope M = "+m+" including its higher digits. A flex can supply information, but this decoder needs two ordinary points."));
    grid(D,known);
    put("chosenRows",""); put("markList","");
    Q("prediction").setCustomValidity("");
    Q("prediction").value=l.prediction;
    if(!known) return;
    const guess=l.prediction.trim();
    if(m===null) {
      Q("chosenRows").append(el("p","No nonzero slope with two ordinary abscissae. This scan alone leaves the other directions undecided.","reject"));
    } else {
      const msg=guess===""?"":(Cubic.mod(Number(guess),p)===m%p?"Your prediction agrees modulo "+p+". ":"Your prediction was "+guess+". ");
      Q("chosenRows").append(el("p",msg+"M = "+m+", m = "+m%p+". "+
        (pair.length===2?"Use x = "+pair[0].x+" and "+pair[1].x+". Determinant "+(pair[0].x-pair[1].x)+" is nonzero modulo "+p+".":
        "Fewer than two ordinary abscissae. Try another slope or auto."),pair.length===2?"success":"reject"));
      makeTable("chosenRows","Contacts at the selected slope",["x","y","Base","3x − m²","Role"],
        contacts.map(P=>[P.x,P.y,P.base,P.bend,!P.bend?"Flex":pair.includes(P)?"Use":"Other"]));
    }
    const details=el("details");
    details.append(el("summary","Check the scan across all "+p+" slopes"));
    const list=el("div"); list.id="scanList";details.append(list);Q("markList").append(details);
    makeTable("scanList","Distinct x per slope. An asterisk marks a flex.",["Slope","All x","Ordinary pair"],
      plan.byM.map((row,i)=>[i,Array.from(new Set(row.map(P=>P.x+(P.bend?"":"*")))).join(", ")||"–",
        new Set(row.filter(P=>P.bend).map(P=>P.x)).size>=2?"Yes":"–"]));
  }
  function matrix(D,P,z) {
    const name="Base "+P.base+" · block "+z.base+" · height "+z.height;
    Q("readings").append(el("h3",name));
    const box=el("div","","table"), table=el("table","","matrix");
    box.tabIndex=0; box.setAttribute("role","region");box.setAttribute("aria-label",name);
    const row=(label,items)=>{
      const tr=table.insertRow();
      const h=el("th",label);h.scope="row";tr.append(h);
      items.forEach((n,j)=>tr.append(el("td",n,j===z.j?"hot":D.e%2 && z.row[j]===z.top?"tied":"")));
    };
    row("Slot",Cubic.range(D.p)); row("Line",z.row.map((_,j)=>z.base+D.h*j));
    row("Difference",z.row.map((x,j)=>j===D.p-1?"0 (ref.)":x));
    row("Odd?",z.row.map(x=>x%2?"Yes":"–"));
    box.append(table); Q("readings").append(box);
    const method=D.e%2?"The sum "+z.total+" divided by "+D.p+" gives "+(z.total/D.p)+". Take the unique mean.":
      "Take the unique maximum "+z.top+".";
    Q("readings").append(el("p",method+" Slot "+z.j+" gives "+z.base+" + "+z.j+" × "+D.h+" = "+z.height+
      ". The odd comparisons give binary label "+z.word.toString(2).padStart(Cubic.width(D.p)+Cubic.width(D.h/D.p),"0")+" ("+z.word+")."));
    const cell=table.querySelector(".hot");
    if(cell) box.scrollLeft=Math.max(0,cell.offsetLeft-table.rows[0].cells[0].offsetLeft-box.clientWidth*.55);
  }
  function getRecord(D,l) {
    const w=Cubic.sparse(D,l.terms);
    if(l.edit!==null) w[l.edit]++;
    return w;
  }
  function recovery(D,l) {
    const active=D && l.stage>=1 && D.pair.length===2;
    const got=active && l.terms!==null;
    show("source",active);
    show("exercise",active && l.name!=="free");
    Q("copy").disabled=!got;
    put("needPair",active?"":l.stage<1?"First find the contacts in step 2.":"The current choice does not give this decoder two rows.");
    put("needRead",got?"Read both heights in step 3.":"Waiting for a record in step 3.");
    put("acquisitionError",l.error);show("recordBox",got);
    show("trialBox",false);
    for(const id of ["readings","heightStatus","equations","checked","record","recordTitle","clue"]) put(id,"");
    Q("heightGuess").setCustomValidity("");
    Q("heightGuess").value=l.heightGuess;
    if(!got) return null;
    const w=getRecord(D,l), terms=Cubic.entries(w);
    const {p,q,a,b,e,m,pair}=D;
    put("recordTitle",parameters(D)+" · M = "+m+". "+terms.length+" nonzero coefficients of "+count(w.length)+"."+
      (l.edit===null?"":" Changed exponent "+l.edit+"."));
    put("record",terms.join(" ")||"0 (all entries vanish)");
    show("tamper",l.edit===null);show("undoTamper",l.edit!==null);
    put("clue","Keep the bases "+pair.map(P=>P.base).join(" and ")+". The spacing is "+D.h+
      ". Append zero. Look for "+(e%2?"the mean. Are the largest entries tied?":"the maximum. Can the appended zero win?"));
    if(l.stage<3) return null;
    let result;
    try { result=Cubic.solve(D,w); }
    catch(err) {
      say("heightStatus","Rejected. "+err.message,"reject");
      put("needRead","The marked rows did not pass the height test.");
      return null;
    }
    const first=result.strips[0].height;
    const feedback=l.heightGuess.trim()===""?"":Number(l.heightGuess)===first?"You found the first height. ":"You predicted "+l.heightGuess+". ";
    say("heightStatus",feedback+"Heights "+result.strips.map(z=>z.height).join(" and ")+". The last slot carries the reference zero. Scroll each row to see its neighbours.");
    result.strips.forEach((z,j)=>matrix(D,pair[j],z));
    show("trialBox",true);put("needRead","");
    makeTable("equations","First digit · divide before reducing modulo "+p,["x","T","Mx + T","Quotient","Clue"],
      pair.map(({x},j)=>{
        const T=result.strips[j].height, Y=m*x+T;
        const numerator=BigInt(Y)**2n-BigInt(x**3+a*x+b);
        const val=numerator/BigInt(p), rhs=Cubic.mod(Number(val%BigInt(p)),p);
        return [x,T,Y,String(val),x+"u + v ≡ "+rhs];
      }));
    if(l.stage<4) return null;
    if(result.mismatch>=0) {
      say("checked","Rejected. The regenerated record first differs at exponent "+result.mismatch+". No lift is returned.","reject");
      return null;
    }
    Q("checked").className="";
    makeTable("checked","Residuals of the discriminant after division by the place",["Place","Residuals","Clues","u","v"],
      result.history.map(r=>[r.step,r.z.join(", "),r.rhs.join(", "),r.da,r.db]));
    Q("checked").append(el("p","(A, B) = ("+result.pair.join(", ")+")","result"),
      el("p","Verified all "+count(w.length)+" coefficients by counting the points again, including every zero.","success"));
    return result.pair;
  }
  function zeros() {
    Q("zeroChoice").value=s.zero;Q("line").value=s.line;
    const B=+s.zero, x=Number(s.line);
    put("zeroPlot","");
    if(s.line==="" || !Number.isInteger(x) || x<0 || x>=25) {
      say("zeroAnswer","Use a whole label between 0 and 24.","reject");return;
    }
    const profile=Cubic.profile(25,1,B,1,0);
    const row=Cubic.range(5).map(j=>x%5+5*j);
    const ys=Cubic.range(25).filter(y=>(y*y-x**3-x-B)%25===0);
    let drawing='<svg viewBox="0 0 320 110" role="img" aria-label="Counts '+row.map(i=>profile[i]).join(", ")+'">';
    row.forEach((i,j)=>{
      const w=10+61*j, height=profile[i]*26;
      drawing+='<rect x="'+w+'" y="'+(76-height)+'" width="49" height="'+height+
        '" fill="'+(x===i?"#244d88":"#8facc0")+'"/><g fill="#263947" font-size="15" text-anchor="middle">'+
        '<text x="'+(w+24)+'" y="'+(69-height)+'">'+profile[i]+'</text><text x="'+(w+24)+'" y="99">'+(x===i?"[ "+i+" ]":i)+'</text></g>';
    });
    Q("zeroPlot").innerHTML=drawing+"</svg>";
    say("zeroAnswer","On line "+x+(ys.length?" we find y = "+ys.join(" and ")+".":" there is no point.")+
      " Counts "+row.map(i=>profile[i]).join(", ")+". "+Cubic.entries(Cubic.basis(profile,5)).length+" nonzero coefficients in the entire sum.");
  }
  function compare(D,answer) {
    Q("compareX").disabled=!answer;
    put("compareResult","");
    if(!D) {put("horizontal","Complete step 2 for the horizontal comparison.");return;}
    const {q,p,plan,h}=D;
    const roots=plan.roots;
    const survivors=roots.length===0?h*h:roots.length===1?h:1;
    put("horizontal",parameters(D)+". Roots "+(roots.join(", ")||"none")+". "+
      count(survivors)+" possible "+(survivors===1?"lift.":"lifts.")+(answer?"":" Verify a lift in step 4 to compare."));
    if(!answer||!s.lab.compare) return;
    const [A,B]=answer, other=(A+h)%q;
    const one=Cubic.profile(q,A,B,1,0),two=Cubic.profile(q,other,B,1,0);
    const index=one.findIndex((v,i)=>v!==two[i]);
    say("compareResult","Change A from "+A+" to "+other+", keeping B = "+B+". "+
      (index<0?"All "+count(q)+" x counts agree.":"First change at x = "+index+", from "+one[index]+" to "+two[index]+"."));
  }
  const chart=Cubic.geometry(37,0,9);
  function obstruction() {
    const raw=+s.direction;
    Q("directions").value=s.direction;
    const [u,v]=raw<1369?[-raw,1]:[1,37*(raw-1369)];
    const r=raw<1369?chart.byM[raw%37][0]?.x:undefined;
    const B=Cubic.mod(9-37*(r??0),1369);
    const P=Cubic.profile(1369,0,9,u,v),R=Cubic.profile(1369,37,B,u,v);
    const changes=P.reduce((n,x,i)=>n+(x!==R[i]),0);
    say("collision",(r===undefined?"No contact. Set r = 0.":"The contact has x = "+r+".")+
      " Compare (0, 9) with (37, "+B+"). Out of 1,369 positions, "+changes+" counts differ.",changes?"reject":"success");
    put("lists","(0, 9)\n"+P.join(" ")+"\n\n(37, "+B+")\n"+R.join(" "));
    const slope=r===8?3:1;
    const U=Cubic.profile(1369,0,9,-slope,1),V=Cubic.profile(1369,37,B,-slope,1);
    const j=U.findIndex((t,i)=>V[i]!==t);
    put("crosscheck","Hold both lifts fixed. At slope "+slope+", line "+j+" has "+U[j]+" and "+V[j]+" points respectively. The tie breaks.");
  }
  function census(D,l) {
    const p=+s.field,t=density[p], c=coverage[p];
    Q("fieldChoice").value=s.field;
    const n=p*(p-1);
    put("fieldCounts","Among "+count(n)+" smooth pairs the minimum is "+t.minimum+
      " successful slopes. "+count(t.attained)+" pairs attain it. "+count(t.failures)+" pairs have none. "+
      (c?count(c.orbits)+" orbits. The proof uses "+count(c.slots)+" slots with "+count(c.triples)+" triples.":
      "This field is below the proved uniform range."));
    put("useful",!D || l.stage===0?"Find contacts in step 2 to see the count.":
      parameters(D)+". "+D.plan.useful.length+" nonzero slopes with two ordinary abscissae. "+
      (D.plan.useful.join(", ")||"None.")+" When a nonzero slope has a flex and another contact abscissa, the ordinary contacts supply a pair.");
    put("budget",D?parameters(D)+". Full input length "+count(D.q-D.h)+
      ". Two strips of "+count(D.h)+" positions. With a selected pair, two labels use "+
      2*(Cubic.width(D.h/D.p)+Cubic.width(D.p))+" bits. The counting lower bound is "+
      Cubic.width(D.h*D.h)+" bits. A shortened answer does not certify an untrusted record.":"Choose a valid reduction in step 2.");
  }
  function rotate() {
    const a=(350+41*s.turn)%1681,b=(158+41*s.turn)%1681;
    const magnitude=82*Math.abs(Math.cos(Math.PI*(a-b)/1681));
    put("turned","Shift "+s.turn+" of 41. Heights "+a+" and "+b+
      ". Difference "+Cubic.mod(a-b,1681)+" modulo 1,681. Length ≈ "+magnitude.toFixed(6)+
      ". All 41 shifts have distinct exact answers.");
  }
  function segment() {
    // Display decimal distances only. The tie test compares the exact
    // segment parameter with 1/2, independently of displayed rounding.
    const n=s.sample, x=40+n*4;
    const delta=164*Math.sin(Math.PI/41)*Math.sin(15*Math.PI/3362);
    Q("sample").value=n;
    Q("segment").innerHTML='<svg viewBox="0 0 480 97" role="img" aria-label="Sample at '+n+
      ' percent of the shortest segment."><g font-size="16" text-anchor="middle" fill="#192b36">'+
      '<path d="M40 55H440" fill="none" stroke="#617788" stroke-width="2"/>'+
      '<path d="M240 34V76" stroke="#617788" stroke-dasharray="4 4"/>'+
      '<circle cx="40" cy="55" r="7" fill="#244d88"/><rect x="433" y="48" width="14" height="14" fill="#71426e"/>'+
      '<text x="40" y="88">First</text><text x="440" y="88">Second</text>'+
      '<path d="M'+x+' 29v16l-5 -6m5 6l5 -6" stroke="#17605e" stroke-width="3" fill="none"/>'+
      '<text x="'+x+'" y="21">'+n+'%</text></g></svg>';
    say("distances","Distance from first ≈ "+(delta*n/100).toFixed(6)+
      ". From second ≈ "+(delta*(100-n)/100).toFixed(6)+". "+
      (n===50?"Tie at half the minimum distance. Neither distance is strictly smaller.":
       (n<50?"First":"Second")+" reply is uniquely within the strict half-distance radius."));
  }
  function ruler() {
    const [x,y,prediction]=s.tip;
    Q("tipX").value=x;Q("tipY").value=y;
    show("tipResults",!!prediction);
    if(!prediction) {
      put("tipStatus","Make a prediction to see the closest mark on each of the two rows.");
      return;
    }
    const angle=n=>2*Math.PI*n/1681;
    const axes=Cubic.range(41).map(i=>{
      const a=angle(254+41*i),u=Math.cos(a),v=Math.sin(a);
      return {i,u,v,P:41*(x*u+y*v)};
    });
    const high=axes.reduce((a,b)=>a.P>=b.P?a:b);
    const low=axes.reduce((a,b)=>a.P<=b.P?a:b);
    function closest(row,side) {
      const {i,u,v,P}=row;
      return Cubic.range(41).map(j=>{
        const L=82*Math.cos(angle(96+41*j)),a=L*u,b=L*v;
        return {i,j,P,L,a,b,d:Math.hypot(a-x,b-y),side};
      }).reduce((a,b)=>a.d<=b.d?a:b);
    }
    const max=closest(high,"max"),min=closest(low,"min"),win=min.d<max.d?min:max;
    const close=max.d.toFixed(6)===min.d.toFixed(6);
    const tip="Tip ("+x+", "+y+"). ";
    put("tipStatus",tip+(close?"Rows indistinguishable at displayed precision.":
       (win.side===prediction?"Prediction confirmed. ":"Prediction overturned. ")+
       (win.side==="max"?"Largest":"Smallest")+" projection wins.")+" 41 projections and 82 distances.");
    const scale=100/Math.max(.01,min.d,max.d);
    const X=r=>150+scale*(r.a-x),Y=r=>125-scale*(r.b-y);
    Q("tipPicture").innerHTML='<svg viewBox="0 0 300 260" role="img" aria-label="Distances from the tip to the two marks. Values follow.">'+
      '<path d="M15 125H285M150 10V240" stroke="#c5ced3"/>'+
      '<path d="M150 125L'+X(max)+' '+Y(max)+'" stroke="#244d88" stroke-width="2"/>'+
      '<path d="M150 125L'+X(min)+' '+Y(min)+'" stroke="#71426e" stroke-width="2" stroke-dasharray="4 3"/>'+
      '<circle cx="'+X(max)+'" cy="'+Y(max)+'" r="6" stroke="#244d88" stroke-width="2" fill="white"/>'+
      '<rect x="'+(X(min)-4)+'" y="'+(Y(min)-4)+'" width="8" height="8" fill="#71426e"/>'+
      '<circle cx="150" cy="125" r="3" fill="#17605e"/>'+
      '<g font-size="11" fill="#192b36"><text x="263" y="117">Real</text><text x="158" y="14">Imag.</text>'+
      '<text x="150" y="254" text-anchor="middle">Farther mark ≈ '+Math.max(min.d,max.d).toFixed(4)+' units from tip</text></g></svg>';
    const f=n=>n.toFixed(6);
    put("tipTable","");
    makeTable("tipTable","Rounded comparison",["Row","i","Score","j","Length","Position","Distance"],
      [max,min].map(r=>[r.side==="max"?"Max ○":"Min ■",r.i,f(r.P),r.j,f(r.L),
        "("+f(r.a)+", "+f(r.b)+")",f(r.d)]));
    const {i,j}=win, a=Cubic.mod(350+41*(i+j),1681),b=Cubic.mod(158+41*(i-j),1681);
    // At depth two the reduced abscissae are enough for the two rows.
    const rhs=(u,h)=>Cubic.mod(((13*u+h)**2-u**3-u-1)/41,41);
    const digit=Cubic.mod(14*(rhs(6,b)-rhs(3,a)),41);
    const other=Cubic.mod(rhs(3,a)-3*digit,41);
    put("tipResult",(close?"One displayed choice":"Winning mark")+" at i = "+i+", j = "+j+
      ". Heights from 350 + 41(i + j) and 158 + 41(i − j) modulo 1,681 give ("+a+", "+b+
      "). Coefficients ("+(1+41*digit)+", "+(1+41*other)+"). "+
      (win.d<.5*164*Math.sin(Math.PI/41)*Math.sin(15*Math.PI/3362)?
        "Rounded distance below the half-gap.":"Rounded distance at or above the half-gap.")+
      " No numerical certification.");
  }
  function design() {
    return s.lab.dirty?null:Cubic.design(s.lab.spec);
  }
  function renderLab() {
    const l=s.lab;
    for(const [k,id] of Object.entries(fieldIds)) Q(id).value=l.spec[k];
    for(const b of Q("presets").children) b.setAttribute("aria-pressed",b.dataset.preset===l.name);
    let D=null;
    try {
      D=design();
      say("designStatus",D?parameters(D)+". Smooth reduction.":"Values changed. Test this reduction before requesting a record.");
    } catch(err) { say("designStatus",err.message,"reject"); }
    show("choice",!!D);
    if(D) reduction(D,l);
    else for(const id of ["chosenRows","grid","markList","smallClue","chosen"]) put(id,"");
    const answer=recovery(D,l);
    compare(D,answer);census(D,l);
  }
  function render() {
    renderCover();renderLab();zeros();obstruction();rotate();segment();ruler();
  }
  function clearInputs() {
    for(const id of ["liftA","liftB","custom","heightGuess","prediction"]) {
      Q(id).value="";Q(id).setCustomValidity("");
    }
    for(const id of ["make","manual"]) Q(id).open=false;
  }
  function change(edit,paint=renderLab,replace=false) {
    edit(s.lab);
    paint();
    history[replace?"replaceState":"pushState"](s,"");
  }
  function submit(id,action) {
    Q(id).onsubmit=event=>{event.preventDefault();action();};
  }
  function openTrial(name) {
    clearInputs();change(()=>{s.lab=trial(name);});
  }
  function spec() {
    return Object.fromEntries(Object.entries(fieldIds).map(([k,id])=>[k,Q(id).value]));
  }
  function acquire(get) {
    const D=design();
    change(l=>{
      l.edit=null;l.error="";l.compare=false;l.heightGuess="";
      try {
        l.terms=Cubic.entries(get(D)).join(" ");l.stage=2;
        clearInputs();
      } catch(err) { l.terms=null;l.error=err.message;l.stage=1; }
    });
  }
  function pick(t) {
    change(l=>{l.edit=t;l.stage=2;l.heightGuess="";l.compare=false;});
  }
  function guess(id,key,next) {
    const input=Q(id);
    input.setCustomValidity("");
    if(input.value.trim()) {
      try { Cubic.integer(input.value,"your prediction"); }
      catch(e) {input.setCustomValidity(e.message);input.reportValidity();return;}
    }
    change(l=>{l[key]=input.value;l.stage=Math.max(l.stage,next);});
  }
  function wire() {
    Array.from(Q("guesses").children).forEach((b,i)=>{ b.onclick=()=>{
      change(()=>{s.guess=digits[i];},renderCover); Q("move").focus({preventScroll:true});
    }; });
    Q("move").onclick=()=>change(()=>{s.landing=s.landing===21?11:21;},renderCover);
    Q("again").onclick=()=>change(()=>{s.guess=null;s.landing=21;},renderCover);
    for(const b of Q("presets").children) b.onclick=()=>openTrial(b.dataset.preset);
    Q("restore").onclick=()=>openTrial("first");
    Q("design").oninput=()=>{
      const replacing=s.lab.dirty;
      clearInputs();
      change(()=>{s.lab=trial("free",spec());s.lab.dirty=true;},renderLab,replacing);
    };
    submit("design",()=>{clearInputs();change(()=>{s.lab=trial("free",spec());});});
    for(const name of ["prediction","heightGuess"]) Q(name).oninput=()=>Q(name).setCustomValidity("");
    submit("predict",()=>guess("prediction","prediction",1));
    Q("exercise").onclick=()=>acquire(D=>{
      const [A,B]=presets[s.lab.name].slice(5);
      return B===undefined?Cubic.sparse(D,A):Cubic.observe(D,A,B);
    });
    Q("random").onclick=()=>acquire(D=>{
      const extra=()=>D.p*Math.floor(Math.random()*D.h);
      return Cubic.observe(D,D.a+extra(),D.b+extra());
    });
    submit("makeForm",()=>acquire(D=>Cubic.observe(D,Cubic.integer(Q("liftA").value,"A"),Cubic.integer(Q("liftB").value,"B"))));
    submit("manualForm",()=>acquire(D=>Cubic.sparse(D,Q("custom").value)));
    Q("copy").onclick=()=>{Q("custom").value=Cubic.entries(getRecord(design(),s.lab)).join(" ");Q("custom").focus();};
    Q("tamper").onclick=()=>{
      const D=design(), w=getRecord(D,s.lab);
      pick(w.findIndex((_,i)=>D.pair.every(P=>P.base!==i%D.p)));
      Q("undoTamper").focus({preventScroll:true});
    };
    Q("undoTamper").onclick=()=>{pick(null);Q("tamper").focus({preventScroll:true});};
    submit("locate",()=>guess("heightGuess","heightGuess",3));
    Q("verify").onclick=()=>change(l=>{l.stage=4;});
    Q("zeroChoice").onchange=()=>change(()=>{s.zero=Q("zeroChoice").value;},zeros);
    Q("line").oninput=()=>change(()=>{s.line=Q("line").value;},zeros);
    Q("compareX").onclick=()=>change(l=>{l.compare=true;});
    Q("directions").onchange=()=>change(()=>{s.direction=Q("directions").value;},obstruction);
    Q("fieldChoice").onchange=()=>change(()=>{s.field=Q("fieldChoice").value;});
    Q("sample").oninput=()=>change(()=>{s.sample=+Q("sample").value;},segment,true);
    const setTip=(x,y,prediction="")=>change(()=>{s.tip=[x,y,prediction];},ruler);
    Q("tipForm").oninput=()=>{
      show("tipResults",false);
      put("tipStatus","Sample changed. Choose a projection to compare.");
    };
    Q("tipForm").onsubmit=event=>{
      event.preventDefault();
      setTip(+Q("tipX").value,+Q("tipY").value,event.submitter?.value||"max");
    };
    Q("tipReset").onclick=()=>setTip(5,0);
    Q("tipTen").onclick=()=>setTip(10,0);
    Q("tipNear").onclick=()=>setTip(-2.20,-13.47);
    Q("half").onclick=()=>change(()=>{s.sample=50;},segment);
    Q("inside").onclick=()=>change(()=>{s.sample=Math.max(0,s.sample-1);},segment);
    Q("rotate").onclick=()=>change(()=>{s.turn=(s.turn+1)%41;},rotate);
    document.querySelector(".reset").onclick=()=>{
      clearInputs();document.querySelectorAll("details").forEach(t=>{t.open=false;});
      change(()=>{s=start();},render);
      Q("question").focus({preventScroll:true});
      Q("question").scrollIntoView();
      history.replaceState(s,"","#question");
    };
    window.addEventListener("popstate",event=>{
      if(event.state?.type==="cubicRuler") {
        s=event.state;clearInputs();render();
      } else history.replaceState(s,"");
    });
  }
  try {
    for(const p of Object.keys(density)) Q("fieldChoice").add(new Option(p,p));
    for(let m=0;m<1369;m++)
      Q("directions").add(new Option("y − "+m+"x  (slope "+m%37+" mod 37)",m));
    for(let j=0;j<37;j++)
      Q("directions").add(new Option(j?"x + "+37*j+"y":"x",1369+j));
    if(history.state?.type==="cubicRuler") s=history.state;
    render();wire();history.replaceState(s,"");
    document.documentElement.classList.add("ready");
  } catch(error) {
    put("offline","Interactive exercises could not start. The paper route below includes the starting data and checks.");
    document.documentElement.classList.remove("ready");
  }
})();
