"use strict";
(() => {
  const $=id=>document.getElementById(id), all=q=>[...document.querySelectorAll(q)];
  const S=window.SODesk;
  if(!S || typeof S.caps!=="function" || typeof S.sides!=="function" || typeof S.plan!=="function") return;
  const value=id=>$(id).value, num=id=>/^-?[0-9]+$/.test(value(id)) ? Number(value(id)) : NaN, checked=id=>$(id).checked;
  const amount=(n,unit)=>n+" "+unit+(n===1?"":"s");
  const put=(id,html)=>{$(id).innerHTML=html;};
  const clear=(...ids)=>ids.forEach(id=>$(id).replaceChildren());
  const truth=a=>a ? '<strong class="yes">yes</strong>' : '<strong class="no">no</strong>';
  const status=(message,ok=true)=>'<p class="status'+(ok ? '' : ' no')+'">'+message+'</p>';
  const note=msg=>'<p class="hint">'+msg+'</p>';
  const word=s=>s ? '<code>'+s+'</code>' : '<em>empty</em>';
  const code=s=>'<code>'+s+'</code>';
  const showError=(id,e)=>{
    if(!(e instanceof RangeError)) throw e;
    const p=document.createElement("p");
    p.className="error";
    p.textContent=e.message;
    $(id).replaceChildren(p);
  };
  const table=(cols,rows,caption="",tight=false)=>'<table'+(tight?' class="tight"':'')+'>'+
    (caption?"<caption>"+caption+"</caption>":"")+"<thead><tr>"+
    cols.map(t=>'<th scope="col">'+t+'</th>').join("")+"</tr></thead><tbody>"+
    rows.map(row=>'<tr><th scope="row">'+row[0]+"</th>"+row.slice(1).map(x=>"<td>"+x+"</td>").join("")+"</tr>").join("")+"</tbody></table>";
  const cards=s=>'<span class="cards">'+[...s].map(a=>'<span class="card '+a.toLowerCase()+'">'+a+'</span>').join("")+'</span>';
  const st={lamp:{reveal:false},count:{},witness:{},ground:{},wheel:{},handle:{stage:0},hold:{side:"both"},bag:{},pattern:{},extra:{}};
  function lamp(){
    const open=st.lamp.reveal;
    $("reveal").setAttribute("aria-pressed",String(open));
    $("reveal").textContent=open ? "Cover the second look" : "Show the second look";
    try {
      const a=S.compare(value("hand1"),value("hand2"),value("adjoin"),value("lamp"));
      const light=x=>x.on ? '<span class="lamp on">● on</span>' : '<span class="lamp">○ off</span>';
      const detail=x=>cards(x.s)+(x.s!==x.form ? " → "+word(x.form) : "")+" "+light(x);
      const hand=(name,x,y)=>'<div class="hand"><div class="caption">'+name+
        '</div><p>'+detail(x)+'</p>'+(open ? '<p>After adding '+word(a.z)+'</p><p>'+detail(y)+'</p>' : '')+'</div>';
      const tie=a.left.on===a.right.on, stays=a.afterL.on===a.afterR.on;
      const before=tie ? "The first readings agree." : "The first look already separates the hands.";
      const after=stays ? "The second readings agree." : "The second readings differ.";
      let why="";
      if(open) {
        if(a.left.form===a.right.form) why="The two hands reduce to the same object. Every legal addition preserves that equality.";
        else if(!stays) why="The lamp distinguishes the hands after this addition. No legal trade can identify them.";
        else why="The remainders still differ. This reading alone cannot show that.";
      }
      put("lamps",'<div class="pair">'+hand("I",a.left,a.afterL)+hand("II",a.right,a.afterR)+'</div>'+
        '<p class="difference">'+before+(open ? " "+after : "")+'</p>'+
        '<p class="tiny">'+(open ? why : "Predict the second readings. The lamp setting stays fixed.")+'</p>');
      $("reveal").disabled=false;
    } catch(e){showError("lamps",e);$("reveal").disabled=true;}
  }
  function count(){
    try{
      const a=num("n1"),b=num("n2"),x=S.repeat(a,b,value("copies"));
      const dots=(n,alt=false)=>'<span class="dots'+(alt?" alt":"")+'">'+"<i></i>".repeat(n)+'</span>';
      const row=(label,drawing,answer)=>'<p><strong>'+label+'</strong></p><div class="dotline" aria-hidden="true">'+drawing+
        '</div><p>'+answer.n+' written → '+answer.kept+' left.</p>';
      put("countsOut",row("Join "+a+" and "+b,dots(a)+dots(b,true),x[2])+
        row("Put "+b+" in each of "+amount(a,"place"),Array.from({length:a},(_,i)=>dots(b,i%2)).join(""),x[3])+
        status(x[2].kept===x[3].kept?"Same object after the trades.":"Different objects.")+
        note("Colour and gaps separate groups. Every dot represents the same kind of piece."));
    }catch(e){showError("countsOut",e);}
  }
  function witness(){
    try{
      const r=S.repetition(value("coefficient"),num("copiesOfX"));
      const label=s=>s.length<=4?word(s):code(s[0]+" × "+s.length);
      const names=r.profile.flatMap((yes,i)=>yes?[i+1]:[]);
      const reduced='<p>Reduced D · '+word(r.form)+'. Surviving length · '+r.size+'.</p>';
      const named='<p>With A named, does A · A give A? '+truth(r.form==="A")+'. Its value is '+word(r.form)+'.</p>';
      const answers='<p>Successes through 12 · '+(names.length?names.join(", "):"none")+'.</p>';
      let data;
      if(!r.size) data=status("No witness. The product always gives C.",false);
      else if(!r.hit) data=status("No witness. "+r.h+" is not a multiple of "+r.size+".",false);
      else data='<p>Divide '+r.h+' by '+r.size+'. Try a run of length '+r.hit.length+' in each direction.</p>'+
        table(["X","D[X]","X · X","hX","Fits?"],r.tries.map(t=>
          [label(t.x),label(t.code),label(t.left),label(t.right),truth(t.ok)]),"The same X on both sides",true)+
        status("The unique reduced witness is "+r.hit+".")+
        note("Here hX means h joined copies of X. For long runs, the letter followed by × and a count gives the entire run.");
      put("witnessOut",reduced+data+answers+named);
    }catch(e){showError("witnessOut",e);}
  }
  function ground(){
    const list=S.ground(value("given"),value("query")), n=list.filter(r=>r.yes).length;
    const sign=!list.length ? "No lamp fits the report." : !n ? "Forced no." : n===list.length ? "Forced yes." : "Both answers occur.";
    const witness=bit=>{
      const r=list.find(x=>x.yes===bit);
      return [bit?"Yes":"No",bit?n:list.length-n,r?code(r.key.join("")):"—"];
    };
    put("model",status(sign,!!list.length)+table(["Answer","Rows","First witness"],[witness(true),witness(false)])+
      note("Order of boxes A, B, C, BB. The report keeps "+list.length+" of the 16 rows.")+
      (list.length?'<details><summary>See every surviving row</summary>'+
        table(["Bits","Answer"],list.map(x=>[code(x.key.join("")),truth(x.yes)]))+"</details>":""));
  }
  function wheel(){
    try{
      const l=value("wheel1"),r=value("wheel2"), three=l.includes("2")||r.includes("2");
      $("off4").disabled=three;
      if(three) $("off4").checked=false;
      if(l.includes("2")!==r.includes("2")) throw RangeError("For three marks, include a 2 on both rings.");
      const offsets=[1,2,4].filter(i=>checked("off"+i));
      function ring(tag,data){
        const pairs=data.hits, numbers=pairs.map(([a,b])=>"("+a+", "+b+")");
        const matched=new Set(pairs.flat());
        const row=entry=>[matched.has(entry.i) ? entry.i+" •" : entry.i,...entry.marks];
        return '<div>'+table(["Start",...offsets.map(x=>"+"+x)],data.rows.map(row),tag+" · "+data.word,true)+
          '<p>Pairs per column · '+data.alone.join(", ")+'</p>'+
          status('Together · '+pairs.length,pairs.length>0)+
          '<p>'+(pairs.length ? numbers.join(" ") : "No pair passes every selected column.")+'</p></div>';
      }
      put("rings",'<div class="split">'+ring("Left",S.wheel(l,offsets))+ring("Right",S.wheel(r,offsets))+'</div>'+
        note("A dot marks a starting slot used by at least one successful pair. Slots with the same row keep separate addresses."));
    }catch(e){showError("rings",e);}
  }
  function handle(){
    clear("adaptive","device");
    try{
      const box=S.device(...["step","centre1","centre2","centre3"].map(num));
      const mask=S.handles.map((_,i)=>+checked("pick"+i)).join("");
      const {selected,o,b,fits,ok}=S.selection(mask,box.replies);
      const replies=selected.map(i=>S.handles[i]+" "+box.replies[i]).join(" · ")||"No requests";
      const same=S.rival(mask);
      const explanation=ok ? "These positions decide every legal device. The current replies "+
        (fits?"match a triangle. The law holds.":"rule out both triangles. The law fails.") :
        "This list cannot decide every device. "+(fits?"The replies fit at least one triangle.":"These particular replies already rule out both triangles.");
      const rivals=same?'<details><summary>Check a pair this list misses</summary><p>Set d = 1 and v = 0. These are two actual devices for the selected positions. This counterexample may use a different hidden device from the current trial.</p>'+
        table(["u","w","Replies","Law"],same.map(a=>[a.u,a.w,code(a.key||"—"),truth(a.law)]))+'</details>':"";
      put("fixed",'<p>'+code(replies)+'</p>'+status(o+' outer · '+b+' middle',ok)+'<p>'+explanation+'</p>'+rivals+
        '<details><summary>Compare with the two possible triangles</summary>'+
        table(["Case","L+, L−","M+, M−","R+, R−"],S.lines.map((x,i)=>[i?"II":"I",...([0,2,4].map(j=>code(x[j]+" "+x[j+1])))]))+'</details>');
      const stage=st.handle.stage, second=box.second;
      const done=stage===2 || (stage===1 && second<0);
      $("feedback").disabled=false;
      $("feedback").textContent=done ? "Cover the replies" : !stage ? "Ask M+ first" : "Ask "+S.handles[second]+" next";
      let feedback="";
      if(stage){
        feedback="<p>M+ → "+code(box.first)+". "+(second<0 ? "Neither triangle can produce this." :
          "The "+(second===4?"right":"left")+" row is missing. Point at its plus handle and look for 101.")+"</p>";
        if(stage===2 && second>=0) feedback+="<p>"+S.handles[second]+" → "+code(box.replies[second])+".</p>";
        if(done) feedback+=status(box.accept ? "The law holds." : "The law fails.",box.accept);
      }
      put("adaptive",feedback);
      const run=S.scan(box);
      put("device",table(["Row","+","−"],[0,2,4].map(j=>[S.handles[j][0],box.ends[j],box.ends[j+1]]))+
        table(["Request","Name","Bits"],run.log.map(e=>[e.n,word(S.name(e.i)),code(e.reply)]),"Nonzero replies in the name search")+
        '<p>Stopped at request '+run.n+'. '+(run.accept ? "Each row has two hits." : "An odd reply settles it.")+'</p>');
    }catch(e){showError("fixed",e);$("feedback").disabled=true;$("feedback").textContent="Ask M+ first";}
  }
  function hold(){
    const side=st.hold.side;
    for(const node of all("[data-trial]")) node.hidden=side!=="both" && side!==node.dataset.trial;
    for(const node of all('[data-group="hold"] button')) node.setAttribute("aria-pressed",String(node.dataset.set===side));
    for(const node of all("[data-row]")) node.classList.toggle("match",side==="both" || node.dataset.row===(side==="left"?"b":"a"));
    $("holdText").textContent="The double line marks the unchanged pile. "+(side==="both"?
      "Each child has to separate CC from CCAA.":"The "+side+" test has to reject CCAA while accepting CC.");
  }
function displayBags(s,p){
    const same=s.x===s.y;
    const result=same ? "The two bags are equal at this active level." : p.f.ok ?
      (s.w ? "Yes. Add "+word(s.w)+" to both, then test for home." : "Yes. Test for home directly.") : "Different objects, no separating question at these bounds.";
    const first=["I",word(s.u),s.x,word(s.u+s.w),s.rx];
    const second=["II",word(s.v),s.y,word(s.v+s.w),s.ry];
    const steps=s.steps.length ? table(["Card","Packet","Rest","So far"],
      s.steps.map(e=>[word(e.a),word(e.packet),word(e.rest),word(e.w)]),"Return side I to home") : "<p>Side I is empty. No addition is needed.</p>";
    const firstTest=p.c===2 && p.m===2;
    put("return",'<p>Each bag holds '+p.c+' markers. The state is read by '+s.label+'. Home has value 0.</p>'+
      steps+table(["Bag","Side","State","New side","New state"],[first,second])+
      status(result,!same && p.f.ok)+
      '<p>Two indivisible piles on the original bags? I · '+truth(firstTest&&s.x===0)+
      ', II · '+truth(firstTest&&s.y===0)+'. '+(p.k<4||p.t<2?"This trial itself exceeds the chosen bounds.":"The trial fits the bounds.")+'</p>'+
      note("The two state columns are private checks for the designer. The question receives no such numbers."));
  }
  const sumNames=x=>x.join(" + ");
  function chart(b,p,kind) {
    if(!b.sum) return "";
    // Put the reservation first. The columns of this ledger measure occupied slots,
    // not the order of leaves in the first recovered tree.
    const weights=b.parts.map(S.slots), labels=b.parts.slice();
    if(b.p){weights.unshift(b.p); labels.unshift("R");}
    const limit=2**p.t, scale=704/Math.max(b.sum,limit), x=i=>16+scale*i;
    let i=0,bars="";
    const title=kind==="f"?"Home blocks":"Direction blocks";
    const tone=b.sum>limit?"#842f42":"#196e70";
    for(const [n,a] of weights.entries()){
      const w=a*scale, label=labels[n], special=label==="R";
      const dark=special?"#196e70":(label===3?"#71426e":"#244d88");
      const pale=special?"#e1f0e8":(label===3?"#f7edf3":"#e8f0fb");
      bars+='<g data-slots="'+a+'"><rect x="'+x(i)+'" y="43" width="'+w+'" height="50" fill="'+pale+'" stroke="'+dark+'" stroke-width="1.5"/>';
      if(w>=19)bars+='<text class="bar-text'+(w<40?' narrow':'')+'" x="'+x(i+a/2)+'" y="76" fill="'+dark+'" font-size="19" font-weight="600" text-anchor="middle">'+label+'</text>';
      for(let j=1;j<a;j++)bars+='<path d="M'+x(i+j)+' 86v7" stroke="'+dark+'"/>';
      bars+='</g>'; i+=a;
    }
    const desc=title+' · '+sumNames(weights)+' = '+b.sum+' slots. Limit '+limit+'.';
    const end=x(limit), position=end<275?"start":end>460?"end":"middle";
    return '<figure class="ledger" data-kind="'+kind+'"><svg viewBox="0 0 736 107" role="img" aria-label="'+desc+'">'+
      '<title>'+desc+'</title>'+bars+'<path data-limit="'+limit+'" d="M'+end+' 36v64" stroke="'+tone+'" stroke-width="3" stroke-dasharray="5 3"/>'+
      '<text class="limit-text" x="'+end+'" y="30" fill="'+tone+'" text-anchor="'+position+'" font-size="19">'+limit+' slots available</text></svg>'+
      '<figcaption>Each bar spans the slots of one block. '+(b.p?"R reserves the direction branch. ":"")+
      'Block order · '+labels.join(", ")+'. Slot charges · '+sumNames(weights)+' = '+b.sum+'. The dashed line marks '+limit+'.</figcaption></figure>';
  }
  function ledger(p,b,kind){
    if(!b.sum)return '<p>The least width is '+b.min+'. The budget allows '+amount(p.k,"place")+'. No list fits, even before checking depth.</p>';
    const diff=b.sum-2**p.t;
    const width=b.parts.map(a=>a+1);
    if(b.w) width.unshift(b.w);
    return '<p>'+(b.p?"After reserving "+b.w+" places, divide ":"Divide ")+amount(b.a,"marker")+' as '+code(sumNames(b.parts))+'. This list uses the fewest slots at the chosen width.</p><p>Places · '+sumNames(width)+' = '+b.used+
      ' of '+p.k+'. Slots · '+b.sum+' of '+2**p.t+'. '+(diff>0?'<strong class="no">'+diff+' over.</strong>':'<strong class="yes">Both fit.</strong>')+
      '</p>'+chart(b,p,kind);
  }
  function displayOrdinary(p,s){
    const r=p.root.trace[0];
    const text=s ? 'Packet menu '+code(s.menu)+' · sides '+word(s.u)+" and "+word(s.v)+'. '+(s.x===s.y ?
        'The states coincide. The resource test below is for distinct alternatives.' : 'Return addition '+word(s.w)+'.') :
        "The side input in 05 needs correction. Only the independent resource test is shown.";
    const formula=p.f.ok ? '<p>First tree · '+code(p.root.code)+'. '+(r?'The first fork assigns '+amount(r.b,"marker")+' and '+amount(r.j,"place")+' to the left.':'')+
      '</p><p>Tree cost · '+amount(p.root.width,"place")+', '+amount(p.root.depth,"round")+', '+amount(p.root.sum,"slot")+' in its blocks. '+
      ((p.f.used!==p.root.width || p.f.sum!==p.root.sum)?'The chart above charges the minimum-slot list, which differs from this tree.':'')+
      '</p>'+note("Each leaf i tests for exactly i cards. Each plus asks for one division satisfying both children.") : "";
    const rootTest=!p.f.ok ? "No separating tree at these bounds." : "The budget works for distinct states.";
    put("ordinary",note(text)+status(rootTest,p.f.ok)+ledger(p,p.f,"f")+formula+
      (s && s.x!==s.y && p.f.ok ? '<p><strong>Ask once.</strong> '+(s.w?'Add '+word(s.w)+'. ':"")+'Run the tree. Yes identifies I, no identifies II.</p>' : ""));
    $("chosen").disabled=!r;
  }
  function displayFork(p) {
    const {m,c,k,t}=p;
    $("leftTotal").max=c-1;
    $("leftWidth").max=k-1;
    try {
      const {b,j,needL,needR,left,right}=S.branch(m,c,k,t,num("leftTotal"),num("leftWidth"));
      if(!t){put("fork",status("Depth zero allows no fork.",false));return;}
      const show=(a,h)=>!a?"Empty total":isFinite(h)?h:"No fit at this depth";
      const picked=p.root.trace[0];
      put("fork",table(["Child","Markers","Places","Needs","Fits"],[
        ["Left",b,j,show(b,needL),truth(left)],["Right",c-b,k-j,show(c-b,needR),truth(right)]
      ],amount(t-1,"round")+" per child · "+amount(c,"marker")+" and "+amount(k,"place"),true)+
      status(left && right ? "This fork works." : "Reject this fork.",left&&right)+
      note(picked ? "The first working assignment is b = "+picked.b+", j = "+picked.j+". The right child gets the remaining width." :
      "No root assignment fits. A single leaf is already excluded by the trigger.")+
      (p.root.trace.length?'<details><summary>Open the stored forks in tree order</summary>'+
        table(["Total","Places","Rounds","Left markers","Left places"],p.root.trace.map(r=>[r.a,r.h,r.d,r.b,r.j]),"",true)+'</details>':""));
    } catch(e){showError("fork",e);}
  }
  function displayDirection(p) {
    const d=p.d;
    const answer=p.d.ok ? "Finite unions of integer intervals, including rays." :
      p.f.ok ? "Finite sets and their complements." : "Only constant answers.";
    const home=p.f.sum ? p.f.used+" places and "+p.f.sum+" slots" : "no list at this width";
    put("direction",status(answer)+
      '<p>Point test · '+home+'. Feasible? '+truth(p.f.ok)+'.</p>'+
      '<p>To detect a direction reserve '+d.w+' places and '+d.p+' slots. The special branch carries '+amount(p.m-1,"marker")+'. Fit the remaining '+amount(d.a,"marker")+
      ' in ordinary blocks.</p>'+ledger(p,d,"d")+
      '<p>Positive excess on this whole level? '+truth(d.ok)+'.</p>');
  }
  function setPatternLabel(){
    const mode=value("pattern");
    const input=$("parameter");
    $("parameterLabel").hidden=mode==="ray";
    $("parameterLabel").querySelector("span").textContent=mode==="point"?"Target excess":"Sample radius";
    input.min=mode==="point"?-12:1;
  }
  function displaySample(p){
    const mode=value("pattern"), a=num("parameter"), input=$("parameter");
    if(mode!=="ray" && (!Number.isInteger(a)||a>12||a<Number(input.min))){
      showError("sample",new RangeError("Use an integer from "+input.min+" through 12."));
      return;
    }
    const radius=mode==="parity"?a:mode==="point"?Math.max(4,Math.abs(a)+1):4;
    const accept=e=>mode==="point"?e===a:mode==="ray"?e>0:e%2===0;
    const numbers=Array.from({length:2*radius+1},(_,i)=>i-radius);
    const yes=numbers.filter(accept);
    const possible=mode==="parity"?false:mode==="point"?p.f.ok:p.d.ok;
    const sampleOK=p.f.ok || yes.length===0 || yes.length===numbers.length;
    const cells=numbers.map(e=>'<span class="'+(accept(e)?"lit":"")+'">'+e+'<em>'+(accept(e)?"yes":"no")+'</em></span>').join("");
    const add=e=>e===0?"nothing":word(S.name(-e));
    const recipe=possible ? (mode==="point" ? 'Add '+add(a)+' and ask for home.':
      'Add B and ask for nonnegative excess with the direction branch.') :
      mode==="parity" ? "Both tails would have to keep changing. Every finite question settles on each tail." :
      !p.f.ok ? "No two distinct states at this level can be separated." : "Any question at these bounds has the same answer on both distant tails.";
    const fit=sampleOK && !possible ? '<p>On just this sample, take the union of the home tests with these additions · '+yes.map(add).join(", ")+
      '. The union rejects all points outside the sample.</p>' : "";
    put("sample",'<p>Requested answers on a finite window</p><div class="sample">'+cells+'</div>'+
      '<p>Possible on the window? '+truth(sampleOK)+'. On every excess? '+truth(possible)+'.</p><p>'+recipe+'</p>'+fit);
  }
  function bags(){
    setPatternLabel();
    let s=null,p=null;
    for(const id of ["chosen","miss","oneWidth","oneDepth"]) $(id).disabled=true;
    try{
      p=S.plan(...["m","c","k","t"].map(num));
    }catch(e){
      for(const id of ["ordinary","direction","fork","return","sample"]) showError(id,e);
      return;
    }
    $("oneWidth").disabled=p.k>=48;
    $("oneDepth").disabled=p.t>=7;
    $("miss").disabled=p.k<=1;
    try {s=S.sides(value("menu"),value("first"),value("second")); displayBags(s,p);}
    catch(e){showError("return",e);}
    displayOrdinary(p,s);
    displayFork(p);
    displayDirection(p);
    displaySample(p);
  }
  function extra(){
    try{
      const a=S.caps(num("trigger"),value("restricted"),value("allowed"),value("short1"),value("short2"));
      const {z,m,tests,home,near,half,other,t}=a;
      const seen=(trial,mode)=>trial ? (trial.w ? 'Add '+word(trial.w)+' and ask for '+mode+'.' : 'Ask for '+mode+' directly.') : 'No permitted comparison separates them.';
      const check=(v)=>v.map(x=>x?"yes":"no").join(" / ");
      const explanation=z.menu==="AB" ?
        "A successful addition must bring at least one side to −1, 0 or 1. For each side solve for these three shifts. Keep the permitted ones and the empty addition. A positive shift uses A and a negative one B." :
        "An A has no effect. If B is allowed, shifts by 0, 1 and 2 cover every residue. Otherwise only shift 0 is possible. The nearby residues are 0 and 1.";
      put("extraOut",'<p>Read by '+z.label+'. Starting states · '+z.x+' and '+z.y+'. Depth allowance · '+t+
        ' rounds. Length limits · '+(half-1)+' and '+(other-1)+'. Their widths are '+half+' and '+other+'.</p>'+
        (z.x===z.y?status("These sides are already equal.",false):"")+
        table(["Addition","States I / II","Home I / II","At most one I / II"],tests.map(r=>[word(r.w),r.a+" / "+r.b,check(r.home),check(r.near)]),"Enough additions to decide both questions",true)+
        status("Width "+(m+2)+" · "+seen(home,"home"),!!home)+
        status("Width "+(m+3)+" · "+(home?seen(home,"home"):seen(near,"at most one side letter")),!!(home||near))+
        note(explanation)+"<p>Why can we stop here? At the first width all answers combine translated home tests. At the second they combine the two columns above. If neither column ever splits this pair, combining the answers cannot help.</p>");
    }catch(e){showError("extraOut",e);}
  }
const ordinary=(m,c,k,t,first="",second="A",menu="AB")=>({m,c,k,t,first,second,menu,leftTotal:1,leftWidth:1});
  const box=(u,w)=>({step:1,centre1:u,centre2:0,centre3:w});
  const choose=key=>Object.fromEntries([...key].map((v,i)=>["pick"+i,v==="1"]));
  const rings=(a,b,c)=>({wheel1:a,wheel2:b,off1:true,off2:true,off4:c});
  const limits=(trigger,restricted,allowed,short1,short2)=>({trigger,restricted,allowed,short1,short2});
  const presets={
    idle:{adjoin:"C"},mixed:{hand1:"AB",hand2:"C",adjoin:"B",lamp:"neutral"},
    count1:{n1:2,n2:3,copies:"one"}, count2:{n1:2,n2:3,copies:"two"},
    once:{coefficient:"A",copiesOfX:1},twice:{coefficient:"AA",copiesOfX:1},
    reversePair:{coefficient:"BB",copiesOfX:2},cancelled:{coefficient:"AB",copiesOfX:2},
    binary:rings("00001001111011","00100001101111",true), ternary:rings("00012021","00100212",false),
    triangle:box(1,-1),broken:box(1,5),otherTriangle:box(-1,1),minimum:choose("101010"),
    outside:choose("110011"),twofixed:choose("001010"),
    sealed:ordinary(2,2,4,2,"","AA"),more:ordinary(2,4,4,2,"","AA"),
    moreFix:ordinary(2,4,8,3,"","AA"),equivalent:ordinary(2,2,4,2,"","AA","AB,BB"),
    firstFork:ordinary(2,2,4,2,"A","AA"),longWord:ordinary(2,2,4,2,"BAB","AA","AAB"),
    conflict:ordinary(5,12,15,4),different:ordinary(4,6,9,4),large:ordinary(9,24,28,5),
    point:{m:2,c:2,k:4,t:2},almost:{m:2,c:2,k:7,t:3},ray:{m:2,c:2,k:7,t:4},costly:{m:5,c:16,k:23,t:5},
    noB:limits(2,"AB","A","A","AA"),returnB:limits(2,"AB","A","B","AA"),
    three:limits(5,"A,BBB","","B","BB"),mirror:limits(2,"AB","","A","B")
  };
  const render={lamp,count,witness,ground,wheel,handle,hold,bag:bags,pattern:bags,extra};
  const controls=all("input,select").filter(x=>!x.dataset.sync);
  const group=node=>node.closest("[data-group]").dataset.group;
  const read=x=>x.type==="checkbox"?x.checked:x.value;
  function write(x,v){
    if(x.type==="checkbox")x.checked=v;
    else if(x.value!==String(v))x.value=v;
  }
  function loadValues(data){for(const [id,v] of Object.entries(data))write($(id),v);}
  function mirror(source=null){
    for(const x of all("[data-sync]")) if(x!==source)write(x,value(x.dataset.sync));
  }
  function capture(g){
    return JSON.stringify([Object.fromEntries(controls.filter(x=>group(x)===g).map(x=>[x.id,read(x)])),st[g]]);
  }
  const stacks={};
  function tools(g){
    for(const node of all('[data-group="'+g+'"] .tools')) {
      node.querySelector('[data-action="undo"]').disabled=!stacks[g].past.length;
      node.querySelector('[data-action="redo"]').disabled=!stacks[g].future.length;
    }
  }
  function update(g,source=null){
    const h=stacks[g];
    if(g==="bag")mirror(source);
    render[g]();
    const next=capture(g);
    if(h.now!==next) {
      h.past.push(h.now); h.future=[]; h.now=next;
      if(h.past.length>100)h.past.shift();
    }
    tools(g);
  }
  function restore(g,which){
    const h=stacks[g],prev=which==="undo",from=prev?h.past:h.future,to=prev?h.future:h.past;
    if(!from.length)return;
    to.push(h.now);
    h.now=from.pop();
    const [data,state]=JSON.parse(h.now);
    loadValues(data);st[g]=state;
    if(g==="bag")mirror();
    render[g]();tools(g);
  }
  function reset(g){
    const h=stacks[g],[data,state]=JSON.parse(h.initial);
    loadValues(data); st[g]=state;
    update(g);
  }
  function clearAttempt(g) {
    if(g==="lamp")st.lamp.reveal=false;
    if(g==="handle")st.handle.stage=0;
    if(g==="bag"){write($("leftTotal"),1);write($("leftWidth"),num("k")===1?0:1);}
  }
  function input(e) {
    const x=e.target;
    if(!x.matches("input,select"))return;
    const id=x.dataset.sync||x.id,g=group(x);
    if(x.dataset.sync)write($(id),read(x));
    if(!["leftTotal","leftWidth"].includes(id))clearAttempt(g);
    if(id==="pattern" && value(id)==="parity" && !(num("parameter")>0))write($("parameter"),2);
    update(g,x);
  }
  function click(e) {
    const x=e.target.closest("button");
    if(!x||x.disabled)return;
    if(x.matches(".rail .reset")){
      for(const g of Object.keys(st))reset(g);
      return;
    }
    if(!x.closest("[data-group]"))return;
    const g=group(x), action=x.dataset.action,key=x.dataset.set;
    if(action){
      if(action==="reset")reset(g); else restore(g,action);
      return;
    }
    if(key) {
      if(g==="hold")st.hold.side=key;
      else {loadValues(presets[key]);clearAttempt(g);}
    } else if(x.id==="reveal")st.lamp.reveal=!st.lamp.reveal;
    else if(x.id==="feedback")st.handle.stage=x.textContent==="Cover the replies"?0:st.handle.stage+1;
    else if(x.id==="oneWidth" || x.id==="oneDepth"){
      const id=x.id==="oneWidth"?"k":"t";
      write($(id),num(id)+1);clearAttempt("bag");
    } else if(x.id==="chosen") {
      const pick=S.plan(...["m","c","k","t"].map(num)).root.trace[0];
      loadValues({leftTotal:pick.b,leftWidth:pick.j});
    } else if(x.id==="miss")clearAttempt("bag");
    update(g);
  }
  // Browsers can restore fields after the script ran when coming back from a PDF.
  // Keep each document's own history entry local. Following a section link does not
  // roll back the experiments or create a second history of calculations.
  function saveVisit(){
    try { history.replaceState({desk:stacks},""); }
    catch { /* Some file viewers disable history state. Read native fields on return. */ }
  }
  function restoreVisit(){
    const saved=history.state?.desk;
    const old=performance.getEntriesByType("navigation")[0]?.type==="back_forward";
    const valid=old && saved && Object.keys(st).every(g=>saved[g]?.initial===stacks[g].initial);
    requestAnimationFrame(()=>{
      if(valid){
        for(const g of Object.keys(st)){
          const [data,state]=JSON.parse(saved[g].now);
          loadValues(data);
          st[g]=state;
          stacks[g]=saved[g];
        }
      }
      for(const g of Object.keys(st))update(g);
    });
  }
  // Keep the static reading path until every control and every calculation is usable.
  try {
    for(const node of all(".tools")) {
      node.innerHTML='<button data-action="undo">↶ Undo</button><button data-action="redo">↷ Redo</button><button data-action="reset">'+
        (group(node)==="bag"?"Reset bags and bounds":"Reset trial")+'</button>';
    }
    mirror();
    for(const g of Object.keys(st)){
      render[g]();
      const start=capture(g);
      stacks[g]={past:[],future:[],now:start,initial:start};
      tools(g);
    }
    if(document.querySelector(".error"))throw Error("Invalid initial calculation.");
    window.addEventListener("pagehide",saveVisit);
    window.addEventListener("pageshow",restoreVisit);
    document.addEventListener("click",e=>{
      if(e.target.closest('a[href]:not([href^="#"])'))saveVisit();
    },true);
    document.addEventListener("input",input);
    document.addEventListener("click",click);
    document.documentElement.classList.add("ready");
  }catch(e){
    for(const x of all(".live")) x.hidden=true;
    console.warn("The experiments could not start. The paper exercises are available.",e);
  }
})();
