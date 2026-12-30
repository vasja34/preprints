"use strict";
(() => {
  const byId=id=>document.getElementById(id);
  const each=(s,e=document)=>[...e.querySelectorAll(s)];
  const A=Arithmetic, {seq,abs,columns,det,turn,assert,require}=A;
  const num=x=>String(x).replace(/^-/, "−");
  const pair=z=>"("+z.map(num).join(", ")+")";
  const list=z=>z.map(num).join(", ");
  const matrix=z=>pair(z.slice(0,2))+" and "+pair(z.slice(2));
  const plus=x=>x<0?" − "+abs(x):" + "+x;
  const sq=x=>x<0?"("+num(x)+")²":num(x)+"²";
  const para=(body,kind="")=>`<p class="${kind}">${body}</p>`;
  const result=(body,ok=true)=>para(body,ok?"result":"warning");
  const fine=s=>para(s,"fine");
  const split=(one,two)=>`<div class="split"><div>${one}</div><div>${two}</div></div>`;
  const sub=(name,html)=>`<details><summary>${name}</summary>${html}</details>`;
  const table=(caption,header,rows)=>`<div class="scroll" role="region" aria-label="${caption}" tabindex="0"><table><caption>${caption}</caption><thead><tr>`+
    header.map(h=>`<th scope="col">${h}</th>`).join("")+"</tr></thead><tbody>"+
    rows.map(row=>"<tr>"+row.map((v,i)=>{
      const [s,z]=Array.isArray(v)?v:[v,""];
      const t=i?"td":"th";
      return `<${t} class="${z}"${i?"":' scope="row"'}>${typeof s==="string"?s:num(s)}</${t}>`;
    }).join("")+"</tr>").join("")+"</tbody></table></div>";
  const head=body=>"<h3>"+body+"</h3>";
  const svg=(w,h,title,content)=>`<figure><svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${w} ${h}" role="img" aria-label="${title}">${content}</svg></figure>`;
  const color={b:"#55369e",p:"#8a365c",ink:"#231f36",rule:"#d9d3e6"};
  const line=(x,y,a,b,stroke,width=1,dash="")=>
    `<line x1="${x}" y1="${y}" x2="${a}" y2="${b}" stroke="${stroke}" stroke-width="${width}" stroke-dasharray="${dash||'none'}"/>`;
  function point(x,y,ink,kind,size=3) {
    if(kind==="ring") return `<circle cx="${x}" cy="${y}" r="${size}" stroke="${ink}" stroke-width="1.7" fill="none"/>`;
    if(kind==="square") return `<rect x="${x-size}" y="${y-size}" width="${size*2}" height="${size*2}" fill="${ink}"/>`;
    return `<circle cx="${x}" cy="${y}" r="${size}" fill="${ink}"/>`;
  }
  function dotGrid(d) {
    const {v,w,goal,reaches}=d, corner=A.add(v,w);
    const extent=Math.max(3,...[...v,...w,...goal,...corner].map(abs));
    const gap=Math.ceil(extent/7), R=Math.ceil(extent/gap), dx=134/(R*gap);
    const cx=171,cy=149, xy=([x,y])=>[cx+x*dx,cy-y*dx], ps=v=>xy(v).join(",");
    const plum=d.h===1, ink=plum?color.p:color.b;
    let g=`<polygon points="${cx},${cy} ${ps(v)} ${ps(corner)} ${ps(w)}" fill="${plum?'#f7e8f2':'#eae5fa'}" stroke="${ink}" stroke-dasharray="4 4"/>`;
    for(let i=-R;i<=R;i++) {
      const a=i*gap, [x,y]=xy([a,a]);
      const stroke=i ? color.rule:"#605678";
      g+=line(x,cy-134,x,cy+134,stroke)+line(cx-134,y,cx+134,y,stroke);
    }
    for(let i=-R;i<=R;i++) for(let j=-R;j<=R;j++) {
      const u=i*gap,z=j*gap;
      const hit=reaches(u,z);
      g+=point(...xy([u,z]),hit?ink:"#786f8c",hit?(plum?"square":"circle"):"ring",hit?3.1:2.3);
    }
    for(const [z,dash] of [[v,""],[w,"6 3"]]) {
      const [x,y]=xy(z), angle=Math.atan2(y-cy,x-cx), length=Math.min(8,Math.hypot(x-cx,y-cy)*.5);
      g+=line(cx,cy,x,y,ink,2.7,dash);
      for(const sign of [-1,1]) g+=line(x,y,x-length*Math.cos(angle+sign*.55),y-length*Math.sin(angle+sign*.55),ink,2.7);
    }
    g+=point(...xy(goal),color.ink,"ring",8.7);
    const text=`Start ${pair(v)}, image ${pair(w)}, target ${pair(goal)}. Area ${d.area}.`;
    return svg(342,298,text,g)+fine(`Grid step ${gap}${gap===1?".":". Only sampled dots are shown."} Solid start, dashed image, ringed target. Filled ${plum?"squares":"circles"} are reachable. The origin is at the centre. Close or coincident tips may overlap.`);
  }
  function board(q) {
    const d=A.board(q), {M,h,p,v,w,goal,area,r,s,success}=d;
    const first=para(`p = ${M}/${h} = ${p}. Right turns ${h*p*p} up. Starting at ${pair(v)} gives ${pair(w)}. Applying the move again gives ${pair(A.times(-M*M,v))}.`);
    const test=area ? para(`Tile area ${h} × (${sq(p*v[0])} + ${sq(v[1])}) = <b>${area}</b>. To get ${pair(goal)} use ${num(r)}/${area} of the start and ${num(s)}/${area} of its image.`)+
      result(success ? `<b>Reachable.</b> The whole copies are r = ${num(r/area)}, s = ${num(s/area)}.${area===1?" Every dot has a recipe.":" Some other dots are missing."}` :
        `<b>Out of reach.</b> ${r%area!==0?"The first":"The second"} fraction is not a whole number.`,success)
      : result(`<b>Zero start.</b> Both arrows vanish. Only the origin is reachable. This target ${success?"is":"is not"} the origin.`,success);
    const last=fine(`Least area among nonzero starts on this board is ${h}. ${h*p*p%3===0?"Available":"Unavailable"} on the five names because ${h*p*p} ${h*p*p%3===0?"is":"is not"} divisible by three.`);
    return split(dotGrid(d),first+test+last)+sub("Where do the fractions come from?",
      para("Write the target as r times the start plus s times the image. Cross-multiply the two coordinate equations to cancel s, then r. For an arrow (x,y), followed by (a,b), the signed area is xb − ya. Each numerator replaces one of the tile arrows by the target. The common denominator is the original signed area. This division needs a nonzero tile."));
  }
  function cards(v,plum) {
    const kinds=[...A.five.names].flatMap((ch,i)=>Array(v[i]).fill(ch));
    return `<div class="cards${plum?' plum':''}" aria-label="${kinds.join(' ')}">`+
      kinds.map(x=>"<i>"+x+"</i>").join("")+"</div>";
  }
  function trays(q) {
    const r=A.trays(q.z,q.left,q.right), [a,b]=r.passes;
    return split(head("1 · Trade allowed")+para(`Z + Y gives ${pair(r.trade[0])}. X gives ${pair(r.trade[1])}.`)+
        result(a?"Same class.":"Different classes.",a),
      head("2 · Count before trading")+fine("Open X, then add Y · solid")+cards(r.literal[0],true)+
        fine("Open Y, then add X · dashed")+cards(r.literal[1],false)+
        result(b?"Same letters with the same counts.":"The card counts disagree.",b))+
      result(`Z is ${pair(r.input)}. <b>${a&&b?"Both trays witness the mark.":r.marked?"Marked, but these trays fail.":"No trays can work."}</b> Height ${num(r.input[1])} ${r.marked?"is":"is not"} divisible by three.`,a&&b);
  }
function rawView(r) {
    const names=[...r.names];
    let out=para("Child list in column order · "+names.map((a,i)=>a+" ⇄ "+r.edges[i]).join(", ")+".");
    if (r.pivots) out+=para(`Diagonalize the relations I − P. Nonzero pivots ${list(r.pivots)||"none"}. Free positions ${r.kernel.length}.${r.sign!==undefined?" Determinant of the proposed basis "+num(r.sign)+".":""}`);
    if(r.image) out+=para("A basis of stationary tallies maps to "+r.image.map(pair).join(" and ")+". The mark is generated by those columns.");
    if(r.U) out+=para("The greatest common divisor of the heights is "+r.level+". Read the two stationary tallies U and V across the rows. H doubles on opening and has value zero.")+
      table("Coordinates derived from the rules",["Input",...names],[
        ["Right",...r.q[0]],["Up",...r.q[1]],["U",...r.U],["V",...r.V],["H",...r.H]]);
    if(r.kernel) out+=sub("Inspect I − P and the stationary tallies",
      table("Relation matrix",["Input",...names],r.B.map((row,i)=>[names[i],...row]))+
      (r.kernel.length?table("Kernel basis",["Name",...names],r.kernel.map((v,i)=>["Column "+(i+1),...v])):"")+
      para("Record all row and column operations as reversible changes. Each nonzero remainder in the current row or column replaces the pivot by a smaller positive number. The free columns after the changes lift back to a basis of the original kernel. The corresponding free rows of the left change give quotient coordinates. Express them in the proposed basis −w, e."));
    return out;
  }
  function move(q) {
    const r=A.manufacture(q), setup=rawView(r);
    if(r.failure) return result("<b>Outside the hypotheses.</b> "+r.failure,false)+setup;
    if(r.limit) return result("<b>Calculator limit.</b> "+r.limit,false)+setup;
    const {level:m,x,T,cell,D,raw,offsets,first,k,M,least,spot,column,classes,left,right}=r;
    const tryInfo=m===0n ? `At zero level test for an integer root. The ordinary discriminant t² − 4n is ${num(r.rad)}. We need a nonnegative square with root of the same parity as t.` :
      `At level ${m}, test x² − (${num(q.trace)})x${plus(q.norm)}. Remainders from x = 0 in order · ${list(r.tried)}.`;
    let out=para(tryInfo);
    if(r.impossible) return out+result("<b>No possible move.</b> Every admissible matrix would give a root. No correction could make one.",false)+setup;
    const names=[...r.names];
    out+=result(`<b>First root x = ${num(x)}.</b> Use rows ${T.map(pair).join(" and ")}. The matching box is w² = ${pair(cell)}. This move multiplies by ${pair([-1n,T[1][1]])} in right, up coordinates.`);
    if(q.sheet==="five" && q.trace===2 && q.norm===4) {
      out+=para("<b>Why keep one original card?</b> Multiplication by e + w takes e to (−1, 1). Its height is one, so this output cannot come from stationary differences alone. Leave one copy of each input in place and add its w replacement. Opening before or after the unchanged copy gives the same letters.");
    }
    const h=`<b>First everywhere positive k = ${first}.</b> Tried k = ${k}. Least entry ${num(least)} at output ${names[spot]}, input ${names[column]}.`;
    const valid=least>0n;
    out+=result(h+" "+(valid?"Every output uses every letter.":least<0n?"A debt remains. No pile has a negative count.":"A zero is left. This misses our stronger positivity goal.")+
      (q.correction==="prior"&&first===0n?" The starting list already works.":""),
      valid);
    out+=sub("How the level and the correction pile were found",setup);
    out+=para(`Subtract d times the identity. Lift the two remaining columns to stationary tallies ${columns(D).map(pair).join(" and ")}. Multiply by the coordinate rows and restore d times the identity.`);
    const show=(label,R)=>table(label,["Out / in",...names],R.map((row,i)=>[names[i],...row.map(x=>[x,x<0n?"debt":x===0n?"hole":""])]));
    out+=show("Signed replacement list",raw)+
      para("For each output letter calculate the first k that clears its entire row. In order these are "+list(offsets)+". Take the largest. H = "+pair(r.H)+".")+
      show("Tried list after "+k+(k==1?" copy":" copies")+" of H per input",M);
    const i=0;
    out+=para(`On ${names[i]}, opening the tried column gives ${pair(right[i])}. Adding the two columns for ${r.edges[i]} gives ${pair(left[i])}. The class of the tried column is ${pair(classes[i])}.`)+
      sub("Compare every column",table("Opening and replacing in both orders",["In","Replace then open","Open then replace","Class"],names.map((v,j)=>[v,pair(right[j]),pair(left[j]),pair(classes[j])]))+
      para("The reader checks both orders and both coordinate rows for every input. The comparison still makes sense for signed tallies."))+
      fine(`All ${names.length} columns satisfy the literal commutation and the class equations. ${least<0n?"These are signed equations only.":valid?"The tried list is an executable strict substitution.":"Check separately that each column is nonempty."}`);
    return out;
  }
  function box(q) {
    const m=q.names==="7"?A.seven:A.five;
    const d=A.law(m,q.boxpile,q.factor,q.other);
    const intro=para(`Read Z as ${pair(d.Z)}, the first factor as ${pair(d.X)}, the second as ${pair(d.Y)}. The level is ${m.m}.`);
    if(!d.valid) return intro+result("No law. The output height fails the mark test. Multiplication by w would carry a marked class outside the mark.",false);
    const [a,b]=d.X,[c,h]=d.Y;
    let out=intro+result(`<b>One law with this entry.</b> The product is ${pair(d.value)}.`);
    out+=split(table("Fixed basis",["×","e","w"],[["e","e","w"],["w","w",[pair(d.Z),"shade"]]]),
      para(`Expand the product using u = −w. The coefficients of Z, u and e are ${num(a*c)}, ${num(a*h+b*c)} and ${num(b*h)}. A negative coefficient takes the opposite. The first factor acts by rows ${matrix(d.T)}.`));
    out+=para(`Multiplying by w uses rows ${matrix(d.W)}. Adding the original input to this image gives a map of determinant ${num(d.determinant)}.`);
    if(d.determinant===0) out+=result("A nonzero dot is erased. Try (1, "+num(1-d.Z[0])+").",false);
    else if(abs(d.determinant)===1) out+=result("Every output comes from exactly one dot.");
    else out+=result(`No nonzero dot is erased. The image has index ${abs(d.determinant)}.`);
    return out;
  }
  function starts(q) {
    const {a,b,c,d,x,y,m}=q, T=[a,b,c,d], v=[x,y], w=turn(T,v);
    if(!A.divides(m,c)) return result(`<b>Rejected.</b> The image of (1, 0) has height ${num(c)}, outside the mark at level ${m}. No strict list can do this.`,false);
    const t=a+d,n=a*d-b*c, delta=4*n-t*t, Q=det(v,w);
    let out=para(`Strict. Trace ${num(t)}, determinant ${num(n)}, Δ = ${num(delta)}. Start ${pair(v)} gives ${pair(w)}. Signed area ${num(x*w[1])} − (${num(y*w[0])}) = ${num(Q)}.`)+
      result(`<b>${abs(Q)===1?"This start wins.":"This start fails."}</b> ${!Q?"The two arrows are dependent.":"Index "+abs(Q)+"."} The named unit e ${abs(b)===1?"wins":"fails"} since |b| = ${abs(b)}.`,abs(Q)===1);
    if(delta<=0) return out+result("The all-starts search requires positive Δ. The test of the selected start remains valid.",false);
    const {C,X,Y,best,ties,costs,log}=A.minimum(T);
    const total=(2*X+1)*(2*Y+1)-1;
    out+=para(`Axis bound C = ${C}. Test x² ≤ ${4*abs(b)*C}/${delta} and y² ≤ ${4*abs(c)*C}/${delta}. Keep |x| ≤ ${X}, |y| ≤ ${Y}. This leaves ${total} nonzero starts.`);
    out+=result(`<b>Least index ${best}.</b> ${best===1?"A winning start exists.":"No start wins."} All ties · ${ties.map(pair).join(", ")}.`,best===1);
    out+=sub("Check by two different calculations",split(
      table(total>12?"First twelve visits":"Every visit",["x","y","|Q|"],costs.map(([x,y,z])=>[x,y,[z,z===best?"shade":""]])),
      table("Reduction of the positive form",["A","B","C","k","B′","C′"],log))+
      para("If c is negative, reverse the sign of Q. For Ax² + Bxy + Cy² take k = floor((B + A)/(2A)). Replacing x by x − ky gives B′ = B − 2kA and C′ = C − kB + k²A. When C′ is smaller than A, exchange the axes and repeat. Otherwise A is the least value, here "+best+"."));
    return out;
  }
function strip(label,values,start=0) {
    return `<div class="cells"><span class="tag">${label}</span>`+values.map((v,i)=>
      `<span class="${v===undefined?"":v?"yes":"no"}">${i+start}${v===undefined?"?":v?"✓":"×"}</span>`).join("")+"</div>";
  }
  function hidden(q,s) {
    const H=q.cap, current=s.replies;
    const {consistent,cells,full,matrix:rep,answer}=A.deduction(H,current);
    let out=para(`${typeof s.choice==="string"?"Deal "+s.choice:"Fresh deal"}. H = ${H}. Public determinant data (t, n) = (0, 9). <b>Bill ${current.length}.</b> ${consistent.length} possible answer ${consistent.length===1?"pattern":"patterns"} left.`);
    if(current.length) {
      const [r,k,yes]=current.at(-1);
      out+=para(`Last reply at shift ${num(r)}, scale ${k} · <b>${yes?"yes":"no"}</b>. The normalized shift is ${A.mod(r,3*k)}.`);
    }
    const decision=answer==="unknown" ? "Both outcomes are still possible." : `The public replies force a decision. <b>e ${answer}.</b>`;
    out+=result((s.vote?`You chose “e ${s.vote}”. `:"")+decision,answer!=="loses");
    out+=fine("The number in a cell is a shift. ✓ means yes, × means no and ? means unasked. Repeated questions count again but occupy the same cell.")+
      cells.map((row,i)=>strip("k = "+(i+1),row)).join("");
    if(full) {
      const [,beta,,rho]=rep;
      out+=para(`Last successful scale β = ${beta}. The yes is at ρ = ${rho}. Choose the positive horizontal step β. Its forced lower left entry is −(${rho}² + 9)/${beta} = ${num(rep[2])}.`)+
        result(`<b>Recovered representative</b> · rows ${matrix(rep)}. Index at e is ${beta}. Least index among all starts is ${A.minimum(rep).best}. No actual hidden height is disclosed.`);
    }
    if(!full && consistent.length===1) {
      const found=consistent[0];
      out+=result(`<b>One class left.</b> The replies already determine β = ${found[1]}, ρ = ${found[3]}. Equivalent rows ${matrix(found)}. You may stop or complete the table for comparison.`);
    }
    out+=sub("Inspect the deduction from replies alone",
      para("For each possible horizontal size b from 1 to H, try all residues d from 0 to 3b − 1. Keep those with 3b dividing d² + 9. Remove any pattern that disagrees with a reply. This calculation counts possible answer patterns, with sign and height changes already factored out.")+
      table("Surviving patterns",["Size β","Remainder ρ","e wins"],consistent.map(([,b,,d])=>[b,d,b===1?"yes":"no"])));
    if(current.length) out+=sub("Read the question log",table("Charged replies",["No.","Shift r","Scale k","Reply"],current.map(([r,k,v],i)=>[i+1,r,k,v?"yes":"no"])));
    return out;
  }
  function price(q,s) {
    const {pm:m,pt:t,pn:n,ph:H}=q;
    const D=4*n-t*t, {bases,groups,live,cost,f}=A.price(m,t,n,H);
    const prefix=para(`Δ = ${D}. Remainders of f(s) = s² − (${num(t)})s${plus(n)} in order from s = 0 to ${m-1} · ${list(seq(m).map(i=>A.mod(f(i),m)))}.`);
    if(!groups.length) return prefix+result("<b>Empty promise.</b> No residue can occur. The price theorem starts with at least one possible move.",false);
    const keys=groups.flatMap(g=>g.keys);
    let out=prefix+para(`Possible residues · ${list(bases)}. Each nonempty prime list is active. ${live.length===1?"One list is active.":live.length+" lists are active."}`);
    out+=result(`<b>Withheld residue · ${cost} ${cost===1?"question":"questions"} in the worst case.</b> A full reconstruction table uses ${m*H*(H+1)/2} Boolean cells.`)+
      table("Known-residue prices",["s","Price","List in (scale, shift) order"],groups.map(g=>[g.s,g.c,g.keys.map(pair).join(" ")||"empty"]));
    if(live.length) {
      out+=table("Withheld · try the active lists in this order",["s","List size","Residue tests","Worst bill"],live.map(g=>[g.s,g.c,g.toll,[g.total,g.total===cost?"shade":""]]))+
        para(`Charge each list its position, capped at ${live.length-1}, for the residue tests. The largest sum is ${cost}. At one active list no residue test is needed.`);
      const [p,r]=keys.find(key=>key.join("_")===s.omit)||keys[0], residue=r%m;
      out+=head("Omit one prime question")+
        '<div class="keys">'+keys.map(([k,z])=>`<button data-omit="${k}_${z}" aria-pressed="${p===k&&r===z}">p ${k} · r ${z}</button>`).join("")+"</div>"+
        para(`f(${r}) = ${f(r)} is divisible by ${m*p}. At s = ${residue}, take the winner with rows ${matrix([t-residue,1,-f(residue),residue])}. Its rival has rows ${matrix([t-r,p,-f(r)/p,r])}. At scales above one this rival can say yes only at scale ${p} and shifts congruent to ${r} modulo ${m*p}.`)+
        result(`Without that question the rival with index ${p} can give every reply of the winner. The two matrices have the same trace, determinant and residue.`,false);
    } else out+=para("All lists are empty. Every possible input wins at e, so accept without asking.");
    const rows=[], seen=new Map();
    let tie=null;
    for(const [,b,,d] of A.species(m,t,n,H)) {
      const g=groups.find(v=>v.s===d%m);
      const bits=g.keys.map(([k,z])=>b%k===0 && (d-z)%(m*k)===0 ? "1":"0").join("");
      const key=g.s+"/"+bits, mark=pair([b,d]);
      if(seen.has(key) && !tie) tie=[seen.get(key),mark,g.s];
      else seen.set(key,mark);
      rows.push([g.s,b,d,bits||"empty",b===1?"yes":"no"]);
    }
    assert(H>3 || !tie,"Prime replies lost a class at a short bound");
    out+=head("Do these replies also identify the move?")+
      para("Suppose s is given. Read one bit per entry of its list, in the order printed above. A 1 means yes. Compare the strings only within a single residue.")+
      (tie ? result(`<b>Two classes agree.</b> At s = ${tie[2]}, the pairs ${tie[0]} and ${tie[1]} give the same string. The prime list alone cannot tell them apart.`,false):
        result("<b>All classes separated.</b> For each given s, its list identifies the move up to a marked change fixing e."))+
      sub("Check every possible pair",table("Replies to each known-residue list",["s","Size β","Remainder ρ","Bits","e wins"],rows));
    return out;
  }

  function histogram(hist,excess) {
    const peak=Math.max(...hist), w=452, dx=(w-32)/hist.length;
    let body="";
    for(let j=0;j<hist.length;j++) {
      const x=16+j*dx, h=118*hist[j]/peak, top=118*excess[j]/peak;
      body+=`<rect x="${x}" y="${130-h}" width="${.74*dx}" height="${h}" fill="${color.b}"/>`;
      if(top) body+=`<rect x="${x}" y="${130-h}" width="${.74*dx}" height="${top}" fill="${color.p}" stroke="#fff" stroke-width="1.5"/>`;
      if(j%Math.ceil(hist.length/11)===0)
        body+=`<text x="${x+.37*dx}" y="152" font-size="14" text-anchor="middle" fill="${color.ink}">${j}</text>`;
    }
    return svg(w,160,"Norm counts. The upper portion with a white edge counts non-scalar actions.",body+line(12,130,w-9,130,color.ink))+
      fine("Horizontal · norm. Height · number of actions, tallest "+peak+". Indigo base for scalars, plum cap with a white edge for the excess.");
  }
  function order(q) {
    const t=Number(q.ot), n=q.on, cutoff=q.oc;
    const sample=A.counts(t,n,cutoff), hist=sample.map(c=>c.length);
    const {first,delta,excess}=A.readCounts(hist);
    const windows=A.windows(R=>A.countAt(t,n,R)), last=windows.at(-1);
    if(delta!==null) assert(delta===last[3],"Square and shell readings differ");
    const report=delta===null?result("No positive excess in this window. Extend the count before drawing a conclusion.",false):
      result(`First excess at ${first}. From ${hist[first]} remove ${hist[first]-excess[first]}, leaving ${excess[first]}. <b>Δ = ${delta}.</b>`)+
      para("Open the helper’s count for this norm. Its pairs are "+sample[first].map(pair).join(", ")+".");
    return split(histogram(hist,excess),report)+
      sub("Read every count",table("Norm shells",["Norm","All","Scalars","Excess"],hist.map((v,i)=>[i,v,v-excess[i],[excess[i],i===first?"shade":""]])))+
      head("Use total counts instead")+
      table("Double the radius until one candidate remains",["R","Total w","Recovered k","Integers this round"],windows.map(([r,w,k,lo,hi])=>[r,w,k,hi===null?lo+" and up":lo===hi?String(lo):lo+" to "+hi]))+
      para(`At R = ${last[0]} the total alone isolates Δ = ${last[3]}. This second reading has its own stopping rule, independent of the norm cutoff.`);
  }
  function level(q) {
    const {first:a,second:b,last:D}=q;
    const sep=A.separate(a,b);
    let out=fine("Each cell tests the spectrum at the indicated D. ✓ means possible and × means impossible.");
    for(const [name,m] of [["A",a],["B",b]]) {
      const y=A.spectral(m,D);
      const square=seq(m).find(x=>(x*x+D)%m===0);
      out+=strip(name+" · "+m,seq(D).map(i=>A.spectral(m,i+1)!==null),1)+
        para(name+" at "+D+". "+(y!==null?`Spectrum yes. ${y}² + ${D} = ${y*y+D} is divisible by ${4*m}. `:
          (m?`Spectrum no after checking y from 0 through ${2*m-1}. `:"At zero level a positive D cannot give y² + D = 0. "))+
          (square===undefined?`No square −${D}I. `:`Square −${D}I is possible at x = ${square}. `)+
          (A.divides(m,D)?"A commutator also has that square.":"No commutator has that square."));
    }
    return out+result(sep===null ? `Everything at A occurs at B. ${b} divides ${a}, including the zero convention.` :
      `<b>Inclusion fails.</b> D = ${sep} is the first yes at A and no at B. ${sep>D?"It lies beyond the displayed strip.":""}`,sep===null)+
      fine("For positive m, (y + 2m)² and y² agree modulo 4m. Checking one period suffices. The full inclusion test uses divisibility even when the strip ends too soon.");
  }
const presets={
    blue:{M:3,h:3,sx:0,sy:1,tx:-1,ty:0},
    plum:{M:3,h:1,sx:0,sy:1,tx:-1,ty:0},
    diagonal:{M:3,h:3,sx:1,sy:1,tx:-1,ty:0},
    six:{M:6,h:2,sx:1,sy:-1,tx:3,ty:15},
    mark:{z:"acc",left:"c",right:"b"}, extra:{z:"acc",left:"co",right:"b"},
    up:{z:"c",left:"cb",right:"b"}, zero:{z:"o",left:"a",right:"a"},
    plusUnit:{sheet:"five",trace:2,norm:4,correction:"auto"},
    triple:{sheet:"five",trace:0,norm:3,correction:"auto"},
    short:{sheet:"five",trace:0,norm:3,correction:"custom",spare:4},
    one:{sheet:"five",trace:0,norm:1,correction:"auto"},
    other:{sheet:"ladder",lev:5,trace:0,norm:1,correction:"auto"},
    split:{sheet:"ladder",lev:0,trace:1,norm:0,correction:"auto"},
    neg:{names:"7",boxpile:"BD",factor:"AD",other:"AD"},
    pos:{names:"7",boxpile:"D",factor:"AD",other:"AD"},
    nil:{names:"7",boxpile:"X",factor:"AD",other:"AD"},
    badbox:{names:"5",boxpile:"c",factor:"acc",other:"acc"},
    goodbox:{names:"5",boxpile:"ababab",factor:"acc",other:"acc"},
    b:{m:3,a:0,b:-3,c:3,d:0,x:0,y:1},p:{m:3,a:0,b:-1,c:9,d:0,x:0,y:1},
    v:{m:3,a:-9,b:-2,c:45,d:9,x:0,y:1},
    swap:{m:1,a:0,b:-2,c:1,d:1,x:1,y:0},
    gcd:{m:3,a:1,b:-2,c:3,d:-1,x:0,y:1},
    flat:{m:1,a:0,b:-1,c:0,d:0,x:0,y:1},
    four:{pm:3,pt:0,pn:9,ph:3},higher:{pm:1,pt:0,pn:4,ph:4},ties:{pm:8,pt:0,pn:15,ph:3},
    skip:{pm:4,pt:0,pn:4,ph:3},none:{pm:3,pt:0,pn:9,ph:1},
    absent:{pm:3,pt:0,pn:1,ph:3},
    gauss:{ot:"0",on:1,oc:6},eisen:{ot:"1",on:1,oc:6},long:{ot:"1",on:21,oc:12},
    pair:{first:1,second:2,last:3},include:{first:6,second:2,last:14},
    late:{first:1,second:2,last:2},zeroLevel:{first:0,second:5,last:20}
  };
  const panels=Object.fromEntries(each("[data-desk]").map(e=>[e.dataset.desk,e]));
  const views={board,trays,move,box,starts,hidden,price,order,level};
  const books={},groups=Object.keys(panels);
  const fields=g=>each("input,select,textarea",panels[g]);
  const values=g=>Object.fromEntries(fields(g).map(x=>[x.id,x.value]));
  function setFields(g,data) {
    for(const x of fields(g)) if(Object.hasOwn(data,x.id)) x.value=data[x.id];
  }
  function read(g) {
    const out=values(g);
    for(const x of fields(g)) {
      if(x.type!=="number"||x.disabled) continue;
      const a=x.valueAsNumber;
      const label=x.labels[0].firstChild.textContent.trim();
      require(Number.isSafeInteger(a)&&a>=Number(x.min)&&a<=Number(x.max),
        label+" needs a whole number from "+num(x.min)+" to "+num(x.max)+". This is a calculator limit.");
      out[x.id]=a;
    }
    return out;
  }
  function prepareControls(g) {
    if(g==="move") {
      byId("lev").disabled=byId("sheet").value!=="ladder";
      byId("spare").disabled=byId("correction").value!=="custom";
      panels.move.querySelector(".own").hidden=byId("sheet").value!=="own";
    }
  }
  function prediction(pick) {
    if(!pick) return "Choose a board to see which columns your arrows can reach.";
    return (pick==="p"?"Correct. ":"Try the horizontal step again. ")+
      "Only P reaches the ring. On B every horizontal trip is a multiple of three, even when you walk backwards. On P take the new arrow once.";
  }
  function paint(g) {
    const book=books[g], s=book.state, panel=panels[g], output=byId("out-"+g);
    prepareControls(g);
    if(g==="bet") {
      for(const button of each("[data-pick]",panel))
        button.setAttribute("aria-pressed",String(button.dataset.pick===s.pick));
      output.textContent=prediction(s.pick);
    } else {
      const active=each("details",output).filter(x=>x.open).map(x=>x.querySelector("summary").textContent);
      try {
        const v=read(g);
        output.innerHTML=views[g](v,s);
        for(const details of each("details",output)) details.open=active.includes(details.querySelector("summary").textContent);
        for(const button of each("[data-set]",panel)) {
          const entries=Object.entries(presets[button.dataset.set]);
          button.setAttribute("aria-pressed",String(entries.every(([k,x])=>x===v[k])));
        }
      } catch(err) {
        if(!(err instanceof A.InputError)) throw err;
        output.replaceChildren();
        const p=document.createElement("p");p.className="error";p.textContent=err.message;
        output.append(p);
        for(const button of each("[data-set]",panel)) button.setAttribute("aria-pressed","false");
      }
    }
    if(g==="hidden") {
      for(const x of each("[data-secret]",panel))
        x.setAttribute("aria-pressed",String(x.dataset.secret===s.choice));
      for(const x of each("[data-vote]",panel))
        x.setAttribute("aria-pressed",String(x.dataset.vote===s.vote));
      for(const x of each("[data-ask],[data-vote]",panel)) x.disabled=!!output.querySelector(".error");
    }
    for(const x of each("[data-history]",panel)) {
      x.disabled=x.dataset.history==="undo"?!book.past.length:x.dataset.history==="redo"?!book.future.length:false;
    }
  }
  function snapshot(g) {return JSON.stringify([values(g),books[g].state]);}
  function restore(g,value) {
    const [inputs,state]=JSON.parse(value);
    setFields(g,inputs);
    books[g].state=state;
  }
  function save(g) {
    const book=books[g], next=snapshot(g);
    if(book.current!==next) {
      book.past.push(book.current);
      if(book.past.length>50) book.past.shift();
      book.current=next;
      book.future=[];
    }
    paint(g);
  }
  function historyStep(g,action) {
    const book=books[g];
    if(action==="reset") {restore(g,book.initial);save(g);return;}
    const [from,to]=action==="undo"?[book.past,book.future]:[book.future,book.past];
    if(!from.length) return;
    to.push(book.current);
    book.current=from.pop();
    restore(g,book.current);
    paint(g);
  }
  function deal(key) {
    if(key!=="new") setFields("hidden",{cap:3,shift:0,scale:2});
    const h=byId("cap").valueAsNumber;
    let choice=key;
    if(key==="new") {
      choice=Number.isInteger(h)&&h>0&&h<=9 ? Math.floor(Math.random()*A.species(3,0,9,h).length):null;
    }
    books.hidden.state={choice,replies:[],vote:null};
  }
  function ask(mode) {
    const {cap:H,shift,scale}=read("hidden"), state=books.hidden.state;
    const answer=A.dealer(H,state.choice);
    const pay=(r,k)=>state.replies.push([r,k,answer(r,k)]);
    if(mode==="now") pay(shift,scale);
    else if(mode==="shift") {
      setFields("hidden",{shift:3,scale:2});
      pay(3,2);
    } else if(mode==="keys") {
      for (const [p,r] of A.price(3,0,9,H).groups[0].keys) pay(r,p);
    } else {
      const rows=A.deduction(H,state.replies).cells;
      for(const [i,row] of rows.entries()) for(const [r,v] of row.entries())
        if(v===undefined) pay(r,i+1);
    }
  }
  function input(e) {
    const x=e.target;
    if(!x.matches("input,select,textarea")) return;
    const g=x.closest("[data-desk]").dataset.desk;
    if(x.id==="cap") deal("new");
    if(x.id==="names") setFields("box",x.value==="7"?presets.neg:presets.goodbox);
    if(g==="price") books.price.state.omit=null;
    save(g);
  }
  function click(e) {
    const btn=e.target.closest("button");
    if(!btn||btn.disabled) return;
    if(btn.matches(".rail .reset")) {
      for(const g of groups) historyStep(g,"reset");
      return;
    }
    const panel=btn.closest("[data-desk]");
    if(!panel) return;
    const g=panel.dataset.desk, x=btn.dataset, s=books[g].state;
    if(x.history) { historyStep(g,x.history); return; }
    if(x.pick) s.pick=x.pick;
    if(x.set) {
      setFields(g,presets[x.set]);
      if(g==="price") s.omit=null;
    }
    if(x.change) {
      const [id,by]=x.change.split(":");
      const item=byId(id);
      if(Number.isFinite(item.valueAsNumber)) item.value=String(item.valueAsNumber+Number(by));
    }
    if(x.operation==="extend") byId("oc").value=byId("on").value;
    if(x.secret) deal(x.secret);
    if(x.ask) ask(x.ask);
    if(x.vote) s.vote=x.vote;
    if(x.omit) s.omit=x.omit;
    save(g);
    if(x.omit) panel.querySelector(`button[data-omit="${x.omit}"]`)?.focus({preventScroll:true});
  }
  // Section links use the browser's history. Undo/Redo stays with its own
  // experiment. Save a single snapshot on departure for file viewers which
  // rebuild the document, then restore controls and calculations together.
  function leave() {
    try {history.replaceState({books},"");} catch { /* The browser may forbid file history writes. */ }
  }
  function arrive(event) {
    const back=event.persisted||performance.getEntriesByType("navigation")[0]?.type==="back_forward";
    const restored=history.state?.books;
    if(back&&restored&&groups.every(g=>restored[g]?.initial===books[g].initial))
      Object.assign(books,restored);
    requestAnimationFrame(sync);
  }
  function sync() {
    for(const g of groups) {
      restore(g,books[g].current);
      paint(g);
    }
  }
  const fallback=byId("out-bet").textContent;
  try {
    for(const g of groups) {
      const panel=panels[g];
      const state=g==="hidden"?{choice:"A",replies:[],vote:null}:{};
      books[g]={past:[],future:[],state};
      const tools=panel.querySelector(".undo");
      tools.innerHTML='<button data-history="undo">↶ Undo</button><button data-history="redo">↷ Redo</button><button data-history="reset">Reset</button>';
      books[g].current=books[g].initial=snapshot(g);
      paint(g);
    }
    assert(!document.querySelector(".error"),"A starting calculation is invalid");
    document.addEventListener("input",input);
    document.addEventListener("click",click);
    addEventListener("pagehide",leave);
    addEventListener("pageshow",arrive);
    addEventListener("popstate",()=>requestAnimationFrame(sync));
    document.documentElement.classList.add("ready");
  } catch(error) {
    byId("out-bet").textContent=fallback;
    console.error("Using the worked examples.",error);
  }
})();
