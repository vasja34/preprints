"use strict";
(() => {
  // All mathematical decisions below use integers. SVG coordinates alone use display ratios.
  class Invalid extends Error {}
  class Unsupported extends Error {}
  const reject = message => { throw new Invalid(message); };
  const limit = message => { throw new Unsupported(message); };
  const check = (condition, message) => { if (!condition) throw new Error(message); };
  const el = (root, selector) => root.querySelector(selector);
  const all = (root, selector) => Array.from(root.querySelectorAll(selector));
  const text = x => String(x).replace(/[&<>"']/g, t =>
    ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"})[t]);
  const times = (n, fn) => Array.from({length:n}, (_,i) => fn(i));
  const max0 = n => Math.max(0,n);
  const sum = a => a.reduce((n,v)=>n+v,0);
  const gcd = (a,b) => { while (b) [a,b]=[b,a%b]; return a; };
  function whole(value,name,min,max) {
    const raw = String(value).trim();
    if (!/^[+-]?\d+$/.test(raw)) reject(name+" must be a whole number.");
    const n = Number(raw);
    if (n<min && min===0) reject(name+" cannot be negative.");
    if (min===1 && n<1) reject(name+" must be positive.");
    if (!Number.isSafeInteger(n) || n<min || n>max) limit(`Use ${name} in the range ${min}–${max}.`);
    return n;
  }
  function pair(a,b=1n) {
    a=BigInt(a); b=BigInt(b);
    check(b>0n,"Invalid internal denominator");
    const d=gcd(a<0n?-a:a,b);
    return [a/d,b/d];
  }
  const mul = ([a,b],[c,d]) => pair(a*c,b*d);
  const add = ([a,b],[c,d]) => pair(a*d+c*b,b*d);
  const invGap = ([a,b]) => [b-a,b];
  const cmp = ([a,b],[c,d]) => a*d-c*b;
  const pow = ([a,b],k) => [a**BigInt(k), b**BigInt(k)];
  const frac = ([a,b]) => b===1n?String(a):a+"/"+b;
  const half = u => frac(pair(u,2));
  const ratio = ([a,b]) => Number((a*1000000n)/b)/1000000;
  function readSize(value,name) {
    if (!/^[+-]?\d+(?:\/\d+)?$/.test(value.trim())) reject(`Enter ${name} as an integer or a fraction such as 1/3.`);
    const [a,b=1n]=value.trim().split("/").map(s=>BigInt(s));
    if (b===0n) reject("A zero denominator has no value.");
    if (a<0n || a>b) reject(name+" must lie between zero and one.");
    const r=pair(a,b);
    if (r[1]>100n) limit("This calculator supports reduced denominators through 100.");
    return r;
  }
  function showRatio(q,printed,alternative) {
    const a=frac(q);
    return a.length<35 ? a :
      `<details><summary>${alternative||"Exact fraction"}</summary><span class="evidence">${a}</span></details><span class="print-math">${printed}</span>`;
  }
  const count = ([a,b],n) => {const d=a**BigInt(n); return (b**BigInt(n)+d-1n)/d;};
  const work = (r,n,m) => BigInt(r[1].toString(2).length*n)*m;
  const single = ([a,b]) => a===0n||a===b;
  function gridGap(r,n,m) {
    if (m===0n || r[0]===0n) return pair(1);
    if (r[0]===r[1]) return pair(0);
    if (work(r,n,m)>12000n) limit("Exact grid product exceeds the 12,000-bit display budget. Widen the window or request fewer rows.");
    return pow(invGap(pow(r,n)),m);
  }
  function table(caption,names,rows,mark=()=>false) {
    const head=names.map(h=>`<th scope="col">${h}</th>`).join("");
    const body=rows.map((r,i)=>`<tr${mark(r,i)?' class="marked"':""}>${r.map((c,j)=>j===0?`<th scope="row">${c}</th>`:`<td>${c}</td>`).join("")}</tr>`).join("");
    return `<div class="table-wrap${rows.length<=8?" compact-table":""}" role="region" aria-label="${text(caption)}" tabindex="0"><table><caption>${caption}</caption><thead><tr>${head}</tr></thead><tbody>${body}</tbody></table></div>`;
  }
  const note = (s,limited=false) => `<p class="note${limited?" limit":""}">${s}</p>`;
  const svg = (width,height,title,content) =>
    `<svg class="axes" viewBox="0 0 ${width} ${height}" role="img" aria-label="${text(title)}" xmlns="http://www.w3.org/2000/svg"><title>${text(title)}</title>${content}</svg>`;
  const tx = (x,y,s,color="#192b36",size=13,anchor="start") =>
    `<text x="${x}" y="${y}" font-size="${size}" fill="${color}" text-anchor="${anchor}" font-family="system-ui,sans-serif">${text(s)}</text>`;
  const rect = (x,y,width,height,fill,attr="") => `<rect x="${x}" y="${y}" width="${width}" height="${height}" fill="${fill}" ${attr}/>`;
  const line = (x,y,X,Y,color,attr="") => `<line x1="${x}" y1="${y}" x2="${X}" y2="${Y}" stroke="${color}" ${attr}/>`;
  const colors=["#244d88","#71426e","#126965"];
  const names=["W","S"];
  function cutDiagram(gaps) {
    return svg(400,106,"First-stage missing fractions for W and S. Each full track has length one.",
      tx(14,20,"First-stage gap",colors[2],14)+gaps.map((g,j)=>{
        const y=33+34*j, width=248*ratio(g);
        return tx(15,y+15,names[j],colors[j],15)+rect(43,y,248,18,"#dce4ea")+
          rect(43,y,width,18,colors[j],`data-gap-rule="${names[j]}"`)+
          tx(304,y+15,frac(g).length<=10?frac(g):"see table",colors[j],13);
      }).join(""));
  }
  function cut(data) {
    const c=readSize(data.c,"cut"), r=readSize(data.r,"size"), k=whole(data.k,"stages",1,4);
    if (single(c)) reject("A cut must be strictly between zero and one.");
    const stages=times(k,i=>({k:i+1,m:count(c,(i+1)**2)}));
    const rows=[],gaps=[];
    let symbolic=false;
    for (let s=0;s<2;s++) {
      let left=pair(1), leaves=0n, terms=[];
      for(const {k:j,m} of stages) {
        const n=j*j+s*j, load=mul(pair(m),pow(r,n));
        leaves+=m*BigInt(n);
        terms.push(`(1 − (${frac(r)})<sup>${n}</sup>)<sup>${m}</sup>`);
        if(single(r)||work(r,1,leaves)<=12000n) left=mul(left,gridGap(r,n,m));
        else { left=null; symbolic=true; }
        const term=terms.join(" × ");
        if (j===1) gaps.push(left);
        rows.push([`<b class="${s?"two":"one"}">${names[s]} · ${j}</b>`,n,m,leaves,showRatio(load,`${m} × (${frac(r)})<sup>${n}</sup>`),
          left?showRatio(left,term,"Expand fraction"):`<details><summary>Factored</summary>${term}</details><span class="print-math">${term}</span>`]);
      }
    }
    const sign=cmp(r,c), correct=sign<0n?0:sign===0n?1:2;
    let out=`<h3>${["Both leave a gap","Only W covers","Both cover"][correct]}</h3>`;
    out+=`<p>First form the lists at c = ${frac(c)}. The first stage has ${stages[0].m} blocks in each. W needs one success, S needs two. Substitute the supplied size ${frac(r)} only now.</p>`;
    out+=cutDiagram(gaps);
    out+=table("Keep the running gap separate from this stage’s sum",
      ["Rule · k","Width n","Blocks m","Copies so far","m r<sup>n</sup>","Gap so far"],rows);
    if (symbolic) out+=note("Unsupported expansion. The cumulative product exceeds the 12,000-bit budget. The factors, block sizes and theorem prediction remain exact.",true);
    out+=note(sign===0n?"At equality the W sum grows by at least one each stage. The S sum stays bounded by a geometric series. The first finite gaps alone cannot decide this.":
      r[0]===r[1]?"At rank one the first block is full. No series test is needed.":
      sign>0n?"Above the cut, even the S sum grows without bound. Both gaps tend to zero.":"Below the cut, both sums are bounded by convergent geometric sums. A positive gap survives.");
    return [correct,out];
  }
  function windowTrial(data) {
    const lo=readSize(data.lo,"low rank"),hi=readSize(data.hi,"high rank");
    const asked=whole(data.rows,"rows",1,4);
    if (cmp(lo,hi)>=0n) reject("Low must be strictly below high. A tie needs the other experiment.");
    const mid=mul(add(lo,hi),pair(1,2));
    let n=0, first=0, chosen=0, err="";
    const rows=[];
    try {
      while (chosen<asked) {
        if (++n>64) limit("The display stops at width 64. The existence proof has no such cutoff.");
        const m=count(mid,n), eps=pair(1,4*(2**chosen));
        const low=invGap(gridGap(lo,n,m)), highGap=gridGap(hi,n,m);
        const ok=cmp(low,eps)<=0n && cmp(highGap,eps)<=0n;
        rows.push([chosen,frac(eps),n,m,showRatio(low,`1 − (1 − (${frac(lo)})<sup>${n}</sup>)<sup>${m}</sup>`),
          showRatio(highGap,`(1 − (${frac(hi)})<sup>${n}</sup>)<sup>${m}</sup>`),ok?"Accept":'<span class="bad">Reject</span>']);
        if(ok) {first=first||n;chosen++;}
      }
    } catch(e) {
      if (!(e instanceof Unsupported) || !rows.length) throw e;
      err=e.message;
    }
    const title=first?`First passing width ${first}`:"Search incomplete";
    const out=`<h3>${title}</h3><p>Midpoint ${frac(mid)}. Each row must pass at both ends simultaneously. Keep the first width that does, then start above it.</p>`+
      table("Every trial in search order",["Row","Limit","Width","Count","Low response","High gap","Decision"],rows,r=>r[6]==="Accept")+
      (err?note("Unsupported further calculation. "+err,true):note("Accepted rows apply to both systems. Their low responses can sum to at most 1/2 over the entire infinite construction."));
    return [first?Math.min(2,first-1):null,out];
  }
  function ruler(data) {
    const [a,b,n]=[data.a,data.b,data.n].map(v=>whole(v,"tick",0,20));
    const trueCost=max0(Math.min(b,n)-Math.min(a,n));
    const rows=times(n+1,t=>{
      const x=max0(t-a), y=max0(t-b), d=max0(x-y);
      return [t,x,y,d,max0(y-x),trueCost-d,Math.abs(t-Math.min(b,n))];
    });
    const best=Math.max(...rows.map(r=>r[3])),reverse=Math.max(...rows.map(r=>r[4]));
    check(best===trueCost&&rows.every(r=>r[5]>=0&&r[5]<=r[6]),"Invalid ruler certificate");
    const scale=Math.max(1,a,b,n), pos=x=>35+332*x/scale;
    const chart=svg(402,135,"Ticks increase to the right. X at "+a+", Y at "+b+", floor at "+n+".",
      line(35,68,367,68,"#65788f",'stroke-width="2"')+
      times(scale+1,j=>line(pos(j),62,pos(j),74,"#65788f")).join("")+
      line(pos(n),47,pos(n),87,colors[2],'stroke-width="2" stroke-dasharray="3 3"')+
      tx(pos(n),129,"n = "+n,colors[2],12,"middle")+
      `<circle cx="${pos(a)}" cy="54" r="6" fill="${colors[0]}"/>`+
      rect(pos(b)-6,78,12,12,colors[1])+tx(pos(a),35,"X "+a,colors[0],14,"middle")+
      tx(pos(b),109,"Y "+b,colors[1],14,"middle"));
    return [Math.min(2,best),`<h3>X to Y gives ${best}. Y to X gives ${reverse}.</h3>`+chart+
      `<p>After stopping at ${n}, X reads ${Math.min(a,n)} and Y reads ${Math.min(b,n)}. A test at tick ${Math.min(b,n)} matches the visible Y.</p>`+
      table("Costs to each tick",["t","X","Y","X over Y","Y over X","Shortfall","Two-way error bound"],rows,row=>row[0]===Math.min(b,n))+
      note(`The largest raw differences are ${best} and ${reverse}. The full line before stopping gives ${max0(b-a)} and ${max0(a-b)}.`)];
  }

  function stackDiagram(x,y,v) {
    const high=Math.max(...x,...y,v,1), size=125/high, y0=169, top=y0-v*size;
    const stack=(row,i)=>{
      const left=43+i*202;
      return tx(left+51,20,`${i?"Y":"X"} (${row.join(", ")})`,colors[i],15,"middle")+
        times(2,j=>{
          const k=row[j], start=left+52*j;
          return rect(start,y0-size*high,52,size*high,"#fff",'stroke="#a5b5c5"')+
            rect(start,y0-size*k,52,size*k,i?"#f1e7f0":"#e9eff6",
              `stroke="${colors[i]}" stroke-width="2" ${i?'stroke-dasharray="5 3"':''}`)+
            times(k,r=>tx(start+26,y0-size*(r+.5)+4,r<v?"½":"×",r<v?colors[i]:"#8e3043",13,"middle")).join("")+
            times(high+1,r=>line(start,y0-r*size,start+52,y0-r*size,"#65788f",'stroke-opacity=".6"')).join("");
        }).join("");
    };
    return svg(390,203,"X and Y stacks. Each cross costs half outside ceiling "+v+".",
      stack(x,0)+stack(y,1)+line(16,top,375,top,colors[2],'stroke-width="2.6"')+
      tx(196,194,"Ceiling "+v+"   ·   × counts half above the line",colors[2],13,"middle"));
  }

  // In this finite model the charge at the empty test fixes the total number
  // of squares. Enumerate every split of it, without using the hidden heights.
  function compatibleDrawings(tests,cx,cy,cost,limits) {
    function possible(row) {
      const total=row[0];
      return times(total+1,i=>[i,total-i]).filter(h=>tests.every((t,j)=>cost(h,t)===row[j]));
    }
    const xs=possible(cx), ys=possible(cy);
    check(xs.length>0&&ys.length>0,"Missing compatible drawings");
    const pairs=xs.flatMap(x=>ys.map(y=>({x,y,f:cost(x,y),r:cost(y,x)})));
    pairs.sort((a,b)=>a.f-b.f);
    const low=pairs[0],high=pairs.at(-1);
    check(pairs.every(t=>limits[0]<=t.f&&t.f<=limits[1]&&limits[2]<=t.r&&t.r<=limits[3]),"Inconsistent possible cost");
    const witness=t=>`X = (${t.x.join(", ")}), Y = (${t.y.join(", ")}) gives ${half(t.f)} from X to Y and ${half(t.r)} in reverse.`;
    const answer=low.f===high.f?
      `The two costs are fixed. ${witness(low)}`:
      `The costs can change without changing a single test. ${witness(low)} ${witness(high)}`;
    return `<p class="compatible"><strong>Same readings, how many drawings?</strong> Compatible pairs = ${pairs.length}. ${answer}</p>
      <p class="smallprint">The empty test tells us the total number of squares in each drawing. Try every split between the two columns and keep all that give the same readings. Extra squares can sit only on columns that reach the ceiling. This finite check allows every nonnegative height, even above the entry limit. It uses the two-column model.</p>`;
  }
  function ceiling(data) {
    const [a,b,c,d,v]=[data.a,data.b,data.c,data.d,data.v].map(z=>whole(z,"stack height",0,8));
    const x=[a,b],y=[c,d];
    const cost=([l,r],[u,t])=>max0(l-u)+max0(r-t);
    const tests=times(v+1,i=>times(v+1,j=>[i,j])).flat();
    const cx=tests.map(t=>cost(x,t)),cy=tests.map(t=>cost(y,t));
    const ex=cx.at(-1),ey=cy.at(-1);
    const best=(s,r,clean=0)=>Math.max(0,...s.map((e,i)=>e-r[i]+clean));
    const dx=best(cx,cy),dy=best(cy,cx),ux=best(cx,cy,ey),uy=best(cy,cx,ex);
    const lower=u=>max0(u-Math.min(ex,ey));
    const iv=u=>lower(u)===u?half(u):`[${half(lower(u))}, ${half(u)}]`;
    const actualX=cost(x,y),actualY=cost(y,x);
    check(lower(ux)<=actualX && actualX<=ux && lower(uy)<=actualY && actualY<=uy,"Inconsistent interval");
    // Recover the clipped Y from the numerical row and the mutual test costs.
    const scores=tests.map((u,i)=>best(tests.map(t=>cost(u,t)),cy,ey)+cy[i]-ey);
    const winner=scores.indexOf(0), q=tests[winner];
    check(winner>=0 && scores.every((s,i)=>s===cost(q,tests[i])+cost(tests[i],q)),"Incorrect recovery score");
    const pairName=t=>"("+t.join(", ")+")";
    const rows=tests.map((t,i)=>[pairName(t),half(cx[i]),half(cy[i]),half(max0(cx[i]-cy[i])),
      half(max0(cy[i]-cx[i])),half(cy[i]-ey),half(max0(cx[i]-cy[i]+ey)),half(scores[i])]);
    const out=`<h3>${dx||dy?"The profiles differ":"Every test gives the same two costs"}</h3>`+
      stackDiagram(x,y,v)+
      `<p>The largest test (${v}, ${v}) measures excess. X pays ${half(ex)} and Y pays ${half(ey)}. Removing these charges leaves the costs of the clipped pieces.</p>`+
      table("What the readings tell us",["Direction","Raw maximum","Adjusted interval","Direct count"],
        [["X over Y",half(dx),iv(ux),half(actualX)],["Y over X",half(dy),iv(uy),half(actualY)]])+
      note(`The test ${pairName(q)} scores zero, so it is the visible part of Y. ${ex*ey===0?"At least one stack pair fits. Both answers are fixed.":"Both extend outside. The direct count uses the drawings you entered. Does the profile force this answer?"}`)+
      (ex*ey===0?"":compatibleDrawings(tests,cx,cy,cost,[lower(ux),ux,lower(uy),uy]))+
      `<p>Score a candidate U by adding its cleaned Y charge to the largest positive difference of U’s costs over the cleaned Y costs. This uses the mutual costs of the tests. Zero means an exact match.</p>`+
      (rows.length>9?"<details><summary>Inspect all "+rows.length+" tests</summary>":"")+
      table("One half per square",["Test","X","Y","Raw X−Y","Raw Y−X","Clean Y","X−clean Y","Score"],rows,(_,i)=>i===winner)+
      (rows.length>9?"</details>":"")+
      '<p class="smallprint">All differences stop at zero. The marked row has score zero.</p>';
    return [Number(dx>0)+2*Number(dy>0),out];
  }
  function patches(data) {
    const n=whole(data.n,"last step",1,8),w=whole(data.w,"ceiling",0,8);
    if (w>n) limit("Choose a ceiling at most N to inspect one of the constructed levels.");
    if (!["nested","separate"].includes(data.mode)) reject("Choose a placement.");
    const nested=data.mode==="nested";
    const den=times(n,i=>(i+1)*2**(i+1));
    const size=den.reduce((a,b)=>a/gcd(a,b)*b,1);
    const cells=new Uint8Array(size),rows=[];
    let used=0,previous=0,area=0,above=0;
    den.forEach((d,i)=>{
      const j=i+1, len=size/d, from=nested?0:used;
      cells.fill(j,from,from+len);
      used+=len;
      area=0; above=0;
      for (let height of cells) {area+=height;above+=max0(height-w);}
      rows.push([j,"1/"+d,"1/"+2**j,frac(pair(area-previous,size)),frac(pair(area,size)),frac(pair(above,size))]);
      previous=area;
    });
    const budget=size-size/2**n;
    const low=w<n?size/den[w]:0;
    check(area<=budget && low<=above && above<=size/2**w-size/2**n,"Patch bound failed");
    const step=130/n;
    let shapes="";
    for(let index=0; index<size;) {
      let stop=index+1;
      while(stop<size&&cells[stop]===cells[index]) stop++;
      const left=35+336*index/size,width=336*(stop-index)/size,h=cells[index];
      if(h) shapes+=rect(left,158-step*h,width,step*h,nested?colors[0]:colors[1],`data-height="${h}"`);
      index=stop;
    }
    const drawing=svg(398,194,`${n} strips, ${nested?"nested":"on separate columns"}, total charge ${frac(pair(area,size))}.`,
      rect(35,28,336,130,"#fff",'stroke="#65788f"')+shapes+
      times(n,j=>tx(21,158-step*(j+1)+4,j+1,"#192b36",12,"middle")+
        line(35,158-step*(j+1),371,158-step*(j+1),"#65788f",'stroke-opacity=".5"')).join("")+
      line(31,158-step*w,375,158-step*w,"#126965",'stroke-width="3" stroke-dasharray="6 3"')+
      tx(35,181,"0")+tx(371,181,"1","#192b36",13,"end")+tx(203,182,"Width · ceiling "+w+" dashed",colors[2],13,"middle"));
    let out=`<h3>Used ${frac(pair(area,size))} of a unit. Reserved ${frac(pair(budget,size))}.</h3>`+drawing+
      `<p>Divide the strip into ${size} equal columns. The top of each column records the highest lift there. We counted ${area} filled cells and ${above} above level ${w}. Thin strips may be smaller than a pixel.</p>`+
      table("Finite lifts",["Level","Width","Reserved","Added","Total","Above "+w],rows)+
      `<p>A future step at level ${n+1} has width 1/${(n+1)*2**(n+1)}. Even that one piece must cross height ${n}. The remaining budget is 1/${2**n}.</p>`;
    out+=nested?note(`For the infinite nested construction the loss above ${w} is between 1/${(w+1)*2**(w+1)} and ${frac(pair(1,2**w))}. The displayed finite area may be smaller. No finite stack establishes the limit.`):
      note("Unused ground spends the full finite reservation. The arithmetic proof uses nesting on a single path. This placement tests which assumption matters.");
    return [area===budget?0:1,out];
  }

  function prime(value) {
    const p=whole(value,"prime",0,97);
    if (p<2) reject("Choose a prime. Zero and one are not prime.");
    for (let i=2;i*i<=p;i++) if (p%i===0) reject(`${p} is composite. Try a prime such as 3, 5 or 7.`);
    return p;
  }
  function multiplier(value) {
    const z=whole(value,"multiplier",-1000000,1000000);
    if(!z) reject("Zero is not a legal multiplier. Its valuation has no finite maximum.");
    return z;
  }
  function menuInput(data) {
    const p=prime(data.p);
    const s=data.list.trim();
    if(s && !/^[+-]?\d+(?:(?:\s*,\s*|\s+)[+-]?\d+)*$/.test(s)) reject("Separate whole numbers with single commas or spaces. Do not leave a blank item.");
    const menu=s?s.split(/[\s,]+/).map(multiplier):[];
    if(menu.length>16) limit("Up to 16 menu entries are supported.");
    const probe=multiplier(data.probe);
    return {p,menu,probe};
  }
  function valuation(z,p) {
    let v=0;
    check(z!==0,"Valuation requires a nonzero input");
    while (z%p===0) { z/=p; v++; }
    return v;
  }
  function clock(m,z,p) {
    // Count the zero fibre and the image in separate passes.
    if (m>1000000) return null;
    const d=z%m;
    let kernel=0;
    for(let i=0;i<m;i++) if((i*d)%m===0) kernel++;
    const image=new Uint8Array(m);
    let size=0;
    for(let i=0;i<m;i++) {
      const y=((i*d)%m+m)%m;
      if(!image[y]) { image[y]=1;size++; }
    }
    const index=m/size;
    check(kernel===gcd(m,Math.abs(z)) && Number.isInteger(index),"Clock count inconsistent");
    return {kernel,size,index,k:valuation(kernel,p),j:valuation(index,p)};
  }
  function menuRun(data) {
    const {p,menu,probe}=menuInput(data);
    const cap=Math.max(0,...menu.map(z=>valuation(z,p)));
    const first=p**(cap+2), near=p**(cap+1);
    const predicted=data.predict.trim()?whole(data.predict,"predicted power",1,Number.MAX_SAFE_INTEGER):null;
    const list=[...new Set([...menu,probe,near,first])];
    const counts=[], results=[];
    const large=first>1000000;
    for (const z of list) {
      const v=valuation(z,p), pair=[];
      for (const [i,m] of [near,first].entries()) {
        const val=Math.min(cap+1+i,v), c=clock(m,z,p);
        if(c) {
          check(c.k===val&&c.j===val,"Clock disagrees with the formula");
          counts.push([z,i?"B":"A",m,c.kernel,c.size,c.index]);
          pair.push(`(${c.k}, ${c.j})`);
        } else pair.push(`(${val}, ${val})*`);
      }
      results.push([z,v,...pair,"(0, 0)","(0, 0)"]);
    }
    const result=Number(valuation(probe,p)>cap+1);
    let out=`<h3>Depths ${cap+1} and ${cap+2}. First separating power ${first}.</h3>`+
      `<p>Menu valuations at ${p} are ${menu.length?menu.map(z=>valuation(z,p)).join(", "):"absent"}. The cap is ${cap}. The extra question at ${probe} ${result?"separates":"does not separate"} this pair. The multiplier ${near} still gives the same readings.</p>`;
    if(predicted!==null) {
      const exponent=valuation(predicted,p);
      out+=note(predicted===first?"Your forecast of "+first+" is exact.":
        p**exponent!==predicted?"Your forecast is not a power of "+p+". Compare adjacent exponents.":
        predicted<first?"That power is too early. The exponents still agree.":
        "That power works, but the records already differ at "+first+".");
    }
    if(large) out+=note("Unsupported enumeration above 1,000,000 clock positions. A star marks an exact formula prediction only. No enumerated result is claimed for that clock.",true);
    out+=table("Readings in exponents · (kernel, image loss)",["Multiplier","Factors","<b class='one'>Original A</b>","<b class='two'>Original B</b>","Rebuilt A","Rebuilt B"],results,r=>r[0]===probe);
    if(counts.length) out+=table("Independent finite counts",["Multiplier","Clock","Positions","To zero","Outputs","Index"],counts,r=>r[0]===probe);
    out+=note("The zero entries for rebuilt groups use bijectivity on covered points. They are theorem values. The clock models the extra summand of an original group only.");
    const steps=times(cap+3,i=>{
      const k=i+1;
      return [k,p**k,Math.min(k,cap+1),Math.min(k,cap+2),k];
    });
    out+=`<details><summary>Ask powers until the first shortfall</summary>${table("Compare the first reading with the exponent",["Exponent","Power","Original A","Original B","Uncapped"],steps)}
      <p>A stops at exponent ${cap+2}. B needs one more step, exponent ${cap+3}. An always-uncapped reply never stops the search.</p></details>`;
    return [result,out];
  }
  function points(data) {
    const lines=data.rows.trim().split(/\s+/), n=lines.length;
    if(n>8) limit("Up to eight rows are supported.");
    if(lines.some(s=>s.length!==n||!/^[01]+$/.test(s))) reject("Use a square of zeros and ones. For three rows each needs three bits.");
    const diag=lines.map((s,i)=>s[i]).join(""), flip=lines.map((s,i)=>1-Number(s[i])).join("");
    const prediction=data.bits.trim();
    if(prediction&&(!/^[01]+$/.test(prediction)||prediction.length!==n))
      reject("Predict one bit per row or leave the forecast blank.");
    const disagreement=[...prediction].findIndex((v,i)=>v!==flip[i]);
    const verdict=prediction?(disagreement<0?"Your string agrees.":"Recheck the diagonal in row "+(disagreement+1)+"."):"Compare your written prediction.";
    check(!lines.includes(flip),"Diagonal did not change");
    const rows=lines.map((s,i)=>[i+1,...[...s].map((v,k)=>i===k?`<b class="two">[${v}]</b>`:v),flip[i]]);
    const out=`<h3>Missing subset ${flip}</h3><p>The diagonal ${diag} changes to ${flip}. The new subset disagrees with every given row at that row’s own position. ${verdict}</p>`+
      table("Brackets mark the diagonal",["Row",...times(n,i=>i+1),"New bit"],rows)+
      note("The covered pair preserves all the marked measurements. The number of original points can differ. The finite table illustrates the diagonal step only.");
    return [0,out];
  }

  const experiments={cut,window:windowTrial,ruler,ceiling,patches,menu:menuRun,points};
  const resets=[];
  function historyFor(section,initial,draw) {
    const buttons=all(section,"[data-do]").filter(b=>!b.closest(".challenge")||section===b.closest(".challenge"));
    let entries=[initial], index=0, dirty=false;
    const sync=()=>{
      for(const button of buttons) {
        if(button.dataset.do==="undo") button.disabled=!dirty&&index===0;
        if(button.dataset.do==="redo") button.disabled=dirty||index===entries.length-1;
      }
    };
    const show=()=>{dirty=false;draw(entries[index]);sync();};
    const reset=()=>{entries=[initial];index=0;show();};
    resets.push(reset);
    const commit=item=>{
      entries=entries.slice(0,index+1);
      entries.push(item);
      if(entries.length>41) entries.splice(1,1);
      index=entries.length-1;
      show();
    };
    const actions={
      reset,
      undo(){if(!dirty)index=Math.max(0,index-1);show();},
      redo(){if(!dirty)index=Math.min(entries.length-1,index+1);show();}
    };
    for (const b of buttons) {
      const fn=actions[b.dataset.do];
      if(fn) b.addEventListener("click",fn);
    }
    show();
    return {commit,edit(){dirty=true;sync();}};
  }
  function startBoard() {
    const section=document.getElementById("question");
    const note=el(section,"#gap-note"),buttons=all(section,"[data-gap]");
    const board=el(section,".start-board"),initial=board.innerHTML;
    const first=el(section,".first-hand svg");
    const choices={
      "0":"The right column would fill the square, but it misses the first domino completely. Reject this placement. A fresh overlap needs one cell.",
      "1/2":"Repeated cells leave a half empty. The overlap is two cells. Reject the repeat and try a row.",
      "1/4":"Yes. A row overlaps one of the four cells. It adds one cell, leaving one quarter empty."
    };
    const log=historyFor(section,null,value=>{
      buttons.forEach(b=>b.setAttribute("aria-pressed",String(b.dataset.gap===value)));
      note.dataset.kind=value==="1/4"?"yes":value?"retry":"";
      note.textContent=value?choices[value]:"Diagonals are illegal. You may turn the domino.";
      section.classList.toggle("answered",Boolean(value));
      if(!value) {board.innerHTML=initial;return;}
      const drawing=first.cloneNode(true);
      drawing.removeAttribute("aria-labelledby");
      drawing.setAttribute("aria-label","Repeat leaves half of the square empty. A fresh placement leaves a quarter.");
      all(drawing,"[id]").forEach(node=>node.removeAttribute("id"));
      board.replaceChildren(drawing);
    });
    buttons.forEach(b=>b.addEventListener("click",()=>log.commit(b.dataset.gap)));
  }
  function sealedPiece() {
    const box=el(document,".challenge");
    const cases=[[1,2],[4,9],[2,3],[1,1],[0,1],[2,4]];
    const initial={k:0,asked:[false,false],bet:null};
    const queries=all(box,"[data-query]"), bets=all(box,"[data-bet]");
    const names=["below","equal","above"];
    let state;
    const log=historyFor(box,initial,item=>{
      state=item;
      const {k,asked,bet}=state,[a,b]=cases[k],answers=[2*a>=b,2*a>b];
      const bits=asked.map((yes,i)=>yes?answers[i]:null);
      const possible=[0,1,2].filter(i=>(bits[0]===null||bits[0]===(i>=1)) &&
        (bits[1]===null||bits[1]===(i>1)));
      const shown=bits.map((v,i)=>(i?"S":"W")+" · "+(v===null?"unasked":v?"yes":"no"));
      el(box,".readings").textContent="Piece "+(k+1)+" of "+cases.length+" — "+shown.join(" / ");
      const known=possible.length===1, concluded=bet!==null&&known;
      let message=asked.some(Boolean)?"What follows from these replies?":"Ask about the weak or the strict list.";
      if(bet!==null) {
        if(known) {
          message=(bet===possible[0]?"Correct. ":"Look again. ")+"The only possible comparison is “"+names[possible[0]]+
            "”. The piece was "+a+"/"+b+". You spent "+asked.filter(Boolean).length+" of two questions.";
        } else {
          message=(bet===3?"Correct. The answers ":"Too early. The answers ")+possible.map(i=>"“"+names[i]+"”").join(" and ")+
            " are both still possible. Ask the other question.";
        }
      }
      el(box,".decision").textContent=message;
      queries.forEach((q,i)=>q.disabled=asked[i]||concluded);
      bets.forEach((button,i)=>{
        button.disabled=concluded||!asked.some(Boolean);
        button.setAttribute("aria-pressed",String(bet===i));
      });
    });
    queries.forEach((q,i)=>q.addEventListener("click",()=>{
      const asked=state.asked.slice();asked[i]=true;
      log.commit({...state,asked,bet:null});
    }));
    bets.forEach((q,bet)=>q.addEventListener("click",()=>log.commit({...state,bet})));
    el(box,'[data-do="next"]').addEventListener("click",()=>log.commit({...initial,k:(state.k+1)%cases.length}));
  }
  function initBench(key,calculate) {
    const section=document.getElementById(key);
    const fields=all(section,"input,select");
    const read=()=>Object.fromEntries(fields.map(f=>[f.name,f.value]));
    const result=el(section,".result"),status=el(section,".status"),guess=el(section,'[name="guess"]');
    const initial={data:read(),checked:false};
    const statusText=(s,k="")=>{status.textContent=s;status.dataset.kind=k;};
    function clear() {
      section.classList.remove("answered");
      if(key==="menu") {
        el(section,".timing").classList.remove("turned");
        el(section,"[data-do=turn]").setAttribute("aria-expanded","false");
      }
      result.replaceChildren();
      statusText("Choose a prediction, then check it.");
    }
    function warn(e) {
      if(e instanceof Invalid) statusText("Invalid input. "+e.message,"error");
      else if(e instanceof Unsupported) statusText("Unsupported calculation. "+e.message,"unsupported");
      else {
        statusText("The calculation stopped. Follow the hand check below.","error");
        section.classList.add("answered");
        throw e;
      }
    }
    function draw({data,checked}) {
      for(const f of fields) f.value=data[f.name];
      clear();
      if(!checked)return;
      try {
        const [truth,output]=calculate(data);
        let message;
        if(truth===null) message="No decision within this calculator’s budget.";
        else if(data.guess==="own") message="Compare your written prediction with the calculation.";
        else {
          const question=key==="points"?"catalogue prediction":key==="menu"?"extra multiplier prediction":"prediction";
          message=(String(truth)===data.guess?"Your "+question+" agrees. ":"Check your "+question+". ")+
            "The answer is “"+guess.options[truth+1].text+"”.";
        }
        const summary=fields.map(f=>{
          const caption=f===guess?"Prediction":f.name==="predict"?"First power forecast":f.name==="bits"?"Bit forecast":f.labels[0].textContent;
          const value=f.tagName==="SELECT"?f.selectedOptions[0].textContent:f.value.trim();
          return text(caption)+" = "+text(value||(["bits","predict"].includes(f.name)?"on paper":"empty"));
        }).join(" · ");
        result.innerHTML=`<p class="snapshot">${summary}</p>`+output;
        statusText(message,truth===null?"unsupported":"ok");
        section.classList.add("answered");
      } catch(e) {warn(e);}
    }
    const log=historyFor(section,initial,draw);
    const pending=data=>log.commit({data:{...data,guess:""},checked:false});
    el(section,'[data-do="hand"]').addEventListener("click",()=>{
      section.classList.add("answered");
      el(section,".hand").focus();
    });
    const run=()=>{
      if(!guess.value) {
        clear();
        statusText("Choose a prediction or record one on paper first.","error");
        guess.focus();
        return;
      }
      log.commit({data:read(),checked:true});
    };
    for(const f of fields) {
      const change=()=>{clear();log.edit();
        if(f!==guess && !["bits","predict"].includes(f.name)) {
          guess.value="";
          if(key==="menu") el(section,"[name=predict]").value="";
          if(key==="points") el(section,"[name=bits]").value="";
        }
        if(guess.value) statusText("Prediction recorded. Check it when ready.");};
      f.addEventListener("input",change);
      if(f.tagName==="SELECT") f.addEventListener("change",change);
      if(f.tagName==="INPUT") f.addEventListener("keydown",e=>{
        if(e.key==="Enter"){e.preventDefault();run();}
      });
    }
    el(section,'[data-do="run"]').addEventListener("click",run);
    el(section,'[data-do="preset"]').addEventListener("click",()=>pending(practice[key]));
    for(const b of all(section,"[data-delta]")) b.addEventListener("click",()=>{
      const data=read();
      try {
        const next=whole(data.v,"ceiling",0,8)+Number(b.dataset.delta);
        if(next<0) reject("A ceiling cannot be negative.");
        if(next>8) limit("This drawing supports ceilings up to 8.");
        pending({...data,v:String(next)});
      } catch(e) {clear();log.edit();warn(e);}
    });
    if(key==="menu") el(section,"[data-do=turn]").addEventListener("click",event=>{
      const expanded=el(section,".timing").classList.toggle("turned");
      event.currentTarget.setAttribute("aria-expanded",String(expanded));
    });
    if(key==="menu") el(section,'[data-do="announce"]').addEventListener("click",()=>{
      const data=read();
      try {
        const {menu,probe}=menuInput(data);
        if(menu.includes(probe)) reject("That multiplier is already announced. Enter a different one.");
        if(menu.length===16) limit("Adding an extra entry would exceed 16.");
        pending({...data,list:[...menu,probe].join(" "),predict:""});
        statusText("A new pair will be chosen. Predict again before counting. Undo returns to the previous pair.");
      } catch(e) {clear();log.edit();warn(e);}
    });
  }

  // Keep the static worksheet until all controls and all input presets are usable.
  try {
    if (typeof BigInt!=="function" || typeof practice!=="object") return;
    startBoard();
    sealedPiece();
    for(const [key,calculate] of Object.entries(experiments)) {
      check(practice[key],"Missing input example");
      initBench(key,calculate);
    }
    el(document,".rail .reset").addEventListener("click",()=>{
      resets.forEach(reset=>reset());
      location.hash="question";
      document.getElementById("question").focus();
    });
    // Print the full test and search tables. Preserve the reader's choices afterwards.
    let closed=[];
    window.addEventListener("beforeprint",()=>{
      closed.push(...all(document,".result > details:not([open])"));
      closed.forEach(t=>{t.open=true;});
    });
    window.addEventListener("afterprint",()=>{
      closed.forEach(t=>{t.open=false;});
      closed=[];
    });
    document.documentElement.classList.add("ready");
  } catch (error) {
    document.documentElement.classList.remove("ready");
    console.error(error);
  }
})();
