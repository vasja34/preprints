"use strict";
(() => {
  const get = id => document.getElementById(id);
  const fields = [...document.querySelectorAll(".live input, .live select")];
  const snapshot = () => Object.fromEntries(fields.map(field => [field.id, field.value]));
  const defaults = snapshot();
  function put(id, text, error = false) {
    get(id).textContent = text;
    get(id).dataset.error = String(error);
  }
  function restore(state) {
    for (const f of fields) f.value = state[f.id] ?? defaults[f.id];
    draw();
  }
  function keep() {
    const state = snapshot();
    if (JSON.stringify(history.state) !== JSON.stringify(state))
      history.pushState(state, "", location.href);
  }
  function change(state) {
    restore({...snapshot(), ...state});
    keep();
  }
  function integer(id, lo, hi) {
    const raw = get(id).value;
    if (!/^\d+$/.test(raw) || +raw < lo || +raw > hi) return NaN;
    return +raw;
  }
  function drawing(id, description, markup) {
    const svg = get(id);
    svg.setAttribute("aria-label", description);
    svg.innerHTML = markup;
  }
  // Fractions stay exact until coordinates or a marked decimal are requested.
  function fraction(n,d=1) {
    if (typeof n === 'object') return n;
    n=BigInt(n); d=BigInt(d);
    if (d===0n) throw RangeError('Zero denominator');
    if (d<0n) { n=-n; d=-d; }
    let g=n<0n?-n:n, b=d;
    while (b) [g,b]=[b,g%b];
    return {n:n/g, d:d/g,
      toString(){return this.d===1n?String(this.n):this.n+'/'+this.d;},
      valueOf(){return Number(this.n)/Number(this.d);}
    };
  }
  const add=(...terms)=>terms.map(x=>fraction(x)).reduce((x,y)=>fraction(x.n*y.d+y.n*x.d,x.d*y.d));
  const mul=(...terms)=>terms.map(x=>fraction(x)).reduce((x,y)=>fraction(x.n*y.n,x.d*y.d));
  const sub=(x,y)=>add(x,mul(-1,y));
  function div(x,y) {
    const a=fraction(y);
    return mul(x,fraction(a.d,a.n));
  }
  const sq=x=>mul(x,x);
  const cube=x=>mul(x,x,x);
  const le=(x,y)=>sub(x,y).n<=0n;
  const max=(x,y)=>le(x,y)?y:x;
  const sci=x=>Number(x).toExponential(3).replace('e-',' × 10⁻').replace(/⁻(\d+)$/,(_,digits)=>'⁻'+[...digits].map(d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join(''));
  const four=fraction(1,4);
  function table(id, headers, rows, caption) {
    const el=document.createElement('table');
    el.createCaption().textContent=caption;
    const head=el.createTHead().insertRow();
    for (const label of headers) {
      const cell=document.createElement('th');
      cell.scope='col';cell.textContent=label;head.appendChild(cell);
    }
    const body=el.createTBody();
    for (const values of rows) {
      const row=body.insertRow();
      for(const x of values) row.insertCell().textContent=String(x);
    }
    get(id).replaceChildren(el);
  }
  const mark=(x,y,s,color='#192b36',anchor='middle',size=12)=>`<text x="${x}" y="${y}" font-size="${size}" text-anchor="${anchor}" fill="${color}">${s}</text>`;
  const line=(x,y,u,v,color='#c6d2d5',w=1,dash='')=>`<path d="M${x} ${y} L${u} ${v}" fill="none" stroke="${color}" stroke-width="${w}"${dash?' stroke-dasharray="'+dash+'"':''}/>`;
  const dot=(x,y,r,fill,stroke=fill,w=1)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${fill}" stroke="${stroke}" stroke-width="${w}"/>`;
  const teal='#116660', navy='#184e70', red='#953e2b';
  function bad(reason, status, blanks) {
    put(status,reason,true);
    for (const id of blanks) {
      const el=get(id);
      if (el.tagName.toLowerCase()==='svg') drawing(id,reason,'');
      else el.replaceChildren();
    }
  }
  function value(x,y) {
    const v=Math.min(x,y),u=Math.max(x,y),a=3/8,b=5/8;
    if (u>=b && v>a) return v+u-1+value(1-u,1-v);
    if (v<=a) {
      const t=v<=.25?Math.sqrt(v):v+.25;
      const k=v<=.25?t-v/3:.5-Math.exp(-8*(v-.25))/12;
      return v-Math.max(0,t-u)*k;
    }
    const k=.5-1/(12*Math.E);
    return a-k/4+(u+v-2*a)*k+4*(1-2*k)*(v-a)*(u-a);
  }
  function map() {
    const i=integer('cutX',0,16),j=integer('cutY',0,16);
    if(!Number.isFinite(i+j))return bad('Both cuts require whole numbers from 0 through 16.','answer',['position','map','marginNote']);
    const side=Math.min(i,j),far=Math.max(i,j),inside=side>=6&&far<=10;
    const hole=side===6&&far===10,corner=side===far&&(side===6||far===10);
    const center=i===8&&j===8;
    const kind=!inside?'Outside':hole?'Hollow corner':corner?'Diagonal corner':side===6||far===10?'Open edge':'Interior';
    const power={'Interior':'2/3','Diagonal corner':'2/9','Open edge':'1/3'}[kind];
    const minimum=center?'3/8 + 1/(96e)':i===1&&j===1?'5/256':hole?'3/8':'about '+value(i/16,j/16).toFixed(7);
    put('position',center?'Both cuts at one half':kind+' · ('+String(fraction(i,16))+', '+String(fraction(j,16))+')');
    put('answer',(power?'One page. ':'Many pages. ')+'The minimum is '+minimum+'. '+
      (power?'The uniform error has exponent '+power+'.':'Exact equality still leaves a choice.'));
    put('marginNote',!power?(hole?'Every legal page has to fill this entire smaller group. That leaves no test of the rest of the page.':'A second page can change near a diagonal corner while leaving this test unchanged. At a margin the entry is fixed already.'):
      'At this fixed '+kind.toLowerCase()+' point the worst global error has order ε^('+power+'). '+(power==='2/3'?'Dividing the tolerance by eight divides the power by four.':power==='1/3'?'Dividing the tolerance by eight divides the power by two.':'Dividing the tolerance by 512 divides the power by four.')+' The theorem gives orders, not exact error bars.');
    const paper='#112f40',light='#f8f4ea',mint='#a2ead5',gold='#ffcd75';
    let s=`<rect x="28" y="12" width="176" height="176" fill="#193e50" stroke="#89acb7"/>`;
    for(let a=1;a<16;a++) {
      const c=a%4?'#254a59':'#447081';
      s+=line(28+11*a,12,28+11*a,188,c)+line(28,12+11*a,204,12+11*a,c);
    }
    for(let a=0;a<=16;a+=4) s+=mark(28+11*a,204,a,light)+mark(19,192-11*a,a,light,'end');
    s+=line(28,188,204,12,'#86aab1',1,'3 5');
    s+=line(138,78,215,51,'#a2c7c9',1,'4 4')+line(138,122,215,140,'#a2c7c9',1,'4 4');
    s+=mark(292,22,'Central square',light,'middle',13)+mark(292,189,'6/16 to 10/16',light);
    for (const [x,y,h] of [[94,78,44],[240,42,104]]) {
      s+=`<rect x="${x}" y="${y}" width="${h}" height="${h}" fill="#155d60" stroke="${mint}" stroke-width="2"/>`;
      for(let a=1;a<4;a++)s+=line(x+h*a/4,y,x+h*a/4,y+h,'#428586')+line(x,y+h*a/4,x+h,y+h*a/4,'#428586');
      s+=dot(x,y,4,paper,light,1.8)+dot(x+h,y+h,4,paper,light,1.8)+dot(x,y+h,3.8,mint)+dot(x+h,y,3.8,mint);
    }
    for (let a=6;a<=10;a+=2) s+=mark(240+26*(a-6),164,a,light)+mark(230,150-26*(a-6),a,light,'end');
    const sel=(x,y)=>dot(x,y,8,'none',gold,2.4)+dot(x,y,1.7,gold);
    if(inside)s+=sel(240+26*(i-6),146-26*(j-6));
    s+=sel(28+11*i,188-11*j);
    drawing('map',`Cuts ${i} and ${j} in sixteenths. ${kind}. ${power?'One page, exponent '+power:'Many sharp pages'}. The central square covers six through ten in both directions except the two crossed corners.`,s);
  }

  function carry() {
    const i=integer('px',6,10), j=integer('py',6,10), d=integer('surplus',0,99);
    if (!Number.isFinite(i+j+d))return bad('Use cuts from 6 through 10 and a whole excess from 0 through 99.','carried',['travel']);
    const x=58+(i-6)*48,y=212-(j-6)*48;
    const X=i<8?250:58,Y=j<8?20:212;
    const p=fraction(2,2+Math.abs(i-8)),q=fraction(2,2+Math.abs(j-8));
    const one=mul(d,p),two=mul(one,q),blocked=Math.abs(i-j)===4;
    put('carried',blocked&&d>0?'Impossible. At this hollow corner the smaller margin is full. The excess must be zero.':
      `${d} × ${p} = ${one} on the middle column. Then ${one} × ${q} = ${two} at the center. These are lower bounds.`,blocked&&d>0);
    let s=`<rect x="58" y="20" width="192" height="192" fill="#e7f1f1" stroke="${navy}"/>`;
    for(let k=0;k<5;k++){
      if(k>0&&k<4)s+=line(58+k*48,20,58+k*48,212)+line(58,20+k*48,250,20+k*48);
      s+=mark(58+k*48,232,k+6)+mark(45,216-k*48,k+6,navy,'end');
    }
    if(i!==8)s+=line(x,y,X,y,navy,3);
    if(j!==8)s+=line(154,y,154,Y,red,3,'6 3');
    s+=dot(58,20,5,'white',navy,2)+dot(250,212,5,'white',navy,2);
    const stops=new Map();
    for (const [a,b,name] of [[x,y,'P'],[154,y,'A'],[154,116,'O']]){
      const key=[a,b].join(',');
      stops.set(key,[...(stops.get(key)||[]),name]);
    }
    for (const [coord,names] of stops) {
      const [a,b]=coord.split(',').map(Number);
      const ink=names.includes('P')?red:navy;
      const vertical=a===154&&j!==8;
      s+=dot(a,b,4,ink)+mark(vertical?a+10:a,vertical?b-9:b-10,names.join('/'),ink,vertical?'start':'middle',13);
    }
    drawing('travel',`From P at (${i}, ${j}) in sixteenths move horizontally to A, then vertically to O at (8, 8). The two weights are ${p} and ${q}.`,s);
  }
  function chords() {
    const a=integer('sTop',1,12),b=integer('sBot',2,24),n=integer('visits',1,10);
    if (!Number.isFinite(a+b+n)||2*a>b) return bad('Use a numerator from 1 to 12, denominator from 2 to 24, s at most 1/2, and 1 to 10 contacts.','price',['chord','turns','chordMath']);
    const s=fraction(a,b),t=sq(s),unit=sq(t),rows=[];
    let p=fraction(0),m=p,base,last,height;
    for (let k=1;k<=n;k++) {
      const q=mul(s,fraction(k,n));
      last=sq(p);
      base=sub(last,mul(sub(p,sq(q)),m));
      m=div(sub(sq(q),base),sub(q,last));
      height=sub(sq(q),mul(sub(q,sq(q)),m));
      rows.push([q,base,m,height]);
      p=q;
    }
    table('turns',['Mark q','Base height','Slope','Value at q²'],rows,'Raw probabilities and slopes before rescaling');
    const d=div(height,unit),exact=div(sub(div(4,s),1),3),pay=div(1,s),start=div(base,unit);
    const weight=div(sub(t,last),sub(s,last));
    put('price',`At t = ${t}, one unit is ${unit}. One contact forces ${pay} units. With ${n} we get ${d}. The exact minimum is ${exact} units.`);
    put('chordMath',`On the last line the endpoints have ${start} and ${div(t,unit)} units. Use fraction ${weight} of the rise to get ${d}. The remaining gap is ${sub(exact,d)} units.`);
    const x=z=>32+Number(div(z,s))*262, y=z=>190-Number(div(z,t))*165;
    let svg=line(32,190,306,190,navy)+line(32,190,32,13,navy)+line(x(last),y(base),294,25,navy,2.5);
    const xs=x(t);
    svg+=line(xs,190,xs,y(height),red,1.4,'3 4')+dot(x(last),y(base),3,navy)+dot(294,25,3,navy);
    const yy=y(mul(exact,unit));
    svg+=dot(xs,y(height),4,red)+`<path d="M${xs} ${yy-6}l6 6 -6 6 -6 -6z" fill="none" stroke="${teal}" stroke-width="2"/>`;
    svg+=mark(294,14,'Contact',navy)+mark(xs+9,Math.min(177,y(height)+16),'Target',red,'start')+mark(28,207,'0')+
      mark(294,207,'s')+mark(xs,207,'t',red,'middle',11)+mark(16,30,'t');
    drawing('chord',`Last line starts at (${last}, ${base}) and ends at (${s}, ${t}). At ${t} the lower bound is ${height}, compared with the exact ${mul(exact,unit)}.`,svg);
  }

  function pulse(h,mode) {
    const r=fraction(1,256), p=mode?mul(r,cube(h)):h;
    let a=r,b=mul(3,r),c=mul(6,r);
    if (mode) {
      a=mul(r,add(fraction(1,8),div(p,2),div(mul(2,sq(p)),3)));
      const d=mul(r,h,add(1,mul(2,p))), f=mul(2,r,sq(h));
      b=add(mul(3,a),d);
      c=add(mul(6,a),mul(3,d),f);
    }
    const data=(t,A,B,C)=>[mul(cube(t),A),div(mul(sq(t),sub(mul(3,A),B)),2),mul(t,add(mul(3,sub(A,B)),C))];
    const first=mode?data(p,fraction(2,3),0,0):data(p,a,b,c);
    const last=data(h,a,b,c);
    const [l,u,v]=first, [L,U,V]=last;
    if (sub(v,V).n||add(u,U,div(v,4)).n||sub(add(l,div(u,4)),add(L,div(U,4))).n)
      throw Error('End equations disagree');
    const cost=mode===1?add(l,div(u,8)):l;
    const f=div(add(a,div(b,2),div(c,4)),8), k=div(add(mul(3,a),b,div(c,4)),4);
    const distant=add(mul(cube(h),f),div(mul(sq(h),k),16));
    if(!le(distant,fraction(5,96)))throw Error('Witness fell beyond the protected part of the section');
    return {h,p,cost,distant,first,last};
  }
  function rates() {
    const mode=integer('style',0,2),h=fraction(1,2**integer('width',3,7));
    const first=pulse(h,mode),second=pulse(div(h,2),mode);
    const [power,rate]=[['h³','2/3'],['h⁶','1/3'],['h⁹','2/9']][mode];
    put('rateOut',`The observed excess is of order ${power}. The remote excess is of order h². The resulting exponent is ${rate}.`);
    put('join',`At h = ${h} the lower width is ${first.p}. All three matching equations hold exactly. After halving h the observed excess falls by a factor of about ${Number(div(first.cost,second.cost)).toFixed(3)}.`);
    table('rateTable',['Width','Observed','Remote'],[first,second].map(v=>[v.h,sci(v.cost),sci(v.distant)]),'Excesses, rounded');
    table('seam',['Quantity','Lower','Upper'],['λ','U','V','Excess'].map((key,i)=>
      [key,i===3?first.cost:first.first[i],i===3?first.distant:first.last[i]]),'Join data and observed versus remote excess in scaled units');
  }
  // Compute a downward or upward multiple of 1/n by comparing j/n with
  // min(v,(u+v/3)√v−uv/3). Both sides are nonnegative before squaring.
  function sample(v,u,n,up) {
    const square=mul(v,sq(add(u,div(v,3))));
    const check=j=>{
      const x=fraction(j,n);
      const a=sub(v,x).n, b=sub(square,sq(add(x,div(mul(u,v),3)))).n;
      return a<0n||b<0n ? -1 : a===0n||b===0n ? 0 : 1;
    };
    let lo=0, hi=n+1;
    while(lo+1<hi) {
      const mid=Math.floor((lo+hi)/2);
      if(check(mid)<0) hi=mid; else lo=mid;
    }
    return fraction(lo+Number(up&&check(lo)>0),n);
  }
  function search(){
    const z=fraction(integer('place',1,4),16), den=integer('den',252,65532);
    const up=integer('direction',0,1)===1, n=integer('steps',1,10);
    if(!Number.isFinite(n))return bad('Enter one through ten complete steps.','certificate',['decision','rule','readbacks']);
    const e=fraction(1,den), trueGap=sub(z,sq(z)), trace=[];
    let a=fraction(0),b=z;
    for(let k=1;k<=n;k++){
      const t=div(add(a,b),2),v=sub(z,t);
      const l=sample(v,z,den,up),r=sample(z,add(z,t),den,up);
      const left=sub(v,l),right=sub(z,r);
      const pass=le(left,e)||le(right,e);
      if(pass)b=t;else a=t;
      trace.push([t,l,r,pass?'Accept':'Reject',a,b]);
      if(k===n)put('decision',`Step ${k} at length ${t}. Left shortfall ${v} − ${l} = ${left}. Right shortfall ${z} − ${r} = ${right}. ${pass?'Accept':'Reject'} at ε = ${e}.`);
    }
    // All choices have den = m² − 4, giving an exact rational padding.
    const pad=fraction(1,Math.sqrt(den+4)-2), lo=sub(sub(z,b),pad), hi=sub(z,a);
    put('certificate',`With ${2*n} readings the ceiling lies in [${lo}, ${hi}]. The midpoint estimate is ${div(add(lo,hi),2)}. Check against z² = ${sq(z)}.`);
    put('rule',`The final ends are a = ${a}, b = ${b}. The accepted end ${le(trueGap,b)?'reaches or exceeds':'falls short of'} the true length ${trueGap}. Add ${pad} to b before subtracting it from z.`);
    table('readbacks',['t','Left','Right','Action','a','b'],trace,'Two readings, then the new ends');
  }

  function sweep(row) {
    return row.map((v,i)=>{
      let best=v;
      for(let a=0;a<i;a++)for(let b=i+1;b<row.length;b++) {
        const chord=div(add(mul(b-i,row[a]),mul(i-a,row[b])),b-a);
        best=max(best,chord);
      }
      return best;
    });
  }
  const transpose=a=>a[0].map((_,i)=>a.map(row=>row[i]));
  function grids() {
    const d=cleanData.map((_,i)=>{const x=get('g'+i).value;return /^-?\d+$/.test(x)?Number(x):NaN;});
    if (d.some(x=>!Number.isInteger(x)||x< -16||x>80))return bad('Fill each reading with an integer between −16 and 80.','gridOut',['grids','firstRow','allocation']);
    const error=Math.max(...d.map((x,i)=>Math.abs(x-cleanData[i])));
    const start=d.map((_,j)=>d.map((_,i)=>{
      const lo=Math.min(i,j),hi=Math.max(i,j);
      let gap=-Infinity;
      for(let k=lo;k<=hi;k++)gap=Math.max(gap,16*k-d[k]);
      return fraction(Math.min(16*lo,16*hi-gap));
    }));
    const rows=start.map(sweep), cols=transpose(transpose(rows).map(sweep));
    const sigma=cols.reduce((s,r)=>sweep(r).reduce((a,v,i)=>max(a,sub(v,r[i])),s),fraction(0));
    const mass=add(start[1][1],start[2][2],mul(-1,start[1][2]),mul(-1,start[2][1]));
    const names=['Raw','After rows','After columns'];
    get('grids').replaceChildren();
    [start,rows,cols].forEach((a,i)=>{
      const box=document.createElement('div');
      box.id='grid'+i;
      get('grids').appendChild(box);
      table(box.id,['y / x','¼','½','¾'],a.slice(1,4).map((r,k)=>[['¼','½','¾'][k],...r.slice(1,4)]),names[i]+' · units of 1/64');
    });
    const value=div(cols[2][2],64), bound=fraction(error+8,64);
    const addOn=le(sigma,12)?div(sigma,16):fraction(3,4);
    put('gridOut',`Raw central rectangle mass ${div(mass,64)}. Origin after the sweeps ${div(cols[0][0],64)}. Center ${value}. Defect σ = ${div(sigma,64)}. At the center the enclosure is [${sub(value,bound)}, ${add(value,bound,addOn)}].`,cols[0][0].n!==0n);
    put('firstRow',`Middle row in units of 1/64. Start with [${start[2].join(', ')}]. After the upper chords [${rows[2].join(', ')}]. The data error allowance is ${fraction(error,64)}, plus a mesh allowance of 1/8.`);
    const slopes=[0,...d.slice(1).map((v,i)=>v-d[i]),32];
    const allocation=d.slice(1).map((_,i)=>1+Math.floor(Math.max(0,slopes[i+2]-slopes[i]-4*error)/4));
    if (error>8) return put('allocation','The data allowance exceeds 1/8. The two-batch guarantee does not apply.');
    put('allocation',`The second batch splits the four cells into ${allocation.join(', ')} pieces, with ${allocation.reduce((x,y)=>x+y-1,0)} new readings altogether. This shows the plan before any second answers.`);
  }
  function prices() {
    const [a,b]=['sixCost','fourCost'].map(id=>get(id).valueAsNumber);
    if (![a,b].every(x=>Number.isInteger(2*x)&&x>=0&&x<=15))
      return bad('Enter increases from 0 to 15 in half units.','bill',['balance','exchange']);
    const sum=a+b,mass=sum-15,u=a+1,v=b+16,ok=mass>=0;
    const verdict=(ok?'Attainable.':'Impossible.')+' Entries '+u+' and '+v+'. Mass '+mass+'. Total increase '+sum+'. Larger increase '+Math.max(a,b)+'.';
    const tail=!ok?' A square cannot have negative mass.':a===7.5&&b===7.5?' This minimizes the larger increase.':mass===0?' This minimizes the sum.':' You can lower the sum by '+mass+' units.';
    put('bill',verdict+tail,!ok);
    const intervals=(a===15?'Skip the first exchange. Exchange the halves of ':'Exchange the halves of ['+u+', '+(32-u)+'] and ')+'['+v+', '+(128-v)+']';
    put('exchange',ok?intervals+' by translation. Keep all other ranks fixed on the scale from 0 to 256.':'The proposed intervals overlap by '+(-mass)+' units. Add at least that much between the two increases.');
    const x=66+12*a,y=211-12*b;
    let picture='<path d="M66 31 H246 V211 Z" fill="#e3efef"/>'+line(66,31,246,31)+line(246,31,246,211)+line(66,21,66,211,navy)+line(66,211,258,211,navy);
    picture+=mark(66,14,'Extra at 1/4',navy,'start',13)+mark(156,252,'Extra at 1/16',navy,'middle',13);
    for(const t of [0,7.5,15]) picture+=mark(66+12*t,230,t)+mark(55,215-12*t,t,navy,'end');
    picture+=line(66,31,246,211,navy,2.5)+line(66,y,x,y,red,1.4,'4 3')+line(x,211,x,y,red,1.4,'4 3');
    picture+=dot(66,31,3,navy)+dot(246,211,3,navy)+dot(x,y,6,ok?teal:red,'white',1.5);
    drawing('balance','Extra at a sixteenth '+a+', extra at a quarter '+b+'. '+verdict,picture);
  }
  function draw() {map();carry();chords();rates();search();grids();prices();}
  const setGrid=values=>Object.fromEntries(values.map((x,i)=>['g'+i,x]));
  const cases={
    sixteenth:{cutX:1,cutY:1},edge:{cutX:6,cutY:8},solid:{cutX:6,cutY:6},hollow:{cutX:6,cutY:10},
    quarter:{px:6,py:6,surplus:8},impossible:{px:6,py:10,surplus:1},nine:{px:7,py:9,surplus:9},
    first:{sTop:1,sBot:4,visits:1},second:{sTop:1,sBot:4,visits:2},changed:{sTop:1,sBot:2,visits:2},
    start:{steps:1},short:{steps:10,place:4,den:4092,direction:0},
    noExtra:{sixCost:0,fourCost:0},keepOne:{sixCost:0,fourCost:15},keepOther:{sixCost:15,fourCost:0},shareBoth:{sixCost:7.5,fourCost:7.5},
    clean:setGrid(cleanData),noisy:setGrid([0,5,16,36,64]),break:setGrid(cleanData.map(v=>v-8))
  };
  for(const [id,state] of Object.entries(cases))get(id).addEventListener('click',()=>change(state));
  get('advance').addEventListener('click',()=>change({steps:Math.min(10,(integer('steps',1,10)||0)+1)}));
  for (const field of fields) {
    field.addEventListener("input", draw);
    field.addEventListener("change", () => { draw(); keep(); });
  }
  for (const button of document.querySelectorAll("[data-reset]"))
    button.addEventListener("click", () => change(defaults));
  window.addEventListener("popstate", e => {
    if (e.state) restore(e.state);
    else history.replaceState(snapshot(), "", location.href);
  });
  addEventListener("pageshow", () => restore(history.state ?? defaults));
  if (history.state) restore(history.state);
  else {
    restore(defaults);
    history.replaceState(defaults, "", location.href);
  }
  document.documentElement.classList.add("ready");
})();
