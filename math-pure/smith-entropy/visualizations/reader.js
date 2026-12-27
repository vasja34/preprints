"use strict";
(() => {
  const byId = id => document.getElementById(id);
  const all = selector => Array.from(document.querySelectorAll(selector));
  const rail = document.querySelector('.rail');
  const fields = all('section input,section select,section textarea');
  const initial = Object.fromEntries(fields.map(el => [el.id,el.value]));
  const defaults = {fields:initial, guesses:[], seed:null, count:0, solution:false};
  let state;
  const prior = new Map(all('.result,#answer').map(el => [el,el.innerHTML]));
  const M = typeof SmithModel === "undefined" ? null : SmithModel;
  const dec = x => x.toFixed(6);
  const value = id => state.fields[id];
  const get = (id,lo,hi,title) => M.int(value(id),lo,hi,title);
  const set = (id,v) => { state.fields[id] = String(v); };
  const group = ds => ds.length ? ds.join(' × ') : '1';
  const entries = xs => xs.length ? xs.join(', ') : 'none';
  const pieces = xs => xs.map(x => '<span>'+x+'</span>').join('');
  const parts = (a,b) => '<span class="first">'+a+'</span> and <span class="second">'+b+'</span>';
  const safe = text => String(text).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
  const row = cells => '<tr>'+cells.map((v,i) => i ? '<td>'+v+'</td>' : '<th scope="row">'+v+'</th>').join('')+'</tr>';
  const table = (caption,labels,body) => '<table'+(labels.length>4?' class="dense"':'')+'><caption>'+caption+
    '</caption><thead><tr>'+labels.map(s => '<th scope="col">'+s+'</th>').join('')+'</tr></thead><tbody>'+body+'</tbody></table>';
  const bars = (first,second,description) => `<svg class="bars" role="img" aria-label="${description}" viewBox="0 0 348 71">
   <text x="0" y="22">Cost</text><text x="0" y="56">Allowed</text>
   <path d="M79 5V62M79 30H345M79 64H345" class="track" fill="none"/>
   <rect class="solid" id="cost-bar" x="79" y="9" width="${266*first}" height="17"/>
   <rect class="outline" id="limit-bar" x="79" y="43" width="${266*second}" height="17"/>
   </svg>`;

  function opening() {
    byId('question').classList.toggle('shown',state.solution);
    byId('explain').setAttribute('aria-expanded',String(state.solution));
    byId('explain').textContent=state.solution?'Hide the pencil check':'Check my reasoning';
    const rows = all('g[data-candidate]');
    const viable = rows.filter(g => state.guesses.every(([u,yes]) => (Number(g.dataset.candidate)%u===0) === yes));
    rows.forEach(g => g.classList.toggle('dim', !viable.includes(g)));
    byId('undo').disabled = !state.guesses.length;
    const options = viable.map(g => g.dataset.candidate);
    const history = state.guesses.map(([u,yes]) => u+(yes?' yes':' no')).join(' · ');
    const shown = '2 yes · 4 yes'+(history?' · '+history:'');
    const report = options.length>1 ? 'Still possible — '+entries(options)+'.' :
      options.length === 1 ? 'Only '+options[0]+' fits.' : 'No number fits. Undo a reply.';
    byId('answer').innerHTML = shown+'<br><strong'+(!options.length?' class="warning"':'')+'>'+report+'</strong>';
  }

  function diagonal() {
    const p=get('p',1,8,'p'), q=get('q',1,8,'q'), d=get('order',1,1000000,'D');
    const v = M.budget(p,q,d), scale = Math.max(v.cost,v.allowance);
    const verdict = v.sign===0 ? 'Equality' : v.sign>0 ? 'Pass' : 'Fails on the diagonal';
    const title = v.sign<0 ? ' class="warning"' : '';
    return `<h3${title}>${verdict} · cap ${v.cap}</h3>
     <p>Rank ${v.n}. The two shares are ${parts(M.frac(p,v.n),M.frac(q,v.n))}.</p>
     <p class="wide-number">${d} × ${v.bottom} ${v.sign<0?'&gt;':v.sign===0?'=':'&lt;'} ${v.top}</p>
     <p>Exact integer test of D p<sup>2p</sup> q<sup>2q</sup> ≤ N<sup>2N</sup>.</p>
     ${bars(v.cost/scale,v.allowance/scale, verdict+' for order '+d)}
     <p class="barinfo">Log cost ${dec(v.cost)}, allowance ${dec(v.allowance)} nats.</p>
     <p>Best signed slack per U or W row, (allowance − cost) / 2, is <b>${dec(v.slack)}</b>.</p>`;
  }

  function pivots() {
    const p=get('left-dim',1,3,'p'), q=get('right-dim',1,3,'q'), d=get('d',1,256,'D');
    const v=M.flags(value('rows'),value('cols'),p,q,d);
    const {x,y,rows,cols,m,c,z,n}=v;
    const flagRow = (item,key,css) => '<tr><th scope="row">'+key+'</th>'+cols.map((_,i)=>{
      const kept=item.keep.includes(i);
      const mark=(x.keep.includes(i)&&y.keep.includes(i))?'both':css;
      return kept?'<td class="'+mark+'">keep</td>':'<td>skip</td>';
    }).join('')+'</tr>';
    let result=`<p>Rows <b>${rows.join('')}</b> with p = ${p}, q = ${q}, D = ${d}. ${cols.length} columns.</p>`;
    result+=cols.length ? table('Choices in order. An underline marks a joint choice.',
      ['Flag',...cols.map(col=>'('+col.join(',')+')')],flagRow(x,'X','first')+flagRow(y,'Y','second'))
      : '<p>No new columns.</p>';
    if (!v.full) return result+`<h3 class="warning">Incomplete list</h3><p>Ranks X = ${x.rank}, Y = ${y.rank}. Both must reach ${m}. Add an independent column before taking a full product.</p>`;
    const unpack = (f,tag,cls) => `<div><h4><span class="${cls}">${tag} · absolute determinant ${f.volume}</span></h4>
      <p>Columns ${f.basis.map(a=>'('+a.join(',')+')').join(' ')}</p>
      <p>Nonzero weights ${f.weights.join(' + ')} = <b>${f.total}</b>.</p></div>`;
    const marginal = (matrix,den) => rows.map((r,j)=>row([(j+1)+' · '+r,...matrix[j].map(a=>M.frac(a,den))])).join('');
    const labels = ['Row',...cols.map((_,i)=>'C'+(i+1))];
    result+=`<p>Joint decisions ${c}, empty rows ${z}. Exponent ${c} − ${z} = ${c-z}.</p>
      <div class="pair">${unpack(x,'X','first')}${unpack(y,'Y','second')}</div>
      <p class="readout">${d}<sup>${c-z}</sup> × ${x.volume}<sup>${p}</sup> × ${y.volume}<sup>${q}</sup> = <b>${v.total}</b></p>`;
    if (cols.length) {
      result+=`<div class="pair">
       ${table('X · normalized shares',labels,marginal(x.table,x.total))}
       ${table('Y · normalized shares',labels,marginal(y.table,y.total))}</div>
       ${table('Transport with weights '+M.frac(p,n)+' and '+M.frac(q,n),labels,
          marginal(v.pay,v.den)+row(['Sum',...v.gained.map(g=>M.frac(g,n))]))}
       <p>Row sums in order — ${entries(v.left.map(t=>M.frac(t,n)))}. Each column sum is its rank gain divided by ${n}.</p>`;
    }
    const allowance = M.budget(p,q,d);
    const adds = rows.filter(r=>r==='U'||r==='W').length;
    result+=`<p>Cost ${dec(v.cost)}, transport price ${dec(v.price)} nats. Uniform signed slack for ${adds} one-space rows combined, ${dec(adds*allowance.slack)} nats.</p>
     <p class="${allowance.sign<0?'warning':'both'}">${allowance.sign<0?'The diagonal fails at this order. The signed bound still holds.':'The diagonal passes. This transport covers the cost.'}</p>
     <p class="note">The price adds the entropy of the initial shares and of the transport entries, plus each positive entry times the logarithm of the absolute column coefficient. Log values are rounded. A single list can cost less than the worst case.</p>`;
    return result;
  }

function measure() {
    const m=get('mult',0,256,'the multiplier'), d1=get('d1',1,256,'the first size'), d2=get('d2',1,256,'the second size');
    const v = M.reading(m,d1,d2);
    const states = (key,tag,total,yes,ix) => `<div class="states"><b class="${key}">${tag} · ${ix[0]} × ${ix[1]} = 4</b>
       <div class="list ${key}">${total.map(t=>'<span'+(yes.includes(t)?' class="killed"':'')+'>'+t+'</span>').join('')}</div>
       <p>Sent to zero — ${entries(yes)}.</p></div>`;
    let text=`<h3>First column (1, 1, ${m})</h3>
      ${states('first','A',M.range(4),v.a,v.first)}${states('second','B',['00','01','10','11'],v.b,v.second)}
      <p>${v.first[0]===v.second[0]?'The first readings agree.':'The first readings distinguish the groups.'} ${m===0?'Multiplication by zero kills every element.':''}</p>
      <h4>Your sizes ${d1} and ${d2}</h4>
      <p>gcd(${d1}, ${m}) × gcd(${d2}, ${m}) = ${M.gcd(d1,m)} × ${M.gcd(d2,m)} = ${v.user[0]}.</p>
      <p class="readout">${v.user[0]} × ${v.user[1]} = ${d1*d2}</p>
      <p>${d1*d2<=256?'Within the cap 256.':'Above 256. The diagonal fails even though the reading exists.'}</p>`;
    return text;
  }

  function solve() {
    const b=get('b',1,256,'the bound'), r=get('r',1,2,'the number of dials');
    const v=M.complete(b,r,value('record'));
    const entered = [...v.obs].map(([u,h])=>u+'='+h);
    const profile = [...v.x].filter(([u,w])=>w>0).map(([u,w])=>u+'='+w);
    const tag = v.matches.length===1 ? 'Unique completion' : v.matches.length+' possible groups';
    const display = v.matches.slice(0,12).map(group);
    const missing = v.missing.length;
    return `<h3>${tag}</h3>
      <p>Bound ${b}, up to ${r} dials. Distinct replies — ${entries(entered)}.</p>
      <div class="pair">
       <div><h4>Least completion</h4>
        <p>Positive widths — ${entries(profile)}. Every other width is zero.</p>
        <p class="readout">Sizes ${group(v.ds)} · order ${v.order}</p>
        <p>Essential powers for this completion — ${entries(v.mandatory)}.</p></div>
       <div><h4>${missing?'Still missing':'All corners covered'}</h4>
        ${missing?'<div class="list">'+v.missing.map(a=>'<span class="hole">'+a+'</span>').join('')+'</div>':
         '<p>Every essential power has an answer. Extra answers can be removed from the certificate.</p>'}
        <p>${missing?`Increase the width at ${v.missing[0]} by one. The sizes ${group(v.rival)} give the same recorded answers.`:'The given replies determine the group.'}</p>
       </div>
      </div>
      <h4>Independent check by listing sizes${v.matches.length>12?' · first 12 shown':''}</h4><div class="list">${pieces(display)}</div>`;
  }

  function strategy() {
    const controls = ['step','finish','back-step','deal','worst'];
    controls.forEach(id=>{ byId(id).disabled=true; });
    const b=get('bound',1,256,'the bound'), r=get('rank',1,2,'the number of dials');
    const choices = M.candidates(b,r);
    const hidden = state.seed === null ? [12] : choices[state.seed%choices.length];
    if (state.seed === null && (r!==1 || b!==16)) throw new Error('Inconsistent initial deal');
    const v=M.follow(b,r,state.count,power=>M.answer(hidden,power));
    const rows = v.transcript.map(t=>row([t.u,t.h,t.p**t.h,t.remaining])).join('');
    byId('step').disabled=byId('finish').disabled=v.done;
    byId('back-step').disabled=!v.transcript.length;
    byId('deal').disabled=byId('worst').disabled=false;
    const count=v.transcript.length;
    state.count=count;
    const budget = v.done ? 'No further prime fits.' : 'Next power '+v.next+'.';
    return `<h3>${v.done?'Recovered sizes '+group(v.inferred.ds):budget}</h3>
     <p>Bound ${b}, up to ${r} dials. Remaining budget <b>${v.remaining}</b>. Replies used <b>${count}</b>.</p>
     ${count?table('Each divisor secures only new factors.',['Ask','Width','Spent','Left'],rows):'<p>No replies yet.</p>'}
     <p>${v.done?`${budget} Order ${v.inferred.order}. The least certificate uses ${v.inferred.mandatory.length} powers.`:
       `There are ${v.inferred.matches.length} compatible groups. Only the recorded replies enter the decision.`}</p>
     <p>Worst case <b>${v.maximum}</b> adaptive and <b>${v.fixed}</b> fixed.</p>`;
  }

  function limits() {
    const n=get('n',4,64,'rank'), k=get('cut',0,128,'the cutoff');
    const l=get('length4',0,8,'the length in quarters'), s=get('bits',0,8,'the bits in quarters');
    const v=M.loss(n,k,value('shape'),l,s);
    byId('double').disabled=n>32;
    const display = (seen,total) => {
      const left=262*seen/(2*n), right=262*(total-seen)/(2*n);
      return `<svg class="bars" viewBox="0 0 348 69" role="img" aria-label="${seen} of ${total} binary factors counted. Maximum ${2*n}.">
       <text x="0" y="22">At 2</text><path d="M75 7V36H337V7" class="track" fill="none"/>
       <rect class="solid" id="seen" x="75" y="8" height="23" width="${left}"/>
       <rect class="ghost" id="omitted" x="${75+left}" y="8" height="23" width="${right}"/>
       <text x="75" y="57" text-anchor="middle">0</text><text x="206" y="57" text-anchor="middle">1</text><text x="337" y="57" text-anchor="middle">2</text>
       </svg>`;
    };
    const expanded = v.profile.length ? v.profile.slice(0,16).map((w,i)=>'<span'+(i>=k?' class="hole"':'')+'>'+w+'</span>').join('') : 'No binary layers';
    const costs = Math.log2(Number(v.order))/n;
    return `<h3>Rank ${n} · cutoff ${k}</h3>
      <p>Width targets ${v.h.map(a=>M.frac(a,4)).join(', ')}, binary length ${M.frac(l,4)}, target ${M.frac(s,4)} bits per rank.</p>
      <div class="pair">
       <div><h4>1. Count the binary layers</h4><div class="list">${expanded}</div>
       ${v.profile.length>16?'<p>The next '+(v.profile.length-16)+' widths are all one.</p>':''}
       ${display(v.seen,v.m)}
       <p><span class="first">Solid</span> counts ${v.seen}/${n}. <span class="omit">Dashed</span> omits ${v.m-v.seen}/${n}. Total ${v.m}/${n}. The scale is length per rank.</p>
       <p>Limiting length hidden at increasing depth — <b>${M.frac(v.depth,4)}</b>.</p></div>
       <div><h4>2. Fill the remaining budget</h4>
       <p>Start with 2<sup>${v.m}</sup> = ${v.first}. Add ${v.j} factors of ${v.prime}, the first prime after ${n}.</p>
       <p class="wide-number">D = ${v.order}</p>
       <p>Target ${v.target}. One more factor would give ${v.order*BigInt(v.prime)}, too large.</p>
       <p>Bits per rank ${dec(costs)}. Error ${dec(s/4-costs)}, bounded by ${dec(Math.log2(2*n)/n)}.</p>
       <p>Moving part in the limit — <b>${M.frac(v.residual,4)}</b> bits per rank.</p></div>
      </div>
      <h4>3. Form the group in decreasing divisibility order</h4>
      <p>One copy of the prime for each column reaching a dial. Nonunit sizes — ${entries(v.ds)}.</p>`;
  }

function cuts() {
    return {
      bound:'<h3>Proved for the actual cuts</h3><p>The diagonal cost C is bounded by 2 log 2. Both weights are one half. No ordinary lattice index is required.</p>',
      value:'<h3 class="warning">Equality is undetermined</h3><p>The ranks force the price. The product law only compares C with that price from above. Knowing the price leaves the exact cost open.</p>',
      match:'<h3>A conditional consequence</h3><p>Supply an independent comparison log(D)/N ≤ C for an ordinary pair with equal dimensions. The arithmetic bound then implies a pass for every four-input test on this lattice. The comparison is additional data.</p>',
      all:'<h3 class="warning">An open realization question</h3><p>Every passing profile has an ordinary lattice. That construction alone says nothing about the simultaneous Gaussian laws or the required comparisons at other cuts.</p>'
    }[value('claim')];
  }

  const writers={budget:diagonal,choice:pivots,readings:measure,completion:solve,queries:strategy,loss:limits,deduce:cuts};
  function render(focus) {
    fields.forEach(el=>{ if (el!==focus && el.value!==value(el.id)) el.value=value(el.id); });
    opening();
    byId('double').disabled=false;
    for (const [key,write] of Object.entries(writers)) {
      const el = byId(key);
      try {
        const html=write();
        if (el.innerHTML!==html) el.innerHTML=html;
      } catch (e) {
        if (!(e instanceof M.InputError)) throw e;
        el.innerHTML='<h3 class="warning">Check this input</h3><p>'+safe(e.message)+'</p>';
      }
    }
  }

  function save(replace=false) {
    if (replace) history.replaceState({smith:state},'');
    else history.pushState({smith:state},'');
  }
  function commit() { render(); save(); }
  function patch(changes) {
    Object.entries(changes).forEach(([key,val])=>set(key,val));
    commit();
  }
  function newDeal() {
    state.seed=Math.floor(Math.random()*1000000000);
    state.count=0;
  }

  function init() {
    if (!M || typeof window.ResizeObserver !== "function" || typeof window.structuredClone !== "function") return;
    state = structuredClone(defaults);
    const on=(id,fn)=>byId(id).addEventListener('click',fn);
    const restore = () => {
      if (history.state?.smith) state=structuredClone(history.state.smith);
      else save(true);
      render();
    };
    for (const el of fields) {
      const update=()=>{
        if (value(el.id)===el.value) return;
        set(el.id,el.value);
        if (['bound','rank'].includes(el.id)) newDeal();
        render(el);
      };
      el.addEventListener('input',update);
      el.addEventListener('change',()=>{update();save();});
    }
    all('button[data-reset]').forEach(btn=>btn.addEventListener('click',()=>{
      const target=btn.dataset.reset;
      for (const el of all('#'+target+' input,#'+target+' select,#'+target+' textarea')) set(el.id,initial[el.id]);
      if (target==='question') { state.guesses=[]; state.solution=false; }
      if (target==='strategy') {state.seed=null; state.count=0;}
      commit();
    }));
    rail.querySelector('.reset').addEventListener('click',()=>{
      state=structuredClone(defaults); commit();
    });
    for (const option of ['yes','no']) on(option,()=>{
      state.guesses.push([Number(value('ask')),option==='yes']);
      set('ask',value('ask')==='8'?'3':'8');
      commit();
    });
    on('explain',()=>{state.solution=!state.solution;commit();});
    on('undo',()=>{
      const last=state.guesses.pop();
      if (last) set('ask',last[0]);
      commit();
    });
    on('rise-fail',()=>patch({p:1,q:1,order:17}));
    on('rise-change',()=>patch({p:1,q:2,order:17}));
    on('reverse',()=>patch({cols:value('cols').split('|').reverse().map(c=>c.trim()).join(' | ')}));
    on('short',()=>patch({cols:value('cols').split('|').slice(0,-1).join('|').trim()}));
    on('signed',()=>patch({rows:'UW0',cols:'1,1,2 | 2,-1,1','left-dim':2,'right-dim':2,d:4}));
    on('erase',()=>patch({mult:4}));
    on('zero',()=>patch({mult:0}));
    on('deny',()=>patch({record:(value('record')+' 8=0').trim()}));
    on('third',()=>patch({record:(value('record')+' 3=1').trim()}));
    on('point',()=>patch({b:16,r:1,record:'16=1'}));
    on('clash',()=>patch({b:16,r:1,record:'4=0 8=1'}));
    on('dual',()=>patch({b:256,r:2,record:'2=2 4=1 8=0 3=2 9=0'}));
    on('step',()=>{state.count++;commit();});
    on('finish',()=>{state.count=256;commit();});
    on('back-step',()=>{state.count=Math.max(0,state.count-1);commit();});
    on('deal',()=>{newDeal();commit();});
    on('worst',()=>{state.seed=0;state.count=0;commit();});
    on('deep',()=>patch({shape:'0,0,0',length4:8,bits:8}));
    on('moving',()=>patch({shape:'0,0,0',length4:0,bits:8}));
    on('double',()=>patch({n:2*Number(value('n'))}));
    on('bad-loss',()=>patch({shape:'2,2,1',length4:4,bits:8}));
    window.addEventListener('popstate',restore);
    window.addEventListener('hashchange',()=>{if (!history.state?.smith) save(true);});
    restore();
    document.documentElement.classList.add('ready');
  }
  try { init(); }
  catch (err) {
    document.documentElement.classList.remove('ready');
    prior.forEach((html,el)=>{el.innerHTML=html;});
    all('g[data-candidate]').forEach(g=>g.classList.remove('dim'));
    console.warn("Interactive initialization stopped. The static worksheet is available.",err);
  }
})();
