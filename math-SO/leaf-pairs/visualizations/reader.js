"use strict";
(() => {
  const get = id => document.getElementById(id);
  const name = i => String.fromCharCode(65+i);
  const pair = (i,j) => i < j ? name(i)+name(j) : name(j)+name(i);
  const tokens = text => text.toUpperCase().trim().split(/[\s,]+/).filter(Boolean);
  const total = a => a.reduce((s,x) => s+x,0);
  const make = (tag,text,cls) => {
    const node=document.createElement(tag);
    if(text != null) node.textContent=text;
    if(cls) node.className=cls;
    return node;
  };
  const initial = {d:plans.wide[0], q:plans.wide[1], a:"1", b:"0", pick:""};
  let state=initial;
  function read(s){
    const names=tokens(s.d);
    if(names.length > 12) throw Error("Unsupported size. Use at most 12 leaves.");
    if(!names.length || names.some(x=>!/^\d+$/.test(x))) throw Error("Invalid depth. Give a nonempty list of nonnegative integers.");
    const depths=names.map(Number), n=depths.length, h=Math.max(...depths);
    if(h>=n) throw Error("Impossible profile. A path of length d needs at least d + 1 leaves.");
    const w=depths.map(d=>2**(h-d)), size=2**h;
    if(total(w)!==size) throw Error("Impossible profile. These pieces total "+total(w)+" units. A full strip needs "+size+".");
    const q=new Set(), ids=w.map((_,i)=>i), edges=[], rows=[];
    for(const entry of tokens(s.q)){
      if(!/^[A-L]{2}$/.test(entry) || entry[0]===entry[1] || [...entry].some(x=>x>name(n-1)))
        throw Error("Invalid pair "+entry+". Choose two different names from this profile.");
      q.add([...entry].sort().join(""));
    }
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++){
      const label=pair(i,j);
      edges.push(label);
      if(w[i]!==w[j]) continue;
      const all=ids.filter(x=>x!==i && x!==j && w[x]<=w[i]);
      const pool=all.filter(x=>!q.has(pair(x,i))&&!q.has(pair(x,j)));
      const sum=total(pool.map(x=>w[x])), need=2*w[i];
      rows.push({i,j,label,all,pool,sum,need,fail:sum>=need});
    }
    return {q,w,ids,edges,rows,size,depths};
  }
  function combine(nodes){
    while(nodes.length>1){
      nodes.sort((a,b)=>a.size-b.size || a.first-b.first);
      const [u,v]=nodes.splice(0,2);
      if(u.size!==v.size) throw Error("Unequal siblings in the construction.");
      nodes.push({size:2*u.size,first:Math.min(u.first,v.first),t:[u.t,v.t]});
    }
    return nodes[0];
  }
  function assemble(data,row){
    const {w,ids}=data,{i,j,pool}=row;
    const left=[...pool].sort((x,y)=>w[y]-w[x] || x-y);
    const fill=()=>{
      const picked=[];
      let room=w[i];
      while(room>0){
        const x=left.shift();
        if(x===undefined || w[x]>room) throw Error("The next piece cannot fit.");
        picked.push(x);
        room-=w[x];
      }
      return picked;
    };
    const u=fill(),v=fill();
    const tip=x=>({size:w[x],t:x,first:x});
    const a=combine(u.map(tip)).t,b=combine(v.map(tip)).t;
    const block=[i,j,...u,...v];
    const outside=ids.filter(x=>!block.includes(x));
    const build=(x,y)=>combine([...outside.map(tip),{size:4*w[i],first:Math.min(...block),t:[[i,x],[j,y]]}]).t;
    return {u,v,first:build(a,b),second:build(b,a)};
  }
  function pathTable(tree,words=[],prefix=""){
    if(typeof tree==="number") words[tree]=prefix;
    else tree.forEach((t,k)=>pathTable(t,words,prefix+k));
    return words;
  }
  function common(a,b){let k=0;while(k<a.length && a[k]===b[k]) k++;return k;}
  const showTree=t=>typeof t==="number"?name(t):"("+t.map(showTree).join(", ")+")";
  function witness(data){
    const out=get("witness"),row=data.rows.find(x=>x.fail);
    if(!row){
      out.textContent="Every row passes. No exchange can be hidden. Try the six-tip preset or clear all pairs.";
      return;
    }
    const {u,v,first,second}=assemble(data,row), paths=[pathTable(first),pathTable(second)];
    const p=part=>part.map(x=>name(x)+" ("+data.w[x]+")").join(" + ");
    out.replaceChildren(make("strong","First failing row · "+row.label),make("p","Space 1 holds "+p(u)+". Space 2 holds "+p(v)+". Each totals "+row.need/2+" units."),make("p","I  "+showTree(first)),make("p","II  "+showTree(second)));
    const moved=[],kept=[];
    for(const pairName of data.edges){
      const [x,z]=[...pairName].map(ch=>ch.charCodeAt(0)-65);
      const [a,b]=paths.map(t=>common(t[x],t[z]));
      if(a!==b) moved.push(pairName+" "+a+"→"+b);
      if(data.q.has(pairName)){
        if(a!==b) throw Error("Construction failed on a requested pair.");
        kept.push(pairName+" "+(data.depths[x]+data.depths[z]-2*a));
      }
    }
    out.append(make("p","Changed common levels · "+moved.join(", ")),make("p",kept.length?"Identical measured distances in edges · "+kept.join(", "):"No distances requested."));
  }
  function quote(data){
    const out=get("bill");
    if(![state.a,state.b].every(x=>/^\d+$/.test(x)&&Number(x)<=99)){
      out.textContent="Unsupported price. Enter integers from 0 to 99."; return;
    }
    let best=Infinity,who="";
    const pay=(i,x)=>Number(data.q.has(pair(i,x))?state.a:state.b);
    for(const {i,j,all,need,label} of data.rows){
      for(let m=1;m<2**all.length;m++){
        const y=all.filter((_,k)=>m&(1<<k));
        if(total(y.map(x=>data.w[x]))!==need) continue;
        const cost=total(y.map(x=>pay(i,x)+pay(j,x)));
        if(cost<best){best=cost;who=label+" against "+y.map(name).join(", ");}
      }
    }
    out.textContent=best===Infinity?"No distinct trees. Both minima are +∞ by convention.":
      "Minimum "+best+" under either level rule. One cheapest rectangle is "+who+". Absolute path cost "+(2*best)+". Prices are "+Number(state.a)+" selected and "+Number(state.b)+" omitted.";
  }
  function draw(data){
    const {w,ids,q,rows,size,edges}=data;
    const out=get("outcome"), bad=rows.filter(x=>x.fail);
    out.replaceChildren(make("strong",bad.length?"A tie is possible":"This list separates every tree"));
    out.append(make("p","Measured pairs · "+([...q].sort().join(", ")||"none")+". "+bad.length+" of "+rows.length+" rows fail."));
    if(bad.length){
      const link=make("a","See the two trees with identical answers");
      link.href="#exchange";
      out.append(link);
    }
    const strip=make("div",null,"strip");
    strip.setAttribute("aria-hidden","true");
    ids.forEach(i=>{
      const cell=make("span",w[i]*13>=size?name(i):"");
      cell.style.flex=String(w[i]);
      strip.append(cell);
    });
    out.append(strip,make("p","Exact weights in units of 1/"+size+" · "+ids.map(i=>name(i)+" "+w[i]).join(", ")));
    const buttons=edges.map(e=>{
      const b=make("button",e);
      b.setAttribute("aria-pressed",String(q.has(e)));
      b.setAttribute("aria-label",e);
      b.onclick=()=>{
        const picks=new Set(q);
        if(!picks.delete(e)) picks.add(e);
        commit({...state,pick:"auto",q:[...picks].sort().join(" ")});
        get("choices").querySelector('[aria-label="'+e+'"]').focus({preventScroll:true});
      };
      return b;
    });
    get("choices").replaceChildren(...buttons);
    const table=make("table"),head=table.createTHead().insertRow();
    table.createCaption().textContent="Common omissions · exact counts in units of 1/"+size;
    for(const name of ["Pair","Pool","Sum","Need","Test"]) head.append(make("th",name));
    const body=table.createTBody();
    for(const row of rows){
      const tr=body.insertRow();
      if(row.fail) tr.className="fail";
      tr.append(make("th",row.label),make("td",row.pool.map(name).join(" ")||"∅"),make("td",row.sum),make("td",row.need),make("td",row.fail?"Tie":"Pass"));
    }
    get("pools").replaceChildren(rows.length?table:make("p","No equal-depth pairs."));
    witness(data);
    quote(data);
  }
  function render(s){
    state=s;
    for(const [id,k] of [["depths","d"],["pairs","q"],["price","a"],["other","b"]]) get(id).value=s[k];
    for(const key of ["wide","close"]) get(key).setAttribute("aria-pressed",String(s.pick===key));
    get("answer").textContent=s.pick==="wide"?"AB + DE gives (4, 2) for both drawings. The third tree gives (2, 2). A tie remains.":s.pick==="close"?"AB + AC gives (4, 2), (4, 4) and (2, 4) edges. All three trees separate.":"Choose a plan to reveal its three readings. Count edges up to the shared fork and down to the other tip.";
    let data;
    try {data=read(s);}
    catch(e){
      get("outcome").textContent=e.message;
      for(const id of ["pools","choices"]) get(id).replaceChildren();
      for(const id of ["bill","witness"]) get(id).textContent="Correct the input to continue.";
      return;
    }
    draw(data);
  }
  function commit(s){
    if(s.pick==="auto"){
      const d=tokens(s.d).map(Number).join(" ");
      const q=[...new Set(tokens(s.q).map(x=>[...x].sort().join("")))].sort().join(" ");
      s={...s,pick:["wide","close"].find(k=>plans[k][0]===d && plans[k][1]===q)||""};
    }
    history.pushState(s,"",location.href);
    render(s);
  }
  const submit=()=>commit({...state,pick:"auto",d:get("depths").value,q:get("pairs").value,a:get("price").value,b:get("other").value});
  for(const key of ["wide","close","six","unique","five"]){
    get(key).onclick=()=>{
      const [d,q]=plans[key==="five"?"wide":key];
      commit({...initial,d,q,pick:key});
    };
  }
  get("run").onclick=get("quote").onclick=submit;
  for(const key of ["depths","pairs","price","other"]){
    get(key).onkeydown=e=>{if(e.key==="Enter")submit();};
    get(key).oninput=()=>{
      for(const id of ["witness","bill","outcome"]) get(id).textContent="Apply your edits to recompute the list.";
      get("choices").replaceChildren();get("pools").replaceChildren();
    };
  }
  get("empty").onclick=()=>commit({...state,d:get("depths").value,q:"",a:get("price").value,b:get("other").value,pick:""});
  get("reset").onclick=()=>commit(initial);
  addEventListener("popstate",e=>{
    const s=e.state?.d!=null?e.state:state;
    if(e.state?.d==null)history.replaceState(s,"",location.href);
    render(s);
  });
  if(history.state?.d==null) history.replaceState(initial,"",location.href);
  render(history.state);
  document.documentElement.classList.add("ready");
})();
