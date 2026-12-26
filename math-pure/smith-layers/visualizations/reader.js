"use strict";
(() => {
 const el = id => document.getElementById(id);
 const put = (id,value) => { el(id).textContent=value; };
 const set = (id,value) => { el(id).value=String(value); };
 const choose = (n,k) => {
   if(k>n)return 0;
   let z=1;
   for(let i=1;i<=k;i++)z=z*(n-i+1)/i;
   return z;
 };
 const array = n => Array.from({length:n},(_,i)=>i);
 const sum = xs => xs.reduce((a,b)=>a+b,0);
 function table(rows) {
   return '<div class="table-scroll" role="region" aria-label="Calculation table" tabindex="0"><table><tbody>'+rows.map(([label,row],i)=>'<tr><th scope="row">'+label+'</th>'+
     row.map(x=>i===0?'<th scope="col">'+x+'</th>':'<td>'+x+'</td>').join('')+'</tr>').join('')+'</tbody></table></div>';
 }
 function clocks({tick,open}) {
   set("tick",tick);
   put("clockTitle","Tick "+tick+(open?" · both digits":" · last digit"));
   const display=n=>(open?Math.floor(tick%n/3):"·")+String(tick%3);
   const x=display(3),y=display(9);
   put("short",x); put("long",y);
   el("dial").setAttribute("aria-label","At tick "+tick+", short clock "+x+", long clock "+y);
   put("reveal",open?"Cover again":"Lift the cover");
   put("clue",open?(x===y?"Both show "+x+". Try tick 3 to catch the first separation.":
     "The short clock reads "+x+" and the long one "+y+". The left digit counts groups of three."):
     "Both show "+tick%3+". A dot hides the left digit. The visible sequence repeats every three ticks.");
 }
 function layers({x,y,depth}) {
   set("xs",x.join(","));set("ys",y.join(","));set("depth",depth);
   const low=x.map((a,i)=>Math.min(a,y[i])), ticks=array(depth);
   const ranks=z=>ticks.map(i=>z.filter(a=>a<=i).length);
   const a=ranks(low), b=ranks(y), gains=a.map((v,i)=>v-b[i]);
   const totals=gains.map((_,i)=>sum(gains.slice(0,i+1)));
   const check=sum(y.map((v,i)=>Math.min(depth,v)-Math.min(depth,low[i])));
   if(sum(gains)!==check) throw Error("Independent prefix disagrees");
   el("profile").innerHTML='<p>Sum exponents ('+low.join(", ")+'). Y exponents ('+y.join(", ")+').</p>'+
    (depth?table([["Step",ticks],["Sum rank",a],["Y rank",b],["Gain",gains],["Prefix",totals]]):"")+
    '<p><strong>Depth '+depth+' · prefix '+sum(gains)+'</strong> · minimum check '+check+
    ' · eventual length '+(sum(y)-sum(low))+'.</p>';
 }
 function pivot({r,d,j,wrong}) {
   set("weight",r);set("missing",d);set("required",j);
   const m=choose(2*r-j,d-j), n=choose(r-j,d-j), v=wrong?m:n;
   const tail=l=>[1,choose(2*r-l-1,r-1),choose(l,2)];
   const before=tail(d).map(x=>x*m), after=before.map((x,i)=>x-v*tail(j)[i]);
   el("elimination").innerHTML='<p>r = '+r+', d = '+d+', j = '+j+'. Total '+m+', inside '+n+'.</p>'+
    table([["Column",["Ordinary","Count","Binomial","Pairs"]],["Incoming",[n,...before]],["Pivot",[1,...tail(j)]],["Subtract × "+v,[n-v,...after]]])+
    (wrong?'<p class="wrong">Rejected. Ordinary entry '+(n-v)+' must be zero.</p>':'<p>Cleared. Residual column (0, '+after.join(", ")+').</p>');
 }
 function smith({mode,p,a}) {
   set("mode",mode);set("power",a);set("prime",p);el("power").disabled=mode!=="scaled";
   const t=mode==="scaled"?3**a:1;
   const s=mode==="base"?[5,5,10]:[1,5,5,90*t];
   const rank=594+s.length, index=s.reduce((x,y)=>x*y,1);
   const mod=q=>594+s.filter(x=>x%q!==0).length;
   const ex=s.map(x=>{let n=0;while(x%p===0){x/=p;n++;}return n;});
   const ticks=array(Math.max(...ex)+2);
   const lengths=ticks.map(i=>sum(ex.map(e=>Math.min(e,i))));
   const label=mode==="base"?"Original":mode==="pairs"?"Pairs":"1 + "+t+" × pairs";
   el("factors").innerHTML='<p>'+label+' · 594 unit pivots + ('+s.join(", ")+') · index '+index+
    '. Free rank '+(770-rank)+'.</p>'+table([["Field",["ℚ","mod 5","mod 2","mod 3","mod 7"]],["Rank",[rank,...[5,2,3,7].map(mod)]]])+
    '<p><strong>At '+p+' · first loss '+(rank-mod(p))+' · length '+sum(ex)+'</strong>. Exponents ('+ex.join(", ")+').</p>'+
    table([["Depth",ticks],["Saturation",lengths],["Whole",lengths.map((v,i)=>v+(770-rank)*i)]]);
 }
 function graph({k,n}){
   set("slope",k);set("floor",n);
   const free=639-597, depth=Math.min(k,n), layer=free*depth, tail=free*k;
   const row=(name,b)=>[name,[b,free+b,layer+(n?b:0),tail+b]];
   const m5=free*n+(n?3:0), m2=free*n+(n?1:0), missed=free*(n-depth);
   const verdict=missed
    ? 'The chosen graph falls short by '+missed+' at each prime. Try k = '+n+'.'
    : 'This graph attains both maxima through depth '+n+'.';
   el("graphReading").innerHTML='<p>Graph slope 10<sup>'+k+'</sup> · depth '+n+
    '. Count '+free+' × min('+n+', '+k+') = <strong>'+layer+'</strong> from relations.</p>'+
    table([["Prime",["Original loss","First graph loss","Through N","Full graph length"]],row("Five",3),row("Two",1)])+
    '<p>'+(n<k?'More layers remain.':'The graph contribution has reached its full length.')+'</p>'+
    '<p class="maximum"><strong>Maximum at depth '+n+'</strong> · '+m5+' at five · '+m2+' at two. '+
    (n>12&&missed?'This graph falls short by '+missed+' at each prime. Reaching the limit here requires k ≥ '+n+', beyond this control.':verdict)+'</p>'+
    '<p>Kernel sizes at this depth are 5<sup>'+m5+'</sup> and 2<sup>'+m2+'</sup>. '+
    'Read the exponents to get the two maxima.</p>';
 }
 let state;
 function render(s){
   clocks(s);layers(s);pivot(s);smith(s);graph(s);
   for(const id of ["issue","pivotIssue","smithIssue","graphIssue"])put(id,"");
   state=s;
 }
 function commit(delta) {
   render({...state,...delta});
   history.pushState({lab:state},"",location.href);
 }
 function lists(reverse) {
   const parse=id=>el(id).value.split(",").map(t=>/^\d+$/.test(t.trim())?Number(t):NaN);
   const x=parse("xs"), y=parse("ys"), depth=el("depth").valueAsNumber;
   if(x.length!==y.length||x.length>6||[...x,...y].some(v=>!(v>=0&&v<=12))||
      !Number.isInteger(depth)||depth<0||depth>14) {
     render(state);put("issue","Rejected. Use equal lists of 1–6 exponents from 0 to 12 and an integer depth from 0 to 14. Restored the last calculation.");return;
   }
   commit(reverse?{x:y,y:x,depth}:{x,y,depth});
 }
 function eliminate(wrong) {
   const [r,d,j]=["weight","missing","required"].map(id=>el(id).valueAsNumber);
   if(![r,d,j].every(Number.isInteger)||!(1<=j&&j<d&&d<r&&r<=10)){
     render(state);put("pivotIssue","Use whole numbers with 1 ≤ j < d < r ≤ 10. Last pivot restored.");return;
   }
   commit({r,d,j,wrong});
 }
 function change(){
   const a=el("power").valueAsNumber;
   if(!Number.isInteger(a)||a<0||a>8){render(state);put("smithIssue","Use a whole exponent from 0 to 8. Previous table restored.");return;}
   commit({mode:el("mode").value,p:Number(el("prime").value),a});
 }
 el("tick").oninput=()=>clocks({...state,tick:el("tick").valueAsNumber});
 el("tick").onchange=()=>commit({tick:el("tick").valueAsNumber});
 el("reveal").onclick=()=>commit({open:!state.open});
 el("reset").onclick=()=>commit(start);
 el("restore").onclick=()=>commit({x:start.x,y:start.y,depth:start.depth});
 el("reverse").onclick=()=>lists(true);
 el("apply").onclick=()=>lists(false);
 el("delay").onclick=()=>commit({x:[1],y:[2],depth:3});
 el("inside").onclick=()=>eliminate(false);
 el("whole").onclick=()=>eliminate(true);
 el("pivotReset").onclick=()=>commit({r:5,d:2,j:1,wrong:false});
 for(const id of ["mode","prime","power"])el(id).onchange=change;
 el("smithReset").onclick=()=>commit({mode:"base",p:5,a:1});
 el("measure").onclick=()=>{
   const k=el("slope").valueAsNumber,n=el("floor").valueAsNumber;
   if(!Number.isInteger(k)||k<1||k>12||!Number.isInteger(n)||n<0||n>14){
     render(state);put("graphIssue","Rejected. Use whole k from 1 to 12 and depth from 0 to 14. Previous readings restored.");return;
   }
   commit({k,n});
 };
 el("graphReset").onclick=()=>commit({k:start.k,n:start.n});
 const remember=()=>history.replaceState({lab:state},"",location.href);
 render(history.state?.lab??start);
 remember();
 addEventListener("popstate",ev=>{render(ev.state?.lab??state);remember();});
 document.documentElement.classList.add("ready");
})();
