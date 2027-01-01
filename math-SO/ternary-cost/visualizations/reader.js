"use strict";
(() => {
 const el = id => document.getElementById(id);
 const put = (id, msg) => { el(id).textContent = msg; };
 const read = id => Number(el(id).value);
 const bad = (...ids) => ids.some(id => !el(id).validity.valid);
 function lap() {
   const d = read("second"), x = read("start");
   put("box",el("second").selectedOptions[0].text);
   if (bad("start")) {
     put("before","—"); put("after","—");
     return put("answer","Enter an integer from −99 to 99.");
   }
   put("before", x+" / 0"); put("after", x+" / "+d*x);
   put("answer","Value "+x+". Margin 0 + ("+d+") × ("+x+") = "+d*x+
     (d===0?". The whole mark is zero.":". The whole mark consists of all even integers."));
 }
 const step = ([a,p,b,q]) => [p,b-q-p,a-p-b,b];
 function run(v,n) { for(let i=0;i<n;++i) v=step(v); return v; }
 function strip() {
   el("trace").replaceChildren();
   if (bad("x","z")) return put("strip","Use integers from −99 to 99 in both boxes.");
   const x=BigInt(read("x")), z=BigInt(read("z")), n=read("n");
   const f=run([x,z,z,0n],n)[0], response=run([0n,0n,0n,1n],n)[0];
   let y=0n;
   if(response===1n) {
     put("strip", f===0n?"Every y works. The feedback is undetermined. Showing y = 0.":
       "Impossible. The equation y = y + ("+f+") would require "+f+" = 0. Showing y = 0.");
   } else if(response===-1n) {
     put("strip","2y = 0. The integer solution is zero, but the pivot is not a unit.");
   } else {
     if(response!==0n) throw Error("Unexpected closure");
     y=f;
     const a=run([1n,0n,0n,0n],n)[0], shift=run([0n,1n,1n,0n],n)[0];
     const q=run([x,z,z,y],n)[3], c=(1n-a*a-a*shift)*z;
     if(q+c!==a*a*(x-z)+z) throw Error("Inconsistent correction");
     put("strip","Unique y = "+y+". Last entry "+q+". Add "+c+" to get "+(q+c)+
       ". Multiplier "+a*a+" on X − z, then add z."+
       ((x%2n===0n || z%2n===0n)?" Even input. Arithmetic only.":" Both names have odd length."));
   }
   let v=[x,z,z,y], w=[0n,0n,0n,1n], j=[0n,0n,0n,0n];
   for(let i=0;i<=n;++i) {
     const row=el("trace").insertRow();
     for(const t of [i,...v,w[0],j[0]]) row.insertCell().textContent=String(t);
     j=step(j); j[1]+=w[2]; j[2]+=w[0]; w=step(w); v=step(v);
   }
 }
 const grid=["aa","ab","ba","bb"];
 function parity() {
   if(bad(...grid))return put("check","Enter four integers between −20 and 20.");
   const v=grid.map(read),[a,b,c,d]=v, sums=[a+b,c+d,a+c,b+d];
   const errors=["row 1","row 2","column 1","column 2"].filter((_,i)=>sums[i]%2);
   const r=Math.abs(a%2);
   put("check","Rows "+sums.slice(0,2).join(", ")+". Columns "+sums.slice(2).join(", ")+". "+
     (errors.length?"Rejected. Odd totals in "+errors.join(" and ")+".":"Accepted. Use "+r+
      " rectangle"+(r===1?"":"s")+". Signed counts of two-unit corrections in row order are "+
      v.map(x=>(x-r)/2).join(", ")+"."));
 }
 const ids=Object.keys(defaults);
 function render(){lap();strip();parity();}
 function save(){
   if(!bad(...ids))history.pushState({lab:Object.fromEntries(ids.map(k=>[k,read(k)]))},"",location.href);
 }
 function set(obj){for(const [k,v] of Object.entries(obj))el(k).value=v;render();}
 function choose(obj){set(obj);save();}
 for(const id of ids){el(id).oninput=render;el(id).onchange=()=>{render();save();};}
 el("reset").onclick=()=>choose(defaults);
 el("change").onclick=()=>choose({second:read("second")===0?2:0});
 el("square").onclick=()=>choose({aa:1,ab:1,ba:1,bb:1});
 el("even").onclick=()=>choose({aa:-1,ab:3,ba:1,bb:-3});
 if(!history.state?.lab)history.replaceState({lab:defaults},"",location.href);
 addEventListener("popstate",e=>{if(e.state?.lab)set(e.state.lab);else history.replaceState({lab:Object.fromEntries(ids.map(k=>[k,read(k)]))},"",location.href);});
 set(history.state.lab);document.documentElement.classList.add("ready");
})();
