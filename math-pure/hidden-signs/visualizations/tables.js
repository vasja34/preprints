"use strict";
const Network=(()=>{
 const count=n=>n.toString(2).split("1").length-1;
 const words=(n,k)=>n.toString(2).padStart(k,"0");
 const labels=["DA","AB","BC","CD"];
 const trial=(bits,odd)=>{
    const h=[0,1,2,3].map(i=>bits>>i&1);
    const mismatched=labels.filter((_,i)=>(h[i]^h[(i+1)%4])!==(i===0?odd:0));
    return {h,mismatched,price:odd/4,orthant:odd/128};
 };
 function draws(odd){
   const first=[[2,2,0,1],[2,0,0,1],[0,2,1,1],[0,2,1,0]];
   const aux=[[0,1,0,1],[0,0,0,1],[0,0,1,1],[0,0,1,0]];
   const out=[];
   if(!odd){
     for(let k=0;k<24;k+=1){
       const x=k%2,y=(k>>1)%2;
       const one=[0,x,0,x],two=[0,y,0,y],third=[0,x^y,0,x^y];
       for(const rows of [[one,two,third],[two,one,third]]){
         const q=labels.map((_,j)=>rows.map(r=>Number(r[j]!==r[(j+1)%4])).join(""));
         out.push({rows,q});
       }
     }
     return out;
   }
   for(let i=0;i<4;i+=1){
     const one=first[i];
     const allowed=[0,0,0,...Array.from({length:16},(_,p)=>p).filter(p=>!(p>>i&1)&&count(p)===2)];
     for(const p of allowed){
       const two=[0];
       for(let j=0;j<3;j+=1)two.push(two[j]^(p>>j&1));
       const three=aux[i].map((v,k)=>v^two[k]);
       for(const rows of [[one,two,three],[two,one,three]]){
         const q=labels.map((_,j)=>rows.map(r=>Number(r[j]!==r[(j+1)%4])).join(""));
         out.push({rows,q});
       }
     }
   }
   return out;
 }
 function board(bits){
   const marks=Array.from({length:9},(_,j)=>1-2*(bits>>j&1));
   const paths=marks.map((_,p)=>{
     const i=Math.floor(p/3),j=p%3;
     const h=marks[i*3+(j+1)%3]+marks[i*3+(j+2)%3];
     const v=marks[((i+1)%3)*3+j]+marks[((i+2)%3)*3+j];
     return {h,v,sum:h-v};
   });
   const reply=paths.reduce((a,v)=>a+Math.abs(v.sum),0);
   const same=paths.reduce((a,v,j)=>a+v.sum*marks[j],0);
   return {marks,paths,reply,same,energy:paths.reduce((a,v)=>a+v.sum**2,0)};
 }
 const bounds=m=>{
   const a=.75**m,b=.25**m;
   const lower=4*a/(10+8*b),upper=4*a/9;
   return {lower,upper,all:3*(a-b)/(2*(4+a-b))};
 };
 const slack=[.1,.05,.01,.001,.0001,.000001];
 function interval(k){
   const e=slack[k];let lo=2,hi=2;
   while(bounds(lo).lower>e)lo+=1;
   while(bounds(hi).upper>=e)hi+=1;
   return {e,lo,hi};
 }
 return {labels,words,draws,trial,board,bounds,interval};
})();
