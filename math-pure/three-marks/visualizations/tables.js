"use strict";
const Rulers=(()=>{
 function measure(m,p,k){
   const q=p**k;
   let loss=0;
   while (loss<k && m%p===0){loss+=1;m/=p;}
   return {q,loss,seen:k-loss};
 }
 function clock(k,scale){return [1,4,16].map((a,i)=>k<=scale*a?3-i:0);}
 return {measure,clock};
})();
