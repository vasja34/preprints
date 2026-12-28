"use strict";
const Schedules=(()=>{
  function q(n,d=1){
    if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||d<=0)throw new RangeError("fraction");
    let a=Math.abs(n),b=d;
    while(b)[a,b]=[b,a%b];
    return d===a?String(n/a):String(n/a)+"/"+String(d/a);
  }
  function choose(n,k){
    if(k<0||k>n)return 0;
    k=Math.min(k,n-k);
    let c=1;
    for(let i=1;i<=k;i++) c=c*(n+1-i)/i;
    return c;
  }
  const sum=a=>a.reduce((v,x)=>v+x,0);
  const edges=["12","13","14","23","24","34"];
  const pupils=[0,1,2,3];
  const group=s=>pupils.filter(i=>(s>>i)&1);
  const names=s=>group(s).map(i=>i+1).join(", ")||"None";
  const size=s=>[0,3,5,6,6][group(s).length];
  const masks=Array.from({length:16},(_,i)=>i).sort((a,b)=>group(a).length-group(b).length||names(a).localeCompare(names(b)));
  const counts=mask=>pupils.map(i=>edges.filter((edge,k)=>(mask>>k)&1&&edge.includes(String(i+1))).length);
  const curve=b=>b===1?1:Math.max(0,b+(1-b)*Math.log1p(-b));

  // Tickets and budgets are multiples of 1/2. Time has twelve ticks.
  function plan(tickets,budget){
    const cuts=masks.map(s=>({s,need:2*size(s)-sum(group(s).map(i=>tickets[i]))}));
    const worst=cuts.reduce((a,b)=>a.need<b.need?b:a);
    const fail=cuts.find(c=>c.need>budget);
    if(fail)return {worst,fail};
    let s=0,t=0,cost=0;
    const steps=[],parts=[],gain=[0,0,0,0];
    for(;;){
      const fresh=pupils.map(i=>size(s|1<<i)-size(s));
      const order=pupils.filter(i=>fresh[i]>0).map(i=>({i,mark:6*tickets[i]/fresh[i]})).sort((a,b)=>a.mark-b.mark||a.i-b.i);
      const best=order[0],until=Math.min(12,best?best.mark:12);
      if(until<t||!Number.isInteger(until))throw new Error("Clock order");
      if(t<until){
        const ticks=until-t;
        cost+=size(s)*ticks;
        parts.push({s,from:t,to:until,ticks});
        pupils.forEach(i=>gain[i]+=(3-fresh[i])*ticks);
      }
      if(!best||best.mark>12){
        const stop=best?"Next entry "+q(best.mark,12)+" is after 1.":"The remaining gains are zero.";
        if(cost>budget*6||cost!==worst.need*6)throw new Error("Incorrect price");
        return {worst,steps,parts,cost,gain,stop};
      }
      steps.push({i:best.i,time:best.mark,newCount:fresh[best.i],s});
      s|=1<<best.i;t=until;
    }
  }

  // Each entry [j,X,Y] counts the rooms of dimension j in the second list.
  function profile(n,h,k,share){
    const D=choose(n,h),d=choose(n-1,h-1);
    const join=D-choose(n-k,h),meet=choose(n-k,h-k);
    let combined=0,shared=0,energy=0;
    const types=[],offers=[];
    for(let j=3;j<n;j++){
      const X=choose(n-j-1,h-2),Y=choose(n-j-1,h-j+1);
      if(X+Y===0)continue;
      types.push([j,X,Y]);
      combined+=Math.min(k,j)*X+(k===1?j-1:j)*Y;
      shared+=(k===1?X:0)+Math.max(0,j-k)*Y;
      energy+=(X+(j-1)**2*Y)/j;
      if(X)offers.push({e:1,j,count:X});
      if(Y)offers.push({e:j-1,j,count:Y});
    }
    if(join!==combined||meet!==shared||sum(types.map(([j,X,Y])=>j*(X+Y)))!==D)throw new Error("Different profiles");
    // The requested fraction is in twelfths. Buy the last room at random.
    let missing=d*share,price=0,last=null;
    for(const {e,j,count} of offers.sort((a,b)=>b.e*a.j-a.e*b.j)){
      if(!missing)break;
      const take=Math.min(missing,12*count*e);
      price+=j*take/(12*e);missing-=take;
      last={e,j,take,whole:Math.floor(take/(12*e)),remainder:take%(12*e)};
    }
    if(missing)throw new Error("Requested more than the word");
    const gain=k===n?null:choose(n-k-1,h-1)/d;
    return {D,d,join,meet,combined,shared,types,A:h/n,B:energy/d,price,last,gain};
  }
  return {edges,counts,plan,profile,curve,size,names,q,sum};
})();
