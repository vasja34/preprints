"use strict";
const Bounds=(()=>{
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
  // A filled square marks a failure. Each shuffle is uniform over full permutations.
  function die(face,permutation){
    const ordinal=[0,1,2,3],out=[];
    for(let k=4;k>=1;k--){
      const index=permutation%k;
      permutation=Math.floor(permutation/k);
      out.push(ordinal.splice(index,1)[0]);
    }
    const failures=face===1?0:face<=4?2:3;
    return out.map(i=>i<failures?"F":"P");
  }
  function game(n,s){
    // The single-light failure rate is s/8. All masses have denominator 64 k (k+1).
    const t=8+(n-1)*s,k=Math.floor(t/8),den=64*k*(k+1);
    const mid=n*s*(8*(k+1)-t)*(k+1),high=n*s*(t-8*k)*k;
    const low=den-mid-high;
    if(low<0||mid*k+high*(k+1)!==n*s*den/8) throw new Error("Count law");
    const bill=Array.from({length:n+1},(_,i)=>[i,(i-k)*(i-k-1)]);
    return {n,s,t,k,den,low,mid,high,bill};
  }
  function laws(n,h,d){
    const den=d**h;
    // Expand around 1 using integer mass units. The second support ends at n.
    function expand(late){
      const v=Array(n+1).fill(0);
      for(let j=0;j<=h-Number(late);j++){
        const value=choose(n,j)*(d**(h-j)-Number(late));
        for(let i=0;i<=j;i++) v[i]+=(-1)**(j-i)*choose(j,i)*value;
      }
      if(late)v[n]++;
      if(sum(v)!==den||v.some(x=>x<0))throw new Error("Invalid masses");
      for(let j=1;j<=h;j++){
        if(sum(v.map((x,i)=>choose(i,j)*x))!==choose(n,j)*d**(h-j)) throw new Error("Missing moment");
      }
      return v;
    }
    return {den,early:expand(false),late:expand(true)};
  }
  function cube(mask){
    const marked=Array.from({length:8},(_,i)=>i).filter(i=>mask&(1<<i));
    const size=marked.length,word=marked.reduce((v,i)=>v^i,0);
    const plane=size===4&&word===0;
    // Constant bits give two patterns. Four marked points in one plane give the other fourteen.
    const constant=size===0||size===8;
    const first=constant||plane?"1/16":"0";
    const second=constant?"1/16":size===4?"1/80":"0";
    return {size,word:word.toString(2).padStart(3,"0"),first,second,plane};
  }
  function gap(s){return -Math.expm1(-Math.exp(-s));}
  // Exploratory floating-point evaluation. The Python code encloses the same quantities.
  function proof(h,w,d){
    const a=0.4,u=24,theta=Math.sqrt(1-1/h),rho=Math.sqrt(1-a*a*theta*theta),sigma=Math.sqrt(1-a*a);
    const beta=(u-rho*w)/(a*theta),K=beta*rho/(a*theta)-w,v=(u-a*d)/sigma;
    if(Math.min(beta,K,v)<=0)throw new Error("Check the hypotheses");
    const logDensity=x=>256*Math.LN2-(x*x+Math.log(2*Math.PI))/2;
    const U=x=>Math.exp(logDensity(x)-Math.log(x));
    const L=x=>Math.exp(logDensity(x)+Math.log(x)-Math.log(1+x*x));
    const Uu=U(u),Uw=U(w),Ub=U(beta),extra=Math.exp(logDensity(w))*Ub/K;
    const Lv=L(v),Ld=L(d),F=Uu+Uw+extra,P=4/Lv+2/Ld;
    return {beta,K,v,Uu,Uw,Ub,Lv,Ld,extra,F,P};
  }
  function tree(h,n){
    const j=Math.min(n-h,Math.floor(h/2)),q=Math.floor(h/2)+1;
    const lower=[2*j,(h+j)**2],upper=(n-h)*q<=n?[2*(n-h)**2,n*n]:[2*(n-h),n*q];
    return {j,q,lower,upper};
  }
  function counters(m){
    const t=m.slice().sort((a,b)=>b-a)[2];
    const rest=m.map(x=>Math.max(0,x-t));
    const charged=3*t+sum(rest),original=sum(m);
    if(charged>original||rest.filter(x=>x).length>2)throw new Error("Threshold error");
    return {t,rest,charged,original};
  }
  return {q,choose,die,game,laws,proof,tree,counters,cube,gap};
})();
