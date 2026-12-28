"use strict";
const Deck=(()=>{
  function decode(c){
    const a=c>>4,d=(c>>2)&3,j=(c>>1)&1,r=c&1;
    return {a,d,j,r,z:j?d:a};
  }
  function exchange(c){
    const {a,d,j,r,z}=decode(c);
    const delta=(a^d)&1, other=j?a:d;
    const f=(z&2)+delta, g=2*r+((z&1)^delta);
    return 16*(j?g:f)+4*(j?f:g)+2*j+(other>>1);
  }
  const rows=Array.from({length:2},()=>Array(16).fill(0));
  for(let c=0;c<64;c+=1){
    const {a,d,j,r,z}=decode(c),x=4*a+d,y=8*j+2*z+r;
    rows[0][y]|=1<<x;rows[1][x]|=1<<y;
  }
  function ones(v){let n=0;while(v){v&=v-1;n++;}return n;}
  function first(s,v){return rows[s].findIndex(t=>ones(t&v)!==2);}
  function tally(s,v){
    const k=first(s,v);
    return {hits:ones(v),k,within:k<0?2:ones(v&rows[s][k])};
  }
  function masks(s){
    const out=[];
    for(let v=0;v<65536;v++)if(ones(v)===8&&first(s,v)===-1)out.push(v);
    return out;
  }
  function prices(b,m){
    const L=Math.log2(b),e=10/(m-1);
    const lo=m>=21?Math.max(0,4*(L+e*Math.log2(e)+(1-e)*Math.log2(1-e)-e*Math.log2(b-1))):b===2&&m===2?4/33:0;
    return {lower:lo,upper:4*L};
  }
  function grid(x,lambda){
    let z=0,w=0,tail=[];
    for(let i=x.length-1;i>=0;i--){z+=x[i];tail.unshift(z);w+=Math.abs(x[i]);}
    const t=Math.max(...tail.map(Math.abs));
    return {t,w,tail,lo:4*(1-5/(lambda+1))*t,hi:4*w};
  }
  return {decode,exchange,masks,tally,prices,grid};
})();
