#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
using namespace std;

int exponent(int n, int p){
  int r=0;
  assert(n>0);
  while(n%p==0){++r;n/=p;}
  assert(n==1);
  return r;
}

void local(ostream &out) {
  out<<"prime,kind,a,b,c,d,source,rank_mod,local_rank,defect,projection,image_size,overlap,aug_size\n";
  for (int p:{2,3,5,7}){
    const int q=p*p;
    for(int m=0;m<q*q+4;++m){
      int a=m%p, b=m/p%p, c=m/q%p, d=m/(p*q)%p;
      if (m>=q*q){
        a=d=1;b=c=0;
        switch(m-q*q){
          case 0:d=p;break;
          case 1:a=d=p;break;
          case 2:a=d=q;break;
          case 3:b=p;d=0;break;
        }
      }
      for(int k=-3;k<=p+1;++k){
        int s=k==-3 ? 0 : k==-2 ? 2 : 1;
        set<int> residues,sol,im,overlap,aug;
        for(int i=0;i<(s>0?q:1);++i){
          for(int j=0;j<(s==2?q:1);++j){
            int x=k>=0 ? ((k==p+1?q:k)*i)%q : i, y=k>=0?i:j;
            int u=(a*x+b*y)%q, v=(c*x+d*y)%q;
            residues.insert(u%p+p*(v%p));
            if(u%p==0&&v%p==0){
              sol.insert(x%p+p*(y%p));
              overlap.insert(u+q*v);
            }
            im.insert(u+q*v);
          }
        }
        for(int z:residues)for(int i=0;i<p;++i)for(int j=0;j<p;++j)
          aug.insert((z%p+i*p)+q*(z/p+j*p));
        int r=exponent(residues.size(),p), e=exponent(im.size(),p)-exponent(overlap.size(),p);
        int g=exponent(sol.size(),p), h=4-exponent(aug.size(),p);
        assert(r==e && h+r==2 && g+r==s);
        out<<p<<','<<k<<','<<a<<','<<b<<','<<c<<','<<d<<','<<s<<','<<r<<','<<e<<','<<h<<','<<g<<','<<im.size()<<','<<overlap.size()<<','<<aug.size()<<'\n';
      }
    }
  }
}

// Binary polynomial representatives modulo X^2+X+1.
int mul(int a,int b){
  int z=(b&1?a:0)^(b&2?a<<1:0);
  return z&4?z^7:z;
}
void descent(ostream &out){
  out<<"code,space,rank0,rank1,restriction,stable\n";
  for(int m=0;m<256;++m)for(int k=-3;k<4;++k){
    int a=m%4,b=m/4%4,c=m/16%4,d=m/64;
    set<int> image[2],reg;
    for(int i=0;i<(k==-3?1:4);++i)for(int j=0;j<(k==-2?4:1);++j){
      int x=k<0?i:mul(i,k),y=k<0?j:i;
      auto val=[&](int A,int B,int C,int D){return (mul(A,x)^mul(B,y))+4*(mul(C,x)^mul(D,y));};
      image[0].insert(val(a,b,c,d));
      image[1].insert(val(mul(a,a),mul(b,b),mul(c,c),mul(d,d)));
    }
    // Apply both multiplication blocks to two independent copies over F4.
    for(int i=0;i<(k==-3?1:4);++i)for(int j=0;j<(k==-2?4:1);++j)
    for(int l=0;l<(k==-3?1:4);++l)for(int h=0;h<(k==-2?4:1);++h){
      int x=k<0?i:mul(i,k),y=k<0?j:i;
      int u=k<0?l:mul(l,k),v=k<0?h:l;
      auto block=[](int z,int X,int U){
        int low=z&1,high=z>>1;
        return ((low*X)^(high*U))+4*((high*X)^((low^high)*U));
      };
      reg.insert((block(a,x,u)^block(b,y,v))+16*(block(c,x,u)^block(d,y,v)));
    }
    int r=exponent(image[0].size(),4),s=exponent(image[1].size(),4),u=exponent(reg.size(),4);
    assert(u==r+s && (k>1||s==r));
    out<<m<<','<<k<<','<<r<<','<<s<<','<<u<<','<<(k<=1)<<'\n';
  }
}
int main(){
  ofstream first("interval.csv"),second("extension.csv");
  local(first);descent(second);assert(first&&second);
}
