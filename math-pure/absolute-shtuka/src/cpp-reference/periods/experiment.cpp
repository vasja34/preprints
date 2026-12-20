#include <cassert>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <numbers>
#include <vector>

int main() {
    std::ofstream grid("torus.csv"), push("transfer.csv"), tail("window.csv");
    assert(grid && push && tail);
    grid << "d,e,dimension,components,period\n";
    for (int d=1; d<=32; ++d) for (int e=1; e<=32; ++e) {
        std::vector<bool> seen(d*e);
        int count=0, length=0;
        for (int a=0; a<d*e; ++a) if (!seen[a]) {
            int i=a/e, j=a%e, n=0;
            do {
                assert(!seen[i*e+j]);
                seen[i*e+j]=true;
                i=(i+1)%d; j=(j+1)%e; ++n;
            } while (i*e+j!=a);
            assert(!count || n==length);
            length=n; ++count;
        }
        assert(count*length==d*e);
        grid << d << ',' << e << ',' << d*e << ',' << count << ',' << length << '\n';
    }
    push << "prime,n,m,k,fiber,unit,composite,projected\n";
    for (int p : {2,3,5,7}) for (int n=1; n<=60; ++n)
        for (int m=1; m<=n; ++m) if (n%m==0)
            for (int k=1; k<=m; ++k) if (m%k==0) {
                std::vector<int> first(m), direct(k), both(k), proj(m), unit(m);
                for (int i=0; i<n; ++i) {
                    int u=(i*i+i+1)%p, j=i%m;
                    first[j]+=u; direct[i%k]+=u; proj[j]+=u*(2*j+1); ++unit[j];
                }
                int checksum=0;
                for (int j=0; j<m; ++j) {
                    assert(unit[j]*m==n && proj[j]==first[j]*(2*j+1));
                    both[j%k]+=first[j];
                    checksum=(checksum+proj[j])%p;
                }
                assert(direct==both);
                push << p << ',' << n << ',' << m << ',' << k << ',' << unit[0] << ','
                     << unit[0]%p << ',' << both[0]%p << ',' << checksum << '\n';
            }
    tail << "hundredths,millionths\n";
    // Independent quadrature of the standard normal from 0 to the threshold.
    for (int j=-300; j<=300; ++j) {
        constexpr int n=1024;
        double h=j/(100.0*n), sum=0;
        for (int i=0; i<=n; ++i) {
            double x=h*i;
            sum+=(i==0 || i==n ? 1 : (i%2 ? 4 : 2))*std::exp(-x*x/2);
        }
        double r=0.5-h*sum/(3*std::sqrt(2*std::numbers::pi));
        tail << j << ',' << std::lround(1e6*r) << '\n';
    }
    grid.close(); push.close(); tail.close();
    assert(grid && push && tail);
}
