// High-precision floating GSO LLL generator, exact integer row operations.
// Proof validity depends only on the separately checked integer basis certificate.
// Input: n, delta_numerator, delta_denominator, then an arrow-form integer basis.
// Output: n and candidate basis rows. Floating GSO does not certify any theorem.
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <iostream>
#include <stdexcept>
#include <vector>
using Z=mpz_class;
using Q=mpf_class;

Z nearest(const Q& x) {
    Q y=x+Q(0.5);
    mpf_floor(y.get_mpf_t(),y.get_mpf_t());
    Z z; mpz_set_f(z.get_mpz_t(),y.get_mpf_t());
    return z;
}

int main() {
    int n; long dn,dd;
    if(!(std::cin>>n>>dn>>dd) || n<1 || dd<=0) return 2;
    Q delta=Q(dn)/Q(dd);
    if(delta<=Q(0.25)||delta>=1) return 3;
    std::vector<std::vector<Z>> b(n,std::vector<Z>(n));
    for(auto& row:b)for(auto& x:row)std::cin>>x;
    if(!std::cin)return 4;
    mp_bitcnt_t bits=0;
    for(const auto& row:b)for(const auto& x:row)
        bits=std::max(bits,static_cast<mp_bitcnt_t>(mpz_sizeinbase(x.get_mpz_t(),2)));
    bits+=512+4*n;
    mpf_set_default_prec(bits);
    std::cerr<<"floating_GSO_precision_bits="<<bits<<"\n";
    std::vector<std::vector<Q>> mu(n,std::vector<Q>(n));
    std::vector<Q> norm(n);
    // In the supplied congruence-kernel basis, the nonzero entries of row i
    // lie in columns 0 and i. Its initial orthogonal vectors are diagonal.
    if(b[0][0]==0) return 5;
    for(int i=0;i<n;i++) {
        if(b[i][i]==0)return 6;
        for(int j=0;j<n;j++)if(j!=0 && j!=i && b[i][j]!=0)return 7;
        norm[i]=Q(b[i][i]*b[i][i]);
        if(i) { mu[i][0]=Q(b[i][0])/Q(b[0][0]); }
    }
    long reductions=0,swaps=0,loops=0;
    auto start=std::chrono::steady_clock::now();
    int k=1;
    while(k<n) {
        if(++loops>2000000)return 11;
        for(int j=k-1;j>=0;j--) {
            if(abs(mu[k][j])>Q(0.5)) {
                Z r=nearest(mu[k][j]);
                if(r!=0) {
                    for(int c=0;c<n;c++)b[k][c]-=r*b[j][c];
                    for(int c=0;c<j;c++)mu[k][c]-=Q(r)*mu[j][c];
                    mu[k][j]-=Q(r);
                    ++reductions;
                }
            }
        }
        if(norm[k]>=(delta-mu[k][k-1]*mu[k][k-1])*norm[k-1]) {
            ++k;
        } else {
            Q m=mu[k][k-1];
            Q beta=norm[k]+m*m*norm[k-1];
            if(beta<=0)return 8;
            Q newmu=m*norm[k-1]/beta;
            norm[k]=norm[k]*norm[k-1]/beta;
            norm[k-1]=beta;
            for(int i=k+1;i<n;i++) {
                Q old=mu[i][k];
                mu[i][k]=mu[i][k-1]-m*old;
                mu[i][k-1]=old+newmu*mu[i][k];
            }
            for(int j=0;j<k-1;j++)std::swap(mu[k][j],mu[k-1][j]);
            mu[k][k-1]=newmu;
            std::swap(b[k],b[k-1]);
            ++swaps;
            k=std::max(1,k-1);
            if(swaps%10000==0) {
                double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
                std::cerr<<"swaps="<<swaps<<" k="<<k<<" seconds="<<sec<<"\n";
            }
        }
    }
    for(int i=1;i<n;i++) {
        for(int j=0;j<i;j++)if(abs(mu[i][j])>Q(0.5))return 9;
        if(norm[i]<(delta-mu[i][i-1]*mu[i][i-1])*norm[i-1])return 10;
    }
    double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cerr<<"finished n="<<n<<" swaps="<<swaps<<" reductions="<<reductions<<" loops="<<loops<<" seconds="<<sec<<"\n";
    std::cout<<n<<"\n";
    for(const auto& row:b) {
        for(int j=0;j<n;j++)std::cout<<row[j]<<(j+1==n?'\n':' ');
    }
}
