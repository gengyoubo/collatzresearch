// g++ -O3 -std=c++17 reversal_sieve.cpp -o reversal_sieve
#include <iostream>
#include <vector>
#include <cassert>
#include <cstdint>
#include <cstdlib>
using std::vector;
using i64 = int64_t;
using u64 = uint64_t;
using U = __uint128_t;
constexpr i64 a=114208327604LL,b=72057431991LL;
i64 slack, top;
#ifdef SECOND_PASS
constexpr int F=32,K=26,N=500;
#else
constexpr int F=29,K=28,N=500;
#endif
constexpr U cap=U(1)<<73;
bool inside(i64 h){return -slack<=h && h<=top;}
bool past(U x,i64 h,int n){
    if(x%3==0)return false;
    if(!n)return true;
    if(inside(h+b) && past(2*x,h+b,n-1))return true;
    return x%3==2 && inside(h+b-a) && past((2*x-1)/3,h+b-a,n-1);
}
int future(U x,int n){
    U y=9*x+2;
    i64 h=0,g=2*a;
    for(int i=0;i<n;i++){
        assert(x<(U(1)<<120) && y<(U(1)<<120));
        h+=(x&1)?a-b:-b;
        g+=(y&1)?a-b:-b;
        if(!inside(h)||!inside(g))return i;
        x=(x&1)?(3*x+1)/2:x/2;
        y=(y&1)?(3*y+1)/2:y/2;
    }
    return n;
}
void printU(U x){
    if(x>=10) printU(x/10);
    std::cout<<int(x%10);
}
void sieve(){
    std::cout<<"bounds "<<slack<<' '<<top<<std::endl;
    vector<u64> R{2},B{1};
    u64 m=3;
    for(int k=2;k<=K;k++){
        int n=(k*a-slack-1)/b;
        vector<u64> next;
        for(u64 r:R)for(int j=0;j<3;j++){
            u64 x=r+j*m;
            if(past(x,0,n)&&past(9*x+2,2*a,n))next.push_back(x);
        }
        R.swap(next);m*=3;
        if(k==K) std::cout<<"k "<<k<<" past "<<n<<" residues "<<R.size()<<std::endl;
    }
    for(int f=2;f<=F;f++){
        vector<u64> next;
        for(u64 r:B)for(int j=0;j<2;j++){
            u64 x=r+(u64(j)<<(f-1));
            if(future(x,f)==f)next.push_back(x);
        }
        B.swap(next);
        if(f==F) std::cout<<"f "<<f<<" residues "<<B.size()<<std::endl;
    }
    u64 inv=1,mask=(u64(1)<<F)-1;
    for(int i=0;i<6;i++)inv*=2-m*inv;
    assert((m*inv&mask)==1);
    U mod=U(m)<<F;
    u64 count=0,live=0;
    int best=0;
    U witness=0;
    for(u64 v:B){
      U x0=v,y0=9*x0+2,px=1,py=1;
      i64 h=0,g=2*a;
      for(int i=0;i<F;i++){
        if(x0&1){px*=3;h+=a;x0=3*x0+1;}
        if(y0&1){py*=3;g+=a;y0=3*y0+1;}
        h-=b;g-=b;x0/=2;y0/=2;
      }
      for(u64 r:R){
        U x=r+U(m)*(((v-r)*inv)&mask);
        if (r==R.front()) assert(x%m==r && (x&mask)==v);
        for(;x<cap;x+=mod){
            ++count;
            U X=x0+px*(x>>F),Y=y0+9*py*(x>>F);
            i64 l=h,u=g;
            int n=F;
            while(n<N){
                assert(X<(U(1)<<120) && Y<(U(1)<<120));
                l+=(X&1)?a-b:-b;
                u+=(Y&1)?a-b:-b;
                if(!inside(l)||!inside(u))break;
                X=(X&1)?(3*X+1)/2:X/2;
                Y=(Y&1)?(3*Y+1)/2:Y/2;
                ++n;
            }
            if(n>best){best=n;witness=x;}
            if(n==N)++live;
        }
      }
    }
    std::cout<<"tested "<<count<<" live "<<live<<" best "<<best<<" witness ";
    printU(witness);std::cout<<std::endl;
    if(witness) assert(future(witness,N)==best);
    if(live) std::abort();
}
int main(){
    constexpr i64 W=5*a/2, S=W-(3*a-b);
    for(int i=0;i<5;i++){
        slack=(i+1)*S/5;
        top=W-i*S/5;
        sieve();
    }
}
