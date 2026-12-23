// Enumerate all primitive binary necklaces of length S=3a with R=3b ones,
// gcd(a,b)=1, compute the rational 3x+1 cycle x_t=c_t/D, D=2^S-3^R, and
// the order-reversal count M_flip = #cyclic sign changes of
// f_t = sgn(y_{t+a}-y_t),  y_t = 3^{-h_t} x_t,  h_t = N(t) - (b/a) t.
// Also: W (as integer aW), the integer-cycle upper bound, sign changes of the
// scale-a second difference I_t = sgn(y_t - 2y_{t+a} + y_{t+2a}), and the
// reduced denominator q = |D|/gcd(|D|,c_0) (cycle is an integer cycle of 3x+q
// if D>0, of 3x-q if D<0).
// usage: enum_mflip amax  > out
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <vector>
#include <algorithm>
using namespace std;
typedef __int128 I;
typedef long long ll;
static I p3[64];
static int sg(I v){return v>0?1:(v<0?-1:0);}
static ll gcdl(ll x,ll y){if(x<0)x=-x;if(y<0)y=-y;while(y){ll t=x%y;x=y;y=t;}return x;}
static ll gcdI(I x, ll y){ if(x<0)x=-x; if(y<0)y=-y; ll r=(ll)(x%(I)y); return gcdl(y,r);}
static int changes(const vector<int>&f,int &zeros){
  vector<int> g; zeros=0;
  for(int v:f){ if(v) g.push_back(v); else zeros++; }
  int n=g.size(),c=0; for(int i=0;i<n;i++) if(g[i]!=g[(i+1)%n]) c++; return c;
}
int main(int argc,char**argv){
  int amax=argc>1?atoi(argv[1]):8;
  p3[0]=1; for(int i=1;i<64;i++) p3[i]=p3[i-1]*3;
  FILE* fint=fopen("integer_like.txt","w");   // necklaces with q<=10^4
  FILE* fw=fopen("mw_table.csv","w");         // a,b,aW,M,Ich,count
  fprintf(fw,"a,b,aW,M,Ich,count\n");
  for(int a=2;a<=amax;a++) for(int b=1;b<a;b++){
    if(gcdl(a,b)!=1) continue;
    int S=3*a,R=3*b; ll D=(1LL<<S)-(ll)p3[R]; int sD=D>0?1:-1;
    uint32_t mask=(S==32)?0xffffffffu:((1u<<S)-1);
    map<int,ll> hist; map<tuple<int,int,int>,ll> tab;
    ll N=0,ties=0,tiesI=0,Wlt3=0,viol=0,violAll=0; int minaW=1<<30,minaW2=1<<30,maxaW2=-1;
    ll eqI=0; int minM=1<<30;
    // Gosper over all S-bit words with R ones
    uint32_t w=(R==32)?0xffffffffu:((1u<<R)-1);
    vector<int> bit(S),N0(S+1),ah(S); vector<I> c(S);
    while(true){
      // canonical (strictly smallest rotation => primitive)
      bool can=true;
      for(int k=1;k<S&&can;k++){ uint32_t r=((w>>k)|(w<<(S-k)))&mask; if(r<=w) can=false; }
      if(can){
        N++;
        for(int t=0;t<S;t++) bit[t]=(w>>t)&1;
        N0[0]=0; for(int t=0;t<S;t++) N0[t+1]=N0[t]+bit[t];
        int mn=1<<30,mx=-(1<<30);
        for(int t=0;t<S;t++){ ah[t]=a*N0[t]-b*t; mn=min(mn,ah[t]); mx=max(mx,ah[t]); }
        int aW=mx-mn;
        // c_0
        I c0=0; for(int i=0;i<S;i++) if(bit[i]) c0+=p3[N0[S]-N0[i+1]]*((I)1<<i);
        c[0]=c0;
        for(int t=0;t<S-1;t++){ I v=(bit[t]?3*c[t]+D:c[t]); if(v%2!=0){fprintf(stderr,"parity err\n");return 1;} c[t+1]=v/2; }
        { I v=(bit[S-1]?3*c[S-1]+D:c[S-1]); if(v/2!=c0||v%2){fprintf(stderr,"closure err\n");return 1;} }
        vector<int> f(S),Is(S);
        for(int t=0;t<S;t++){
          int t1=(t+a)%S,t2=(t+2*a)%S;
          int g=(N0[t]<=N0[t1]?0:0); // compute N(t,t+a)
          int Nta = (t+a<=S)? N0[t+a]-N0[t] : (N0[S]-N0[t])+N0[t+a-S];
          g=Nta-b; // h_{t+a}-h_t
          int m=max(g,0);
          f[t]=sD*sg(p3[m-g]*c[t1]-p3[m]*c[t]);
          int Nt2a = (t+2*a<=S)? N0[t+2*a]-N0[t] : (N0[S]-N0[t])+N0[t+2*a-S];
          int e1=g,e2=Nt2a-2*b; int mm=max(0,max(e1,e2));
          Is[t]=sD*sg(p3[mm]*c[t]-2*p3[mm-e1]*c[t1]+p3[mm-e2]*c[t2]);
        }
        int z,zI; int M=changes(f,z); int Ich=changes(Is,zI);
        if(z) ties++; if(zI) tiesI++;
        hist[M]++; tab[make_tuple(aW,M,Ich)]++;
        if(Ich==M) eqI++;
        minM=min(minM,M); minaW=min(minaW,aW);
        if(M==2){minaW2=min(minaW2,aW);maxaW2=max(maxaW2,aW);}
        int bnd=max(aW-(3*a-b)+1,0)+max(aW-(2*a+b)+1,0);
        if(aW<3*a){ Wlt3++; if(M>bnd) viol++; }
        ll q=(ll)((D>0?D:-D)/gcdI(c0,D));
        if(q<=10000){
          fprintf(fint,"%d %d %lld %c %d %d %d ",a,b,q,D>0?'+':'-',aW,M,Ich);
          for(int t=0;t<S;t++) fputc('0'+bit[t],fint); fputc('\n',fint);
        }
      }
      if(w==0) break;
      uint32_t cc=w&-w, r=w+cc; if(r==0||(r&~mask)) break;
      w=(((r^w)>>2)/cc)|r; if(w&~mask) break;
    }
    printf("a=%d b=%d S=%d R=%d D%s N=%lld ties=%lld tiesI=%lld minM=%d hist:",a,b,S,R,D>0?">0":"<0",N,ties,tiesI,minM);
    for(auto&kv:hist) printf(" %d:%lld",kv.first,kv.second);
    printf(" | minaW=%d (3a-b+1=%d) M2 aW-range=[%d,%d] W<3:%lld boundViol:%lld Ich==M:%lld\n",
      minaW,3*a-b+1,minaW2,maxaW2,Wlt3,viol,eqI);
    fflush(stdout);
    for(auto&kv:tab) fprintf(fw,"%d,%d,%d,%d,%d,%lld\n",a,b,get<0>(kv.first),get<1>(kv.first),get<2>(kv.first),kv.second);
  }
  fclose(fint); fclose(fw);
}
