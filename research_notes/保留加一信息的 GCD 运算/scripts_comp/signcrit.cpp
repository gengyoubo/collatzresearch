// signcrit.cpp : all primitive necklaces (Lyndon words) of length S<=SMAX, R>=1.
// For each word: c_t, D=2^S-3^R, G=gcd(c,|D|), signed Q=D/G, positive-frame integer
// cycle X_t=c_t/G of X->(3X+Q)/2 (odd), X/2 (even).
// (1) pairwise crossing classification (positive frame), all position pairs, all integer offsets g
// (2) K-window signed 2-adic residue product criterion vs symmetric version
// (3) continued-fraction / Euclid statistics of c/|D|
// Exact integer arithmetic (__int128) for all sign decisions; logs only to locate candidate g.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <string>
using namespace std;
typedef long long ll; typedef __int128 L;
static ll gcdll(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }
static L p3[64];
static int sgn(L v){ return v>0?1:(v<0?-1:0); }
// sign(3^g X - Y) for integer g (possibly negative)
static int cmp3(int g, L X, L Y){ if(g>=0) return sgn(p3[g]*X - Y); return sgn(X - p3[-g]*Y); }

struct Cls { ll words=0, wcross=0, cross=0, P=0, N=0, g0=0, g1=0, ruleP=0, ruleN=0, idfail=0, crossg2=0; };
static map<pair<int,int>,Cls> C;
static int bucket(ll a){ if(a==1) return 1; if(a<50) return 2; if(a<1000) return 3; if(a<100000) return 4; return 5; }

// K-window criterion counters: [sign][K-index] -> fired signed / fired symmetric / total
static const int KS[]={0,1,2,3,4,6,8,12,16,20,24}; static const int NK=11;
static ll kTot[2][25], kSig[2][25][NK], kSym[2][25][NK];
// CF stats [sign][S]
static double cfN[2][25], cfEven[2][25], cfLarNeg[2][25], cfCnt[2][25], cfSgnEven[2][25];
static vector<string> cycWords;

static int cf_len(L a, L b){ int n=0; while(b){ L q=a/b, r=a-q*b; a=b; b=r; n++; } return n; }
// nearest-integer CF: returns steps, counts negative remainders
static int lar(L a, L b, int &neg){ int n=0; neg=0; while(b){ L q=a/b, r=a-q*b; if(2*r>b){ r-=b; q++; } if(r<0){ neg++; r=-r; } a=b; b=r; n++; } return n; }
// floor-based CF of a/b with b>0, a any sign
static int cf_len_signed(L a, L b){ int n=0; while(b){ L q=a/b; if((a%b)!=0 && ((a<0)!=(b<0))) q--; L r=a-q*b; a=b; b=r; n++; } return n; }

static void process(const vector<int>& w){
  int S=w.size(), R=0; for(int b:w) R+=b;
  ll D=(1LL<<S)-(ll)p3[R];
  if(D==0) return;
  // c_0 = sum_{w_i=1} 2^i 3^{R-N(i+1)}
  vector<ll> c(S+1); ll c0=0; int Nn=0;
  for(int i=0;i<S;i++){ if(w[i]){ Nn++; c0+=(1LL<<i)*(ll)p3[R-Nn]; } }
  c[0]=c0;
  for(int t=0;t<S;t++){ L v = w[t]? (L)3*c[t]+D : (L)c[t]; if(v%2!=0){ fprintf(stderr,"parity err\n"); exit(1);} c[t+1]=(ll)(v/2); }
  if(c[S]!=c[0]){ fprintf(stderr,"closure err\n"); exit(1); }
  ll aD = D<0?-D:D; ll G=gcdll(c0,aD); ll Q=D/G; ll aQ=Q<0?-Q:Q; int si = D>0?0:1;
  vector<L> X(S); for(int t=0;t<S;t++) X[t]=c[t]/G;
  if(aQ==1){ string s; for(int b:w) s.push_back('0'+b); cycWords.push_back(s+(Q>0?" Q=+1":" Q=-1")); }
  // ---- (1) crossings
  Cls &K = C[{(int)(Q>0?1:-1), bucket(aQ)}]; K.words++;
  vector<double> lx(S); for(int t=0;t<S;t++) lx[t]=log((double)X[t])/log(3.0);
  ll nc=0; bool allP=true, allN=true;
  for(int a=0;a<S;a++) for(int b=a+1;b<S;b++){
    int a1=a+1, b1=(b+1)%S; int del=w[b]-w[a];
    double psi0=lx[b]-lx[a], psi1=lx[b1]-lx[a1]-del;
    double lo=min(psi0,psi1), hi=max(psi0,psi1);
    for(int g=(int)floor(lo)-1; g<=(int)ceil(hi)+1; g++){
      int s0=cmp3(g,X[a],X[b]); int s1=cmp3(g+del,X[a1],X[b1]);
      if(s0==0||s1==0){ fprintf(stderr,"tie\n"); exit(1);}
      if(s0==s1) continue;
      nc++; K.cross++;
      int gg, u, v; L Xl, Xh; int d0, d1;
      if(g>=0){ gg=g; u=w[a]; v=w[b]; Xl=X[a]; Xh=X[b]; d0=s0; d1=s1; }
      else { gg=-g; u=w[b]; v=w[a]; Xl=X[b]; Xh=X[a]; d0=-s0; d1=-s1; }
      L Delta = p3[gg]*Xl - Xh; // low-row comparison before
      L post = 3*Delta + (L)Q*(p3[gg]*u - v);
      if(sgn(post)!=d1) K.idfail++;
      L j = Delta<0?-Delta:Delta;
      bool okIneq = 3*j < (p3[gg]*u - v);
      if(g==0) K.g0++; else if(gg==1) K.g1++; else K.crossg2++;
      bool isP = (d0<0 && d1>0), isN=(d0>0 && d1<0);
      if(isP) K.P++; if(isN) K.N++;
      if(!(isP && gg>=2 && okIneq)) allP=false;
      if(!(isN && gg>=2 && okIneq)) allN=false;
    }
  }
  if(nc>0) K.wcross++;
  if(allP) K.ruleP++; if(allN) K.ruleN++;
  // ---- (2) K-window residue product criterion
  double Lam = S*log(2.0)-R*log(3.0); double aLam=fabs(Lam);
  kTot[si][S]++;
  for(int ki=0;ki<NK;ki++){
    int Kb=KS[ki]; if(Kb>S) Kb=S;
    double sSig=0, sSym=0; L M=(L)1<<Kb;
    // inverse of D mod 2^Kb
    L Dm=((L)D% M + M)%M, inv=1; for(int it=0;it<7;it++) inv = (inv*(2-Dm*inv%M+ 4*M))%M; // Newton, enough for Kb<=24
    if(Kb>0 && (Dm*inv)%M!=1){ fprintf(stderr,"inv err\n"); exit(1);}
    for(int t=0;t<S;t++) if(w[t]){
      L rho = Kb? ((L)(c[t]%(ll)M)*inv)%M : 0; // x_t mod 2^Kb (3x+1 frame)
      double Lsig, Lsym;
      if(Kb==0){ Lsig=1; Lsym=1; }
      else if(D>0){ Lsig = rho? (double)rho : (double)M; Lsym = rho? (double)min(rho, M-rho) : (double)M; }
      else { Lsig = rho? (double)(M-rho) : (double)M; Lsym = rho? (double)min(rho, M-rho) : (double)M; }
      if(D>0){ sSig+=log1p(1.0/(3*Lsig)); sSym+=log1p(1.0/(3*Lsym)); }
      else { sSig+=-log1p(-1.0/(3*Lsig)); sSym+=-log1p(-1.0/(3*Lsym)); }
    }
    double tol=1e-12*(1+aLam);
    if(sSig < aLam - tol) kSig[si][S][ki]++;
    if(sSym < aLam - tol) kSym[si][S][ki]++;
  }
  // ---- (3) CF stats of c0/|D| (Lyndon rotation)
  int n=cf_len(c0,aD); int neg; lar(c0,aD,neg); int ns=cf_len_signed((L)c0*(D>0?1:-1), aD);
  cfCnt[si][S]++; cfN[si][S]+=n; cfEven[si][S]+=(n%2==0); cfLarNeg[si][S]+=neg; cfSgnEven[si][S]+=(ns%2==0);
}

// Duval: Lyndon words of length exactly n over {0,1}
static void lyndon(int n){
  vector<int> a(n+1,0); int t=1; // FKM algorithm
  // iterative FKM generating prenecklaces; keep those with n % p == 0 and p==n
  vector<int> s(n+1,0);
  // simple recursive
  struct Gen { int n; vector<int> a; void run(int t,int p){ if(t>n){ if(p==n){ vector<int> w(a.begin()+1,a.end()); int R=0; for(int b:w)R+=b; if(R>=1) process(w);} return; }
      a[t]=a[t-p]; run(t+1,p); for(int j=a[t-p]+1;j<=1;j++){ a[t]=j; run(t+1,t);} } } G{n, vector<int>(n+1,0)};
  G.run(1,1);
}

int main(int argc,char**argv){
  int SMAX=argc>1?atoi(argv[1]):24;
  p3[0]=1; for(int i=1;i<64;i++) p3[i]=p3[i-1]*3;
  for(int S=1;S<=SMAX;S++) lyndon(S);
  printf("== |Q|=1 words found ==\n"); for(auto&s:cycWords) printf("%s\n",s.c_str());
  printf("== crossings (positive frame) by sign(Q), |Q|-bucket [1:|Q|=1, 2:<50, 3:<1000, 4:<1e5, 5:>=1e5] ==\n");
  printf("sgnQ bkt words wcross cross P N g0 g1 g>=2 ruleP(all P,g>=2,3j<3^g u-v) ruleN idfail\n");
  for(auto&kv:C){ auto&k=kv.second; printf("%+d %d %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",kv.first.first,kv.first.second,k.words,k.wcross,k.cross,k.P,k.N,k.g0,k.g1,k.crossg2,k.ruleP,k.ruleN,k.idfail); }
  printf("== K-window residue product criterion: fired(signed)/fired(symmetric)/total, aggregated S<=SMAX ==\n");
  for(int si=0;si<2;si++){ printf(si==0?"D>0:\n":"D<0:\n");
    for(int ki=0;ki<NK;ki++){ ll T=0,a=0,b=0; for(int S=1;S<=SMAX;S++){ T+=kTot[si][S]; a+=kSig[si][S][ki]; b+=kSym[si][S][ki]; }
      printf("  K=%2d  signed %lld  symmetric %lld  total %lld\n",KS[ki],a,b,T); }
    printf("  per S (K=min(8,S) signed/sym/total; K=S signed/sym):\n");
    for(int S=2;S<=SMAX;S++) if(kTot[si][S]) printf("   S=%2d  %lld/%lld/%lld   %lld/%lld\n",S,kSig[si][S][6],kSym[si][S][6],kTot[si][S],kSig[si][S][NK-1],kSym[si][S][NK-1]);
  }
  printf("== CF of c0/|D| (Lyndon rotation): S, [D>0] cnt meanLen P(even) meanLARneg P(signedCF even) | [D<0] same ==\n");
  for(int S=2;S<=SMAX;S++){ printf("S=%2d",S); for(int si=0;si<2;si++){ double n=cfCnt[si][S]; if(n>0) printf(" | %7.0f %6.3f %5.3f %6.3f %5.3f",n,cfN[si][S]/n,cfEven[si][S]/n,cfLarNeg[si][S]/n,cfSgnEven[si][S]/n); else printf(" | -"); } printf("\n"); }
}
