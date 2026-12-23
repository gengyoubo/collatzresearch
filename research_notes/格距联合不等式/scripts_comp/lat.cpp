// Candidate F(w) for joint inequality b_w*F(w) >= 1.
// Values y_t = c_t/|D| (positive cycle of 3x+sign(D)), or y_t = n_t/q for integer T_{eps q} cycles.
// We work with integer numerators v_t (c_t, resp. n_t) and denominator Den (|D|, resp. q).
// F1 = min v / Den
// F2a = min nonzero |v_u - 3^g v_v| / Den, u!=v, 0<=g<=GMAX     (shift comparison, e=0)
// F2b = min nonzero |2^e v_u - 3^g v_v| / Den, u!=v, 0<=e,g<=4 (small-exponent comparisons)
// F3 = min nonzero |sum_{i<=3} l_i v_{u_i}| / Den, l_i in {0,+-1,+-2} (positions may repeat)
// Mode L: enumerate Lyndon words S<=SMAX;  Mode Q: read "s q S R mn word" lines (integer cycles).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <string>
using namespace std;
typedef long long ll; typedef __int128 L;
static L ab(L x){return x<0?-x:x;}
static void pr(L x,char*buf){ if(x==0){strcpy(buf,"0");return;} char t[64];int n=0;bool neg=x<0;if(neg)x=-x;while(x){t[n++]='0'+(int)(x%10);x/=10;} int k=0;if(neg)buf[k++]='-';while(n)buf[k++]=t[--n];buf[k]=0;}
static L gcdL(L a,L b){a=ab(a);b=ab(b);while(b){L t=a%b;a=b;b=t;}return a;}
struct Res{L m1,m2a,m2b,m3;};
static Res compute(const vector<L>&v,int GMAX,bool doF3){
  int S=v.size(); Res r; r.m1=v[0]; for(L x:v) if(x<r.m1) r.m1=x;
  L INF=((L)1)<<120; r.m2a=INF; r.m2b=INF; r.m3=INF;
  vector<L> p3(GMAX+1); p3[0]=1; for(int g=1;g<=GMAX;g++) p3[g]=p3[g-1]*3;
  for(int u=0;u<S;u++) for(int w=0;w<S;w++){ if(u==w) continue;
    for(int g=0;g<=GMAX;g++){ L d=ab(v[u]-p3[g]*v[w]); if(d && d<r.m2a) r.m2a=d; }
    for(int e=0;e<=4;e++) for(int g=0;g<=4&&g<=GMAX;g++){ L d=ab((v[u]<<e)-p3[g]*v[w]); if(d&&d<r.m2b) r.m2b=d; } }
  if(doF3){
    vector<L> P; P.reserve(S*S*16+1); P.push_back(0);
    int lam[4]={-2,-1,1,2};
    for(int u=0;u<S;u++) for(int a=0;a<4;a++){ P.push_back(lam[a]*v[u]);
      for(int w=u;w<S;w++) for(int b=0;b<4;b++) P.push_back(lam[a]*v[u]+lam[b]*v[w]); }
    sort(P.begin(),P.end()); P.erase(unique(P.begin(),P.end()),P.end());
    for(L x:P) if(x && ab(x)<r.m3) r.m3=ab(x);
    for(int w=0;w<S;w++) for(int b=0;b<4;b++){ L tgt=-(L)lam[b]*v[w];
      auto it=lower_bound(P.begin(),P.end(),tgt);
      // nearest values != tgt
      auto j=it; while(j!=P.end() && *j==tgt) ++j; if(j!=P.end()){L d=*j-tgt; if(d<r.m3) r.m3=d;}
      if(it!=P.begin()){ auto k=it; --k; L d=tgt-*k; if(d<r.m3) r.m3=d; } }
  }
  return r;
}
int main(int argc,char**argv){
  char mode=argv[1][0];
  char b1[64],b2[64],b3[64],b4[64],b5[64],b6[64],b7[64];
  if(mode=='L'){
    int SMAX=atoi(argv[2]);
    // FKM Lyndon generation for each n
    int SMIN=argc>3?atoi(argv[3]):1; for(int n=SMIN;n<=SMAX;n++){
      vector<int> a(n+1,0); int i=n; // generate prenecklaces; keep those with n%p==0 and p==n
      // standard algorithm
      vector<int> w(n+1,0); int t=1,p=1;
      // iterative FKM
      a.assign(n+1,0); i=n;
      // use Duval's next-word method
      vector<int> s; s.push_back(0); // start "0"
      while(true){
        if((int)s.size()==n){
          // word s of length n Lyndon
          int S=n,K=0; for(int x:s) K+=x;
          L D=((L)1<<S); L p3=1; for(int k=0;k<K;k++) p3*=3; D-=p3;
          if(D!=0){
            // c0
            L A=1,rr=0; for(int j=0;j<S;j++){ if(s[j]){ rr=3*rr+((L)1<<j); A*=3;} }
            vector<L> c(S); c[0]=rr; bool ok=true;
            for(int j=0;j<S-1;j++){ L nx = s[j]? 3*c[j]+D : c[j]; if(nx%2){ok=false;} c[j+1]=nx/2; }
            L chk = s[S-1]? 3*c[S-1]+D : c[S-1]; if(chk!=2*c[0]) ok=false;
            L Dab=ab(D); L G=gcdL(c[0],Dab); L b=Dab/G;
            Res r=compute(c,K,true);
            string ws; for(int x:s) ws.push_back('0'+x);
            pr(D,b1);pr(b,b2);pr(r.m1,b3);pr(r.m2a,b4);pr(r.m2b,b5);pr(r.m3,b6);
            printf("%d %d %s %s %s %s %s %s %s%s\n",S,K,b1,b2,b3,b4,b5,b6,ws.c_str(),ok?"":" BAD");
          }
        }
        // next Lyndon word (Duval): repeat s to length n, increment
        int m=s.size(); while((int)s.size()<n) s.push_back(s[s.size()-m]);
        while(!s.empty() && s.back()==1) s.pop_back();
        if(s.empty()) break; s.back()=1;
      }
    }
  } else {
    // Q mode: line: s q S R mn word ; SF3MAX in argv[2]
    int SF3=atoi(argv[2]); int sg,q,S,R; ll mn; static char wd[100000];
    while(scanf("%d %d %d %d %lld %s",&sg,&q,&S,&R,&mn,wd)==6){
      vector<L> v(S); L x=mn; bool ok=true;
      for(int j=0;j<S;j++){ v[j]=x; if((int)(x&1)!=wd[j]-'0') ok=false; x = (x&1)? (3*x+(L)sg*q)/2 : x/2; }
      if(x!=mn) ok=false;
      int GM=R<30?R:30;
      Res r=compute(v,GM,S<=SF3);
      pr(r.m1,b3);pr(r.m2a,b4);pr(r.m2b,b5);pr(S<=SF3?r.m3:-1,b6);
      printf("%d %d %d %d %s %s %s %s %s\n",sg,q,S,R,b3,b4,b5,b6,ok?"ok":"BAD");
    }
  }
}
