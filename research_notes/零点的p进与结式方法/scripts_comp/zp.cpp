// Enumerate all words W of length 2p; x*_W = Y/(Dp^2 3^E) (m-adic version), count integer ones.
#include <bits/stdc++.h>
typedef __int128 L; using namespace std;
int m,p,qp; L Dp,Dp2; L pw2[64],pwm[64];
long long eqE=0,neqE=0; long long cntInt=0, cntE[64]={0}, cntIntE[64]={0}; double heur=0;
vector<pair<double,long long>> pts; // log2|x*|, x* (if fits)
vector<long long> smallpts;
string printL(L x){bool n=x<0;if(n)x=-x;string s;do{s+=char('0'+x%10);x/=10;}while(x);if(n)s+='-';reverse(s.begin(),s.end());return s;}
int w[64];
void dfs(int k,int N,L B,int N1,L B1){
  if(k==2*p){
    int N2=N; L B2=B; int e1=N1-qp,e2=N2-2*qp; int E=max(0,max(e1,e2));
    // Y = 2^{p+1} m^{E+qp-N1} B1 - m^{E+2qp-N2} B2
    L Y=pw2[p+1]*pwm[E-e1]*B1 - pwm[E-e2]*B2;
    cntE[E]++; heur+=1.0/(double)Dp2/pow((double)m,E);
    L den=Dp2*pwm[E];
    if(Y%den==0){ L x=Y/den; cntInt++; cntIntE[E]++; if(E>=1){ if(e1==e2) eqE++; else neqE++; }
      double lx = x==0? -1 : log2((double)(x<0?-x:x));
      pts.push_back({lx,(long long)x});
    }
    return;}
  if(k==p){N1=N;B1=B;}
  for(int b=0;b<2;b++){ w[k]=b; // x_{k+1}=(m^b x_k + b)/2 : B_{k+1}= m^b B_k + b 2^k
    dfs(k+1,N+b,(b?m*B:B)+(b?pw2[k]:0),N1,B1);}
}
int main(int argc,char**argv){
  m=atoi(argv[1]);p=atoi(argv[2]);qp=atoi(argv[3]);
  pw2[0]=1;pwm[0]=1;for(int i=1;i<64;i++){pw2[i]=pw2[i-1]*2;pwm[i]=pwm[i-1]*m; if(pwm[i]>((L)1<<100))pwm[i]=pwm[i-1];}
  Dp=pw2[p]-pwm[qp]; Dp2=Dp*Dp;
  dfs(0,0,0,0,0);
  double mu=(double)Dp2/pow(4.0,p);
  printf("m=%d p=%d q'=%d Dp=%s words=%.0f intpts=%lld heur(sum m^-E/Dp^2)=%.2f log2(1/mu)=%.2f\n",m,p,qp,printL(Dp).c_str(),pow(4.0,p),cntInt,heur,-log2(mu));
  printf("  by E: ");for(int e=0;e<10;e++) if(cntE[e]) printf("E=%d:%lld/%lld(%.3g, x m^E=%.3g) ",e,cntIntE[e],cntE[e],(double)cntIntE[e]/cntE[e],(double)cntIntE[e]/cntE[e]*pow((double)m,e)*(double)Dp2);printf("\n");
  printf("  int pts with E>=1: e1==e2: %lld, e1!=e2: %lld\n",eqE,neqE);
  sort(pts.begin(),pts.end());
  // histogram of log2|x*| relative to log2(1/mu)
  map<int,int> h; for(auto&q:pts) h[(int)floor(q.first-(-log2(mu)))]++;
  printf("  hist floor(log2|x*| - log2(1/mu)): ");for(auto&kv:h)printf("%d:%d ",kv.first,kv.second);printf("\n");
  vector<long long> xs; for(auto&q:pts) xs.push_back(q.second); sort(xs.begin(),xs.end());
  printf("  smallest |x*|: ");{vector<long long> a=xs;sort(a.begin(),a.end(),[](long long u,long long v){return llabs(u)<llabs(v);});for(int i=0;i<min((int)a.size(),25);i++)printf("%lld ",a[i]);}printf("\n");
  if(argc>4){FILE*f=fopen(argv[4],"w");for(auto x:xs)fprintf(f,"%lld\n",x);fclose(f);}
}
