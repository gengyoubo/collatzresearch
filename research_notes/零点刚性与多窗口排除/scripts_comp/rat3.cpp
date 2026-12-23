// 3x+1 positive rational cycles (Lyndon words, S<=Smax), all windows 1<=p<S, 0<=q<=p. exact __int128.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <string>
typedef __int128 L; typedef long long ll;
L P3[80],P2[80];
L gcdL(L a,L b){if(a<0)a=-a;if(b<0)b=-b;while(b){L t=a%b;a=b;b=t;}return a;}
L rad(L n){L r=1;for(L p=2;p*p<=n;p++) if(n%p==0){r*=p;while(n%p==0)n/=p;} if(n>1)r*=n;return r;}
int Smax; 
ll words=0,pairs=0,zpairs=0,z_b1=0,z_gcd1_bgt1=0,z_viol_bDp2=0,z_viol_rad=0,z_prop=0,z_nonprop_bgt1=0;
ll cand_bDp2=0,cand_bDp2_z=0, comp_checked=0, comp_fail=0;
std::map<std::string,ll> eo; ll eo_cex_par=0; ll eo_cex=0, eo_cex_gcd1=0;
std::vector<std::string> zlog; std::map<std::string,ll> cexw;
void process(const std::vector<int>&w){
  int S=w.size(),K=0; for(int c:w)K+=c; if(K==0) return; if(P2[S]<=P3[K]) return;
  words++;
  L A=0; for(int i=0;i<S;i++) if(w[i]) A=3*A+P2[i];
  L D=P2[S]-P3[K];
  std::vector<L> As(S); As[0]=A; for(int i=0;i<S-1;i++){ if(w[i]) {As[i+1]=(3*As[i]+D); As[i+1]/=2;} else As[i+1]=As[i]/2; }
  // check closure
  { L a=As[S-1]; L nx = w[S-1]? (3*a+D)/2 : a/2; if(nx!=As[0]) {printf("closure fail\n"); exit(1);} }
  L b=D/gcdL(As[0],D); L rb=rad(b);
  std::vector<int> pre(4*S+1,0); for(int i=0;i<4*S;i++) pre[i+1]=pre[i]+w[i%S];
  // store zero sets for complement check
  std::map<std::pair<int,int>,std::vector<int>> Zs;
  std::string ws; for(int c:w) ws+=char('0'+c);
  for(int p=1;p<S;p++) for(int q=0;q<=p;q++){
    pairs++;
    bool tl=true,alt=true,Z=false,sm=false; std::vector<int> zp;
    for(int t=0;t<S;t++){
      int n1=pre[t+p]-pre[t], n2=pre[t+2*p]-pre[t];
      int e1=n1-q,e2=n2-2*q; int E=0; if(e1>E)E=e1; if(e2>E)E=e2; int mn=0; if(e1<mn)mn=e1; if(e2<mn)mn=e2;
      if(E-mn>1) tl=false;
      L J=P3[E]*As[t]-2*P3[E-e1]*As[(t+p)%S]+P3[E-e2]*As[(t+2*p)%S];
      if(J==0){Z=true;zp.push_back(t);} else { L aJ=J<0?-J:J; if(aJ<D) sm=true; }
      // a_t = 3^{q-n1} x_{t+p}/x_t <1
      L lhs,rhs; if(q-n1>=0){lhs=P3[q-n1]*As[(t+p)%S]; rhs=As[t];} else {lhs=As[(t+p)%S]; rhs=P3[n1-q]*As[t];}
      if(lhs>=rhs) alt=false;
    }
    Zs[{p,q}]=zp;
    L Dp=P2[p]-P3[q]; L g=gcdL(D,Dp); bool prop=(ll)p*K==(ll)q*S; int gg=(int)gcdL(S,K); int aa=S/gg,bb=K/gg; ll det=(ll)aa*q-(ll)bb*p; bool par=(det==1||det==-1)&&p<=aa;
    bool bd = ((Dp*Dp)%b==0);
    if(b>1 && bd && !prop){cand_bDp2++; if(Z) cand_bDp2_z++;}
    char key[64]; sprintf(key,"partner=%d tl=%d alt=%d gcd1=%d Z=%d small=%d",par,tl,alt,g==1,Z,sm); eo[key]++;
    if(tl&&alt&&!Z&&!sm){eo_cex++; if(g==1) eo_cex_gcd1++; if(par) eo_cex_par++; cexw[std::to_string(p)+","+std::to_string(q)+" (S,K)="+std::to_string(S)+","+std::to_string(K)]++; }
    if(Z){ zpairs++; if(b==1) z_b1++; if(g==1&&b>1) z_gcd1_bgt1++; if(!bd) z_viol_bDp2++; if(Dp%rb!=0) z_viol_rad++; if(prop) z_prop++; else if(b>1) z_nonprop_bgt1++;
      if(b>1 && !prop && zlog.size()<400){ char buf[400]; sprintf(buf,"w=%s S=%d K=%d D=%lld b=%lld (p,q)=(%d,%d) Dp=%lld gcd=%lld #Z=%d tl=%d alt=%d", ws.c_str(),S,K,(ll)D,(ll)b,p,q,(ll)Dp,(ll)g,(int)zp.size(),tl,alt); zlog.push_back(buf);} 
      if(b==1){ printf("b=1 zero: w=%s (p,q)=(%d,%d) zeros=%d\n",ws.c_str(),p,q,(int)zp.size()); }
    }
  }
  // complement identity: zeros(S-p,K-q) == zeros(p,q)+2p mod S
  for(auto&kv:Zs){ int p=kv.first.first,q=kv.first.second; int pc=S-p,qc=K-q; if(qc<0||qc>pc) continue; auto it=Zs.find({pc,qc}); if(it==Zs.end()) continue; comp_checked++;
    std::vector<int> sh; std::vector<char> mark(S,0); for(int t:kv.second) mark[(t+2*p)%S]=1; std::vector<char> m2(S,0); for(int t:it->second) m2[t]=1; if(mark!=m2) comp_fail++; }
}
int main(int argc,char**argv){
  Smax=atoi(argv[1]); P3[0]=P2[0]=1; for(int i=1;i<80;i++){P3[i]=P3[i-1]*3;P2[i]=P2[i-1]*2;}
  for(int n=2;n<=Smax;n++){ // Duval: Lyndon words of length n
    std::vector<int> w(1,-1);
    while(!w.empty()){ w.back()++; int m=w.size(); if(m==n) process(w); while((int)w.size()<n) w.push_back(w[w.size()-m]); while(!w.empty()&&w.back()==1) w.pop_back(); }
  }
  printf("Smax=%d words=%lld pairs=%lld zero-pairs=%lld\n",Smax,words,pairs,zpairs);
  printf(" zeros with b=1: %lld ; zeros with gcd(D,Dp)=1 and b>1: %lld ; zeros violating b|Dp^2: %lld ; violating rad(b)|Dp: %lld\n",z_b1,z_gcd1_bgt1,z_viol_bDp2,z_viol_rad);
  printf(" zeros on proportional windows: %lld ; on non-proportional windows with b>1: %lld\n",z_prop,z_nonprop_bgt1);
  printf(" non-prop pairs with b>1 and b|Dp^2: %lld, of which with zeros: %lld\n",cand_bDp2,cand_bDp2_z);
  printf(" complement identity checked %lld, failures %lld\n",comp_checked,comp_fail);
  printf(" either-or table:\n"); for(auto&kv:eo) printf("   %s : %lld\n",kv.first.c_str(),kv.second);
  printf(" either-or counterexamples (tl&alt&!Z&!small): %lld (gcd1: %lld, partner: %lld)\n",eo_cex,eo_cex_gcd1,eo_cex_par);
  printf(" cex windows:\n"); for(auto&kv:cexw) printf("   (p,q)=%s : %lld\n",kv.first.c_str(),kv.second);
 printf(" sample nonprop zeros with b>1:\n"); for(auto&s:zlog) printf("   %s\n",s.c_str());
}
