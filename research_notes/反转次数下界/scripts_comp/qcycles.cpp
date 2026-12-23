// Search integer cycles of T(x)=(3x+s*q)/2 (x odd), x/2 (x even), x>0,
// s=+1 (3x+q) and s=-1 (3x-q, i.e. negative cycles of 3x+q).
// q odd, 3 not | q, q<=QMAX. Starting values odd x<=10q+1000.
// Only "primitive" cycles kept: gcd(all elements, q)=1.
// Output: s q S R minElement word   (word starts at the minimal element)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_set>
#include <unordered_map>
#include <string>
#include <set>
using namespace std;
typedef long long ll;
static ll g(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  int QMAX=argc>1?atoi(argv[1]):10000;
  ll total=0;
  for(int q=1;q<=QMAX;q+=2){ if(q%3==0) continue;
    for(int s=1;s>=-1;s-=2){
      ll Nmax=10LL*q+1000, L=64*Nmax;
      vector<unsigned char> st(L,0);
      set<ll> seenMin;
      vector<ll> path; unordered_map<ll,int> big;
      for(ll x0=1;x0<=Nmax;x0+=2){
        if(st[x0]) continue;
        path.clear(); big.clear();
        ll x=x0; int cycStart=-1; bool bad=false;
        while(true){
          if(x<=0){bad=true;break;}
          if(x<L){
            if(st[x]==2) break;
            if(st[x]==1){ for(int i=(int)path.size()-1;i>=0;i--) if(path[i]==x){cycStart=i;break;} break; }
            st[x]=1;
          } else {
            auto it=big.find(x); if(it!=big.end()){cycStart=it->second;break;}
            big[x]=path.size();
            if(x>(ll)3e17){bad=true;break;}
          }
          path.push_back(x);
          x = (x&1)? (3*x+s*q)/2 : x/2;
        }
        for(ll v:path) if(v>0&&v<L) st[v]=2;
        if(cycStart>=0){
          ll mn=path[cycStart],G=0; int im=cycStart;
          for(int i=cycStart;i<(int)path.size();i++){ if(path[i]<mn){mn=path[i];im=i;} G=g(G,path[i]); }
          if(g(G,q)!=1) continue;
          if(seenMin.count(mn)) continue; seenMin.insert(mn);
          int S=path.size()-cycStart,R=0; string w;
          for(int k=0;k<S;k++){ ll v=path[cycStart+(im-cycStart+k)%S]; w.push_back('0'+(v&1)); R+=v&1; }
          printf("%d %d %d %d %lld %s\n",s,q,S,R,mn,w.c_str()); total++;
        }
      }
    }
  }
  fprintf(stderr,"cycles %lld\n",total);
}
