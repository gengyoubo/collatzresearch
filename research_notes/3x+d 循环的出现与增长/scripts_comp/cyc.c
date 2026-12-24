// Enumerate primitive cycles of T(x)= x/2 (even), (3x+d)/2 (odd), starts 1..B (and negatives handled via sign of d)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef __int128 i128;
static long long gcdll(long long a,long long b){if(a<0)a=-a;if(b<0)b=-b;while(b){long long t=a%b;a=b;b=t;}return a;}
static inline i128 T(i128 x,long long d){ return (x&1)? (3*x+d)/2 : x/2; }
int main(int argc,char**argv){
  long long dmax=atoll(argv[1]); long long B=atoll(argv[2]); long long dmin = argc>3?atoll(argv[3]):1;
  int *mark=calloc(B+1,sizeof(int));
  for(long long ad=dmin; ad<=dmax; ad+=2){ if(ad%3==0) continue;
   for(int s=0;s<2;s++){ long long d = s? -ad: ad;
    for(long long i=0;i<=B;i++) mark[i]=0;
    for(long long x0=1;x0<=B;x0++){
      if(mark[x0]||gcdll(x0,d)!=1) continue;
      i128 x=x0; long long steps=0; int id=(int)x0; int hit=0; int big=0;
      while(1){
        if(x>0 && x<=B){ if(mark[(long long)x]){ hit = (mark[(long long)x]==id); break;} mark[(long long)x]=id; }
        x=T(x,d); steps++; if(x<=0) break;
        if(x > ((i128)1<<100)){ big=1; break; }
        if(steps>2000000){ big=2; break; }
      }
      if(big){ printf("WARN d=%lld x0=%lld big=%d\n",d,x0,big); continue; }
      if(hit){ // x is on a new cycle (revisited within same trajectory)
        i128 y=x, mn=x, mx=x; long long S=0,K=0;
        do{ if(y&1)K++; S++; y=T(y,d); if(y<mn)mn=y; if(y>mx)mx=y; }while(y!=x);
        printf("C %lld %lld %lld %lld %.6g\n", d, S, K, (long long)mn, (double)mx);
      }
    }
   }
   fflush(stdout);
  }
  return 0;
}
