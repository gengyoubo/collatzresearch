// Enumerate primitive positive cycles of T(x)= x/2 (even), (a x + d)/2 (odd), starts 1..B, for d in a list.
// Negative cycles of (a,d) = -(positive cycles of (a,-d)). Output full cycle rotated to start at min.
// usage: cycall a dmin dmax B   (d runs over odd values with |d| in [dmin,dmax], both signs, gcd(d,a)=1)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef __int128 i128;
static long long gcdll(long long a,long long b){if(a<0)a=-a;if(b<0)b=-b;while(b){long long t=a%b;a=b;b=t;}return a;}
static void pr(i128 x){char buf[64];int n=0;int neg=x<0;if(neg)x=-x;if(x==0)buf[n++]='0';while(x){buf[n++]='0'+(int)(x%10);x/=10;}if(neg)putchar('-');while(n)putchar(buf[--n]);}
static i128 cyc[1<<20];
int main(int argc,char**argv){
  long long a=atoll(argv[1]), dmin=atoll(argv[2]), dmax=atoll(argv[3]); long long B=atoll(argv[4]);
  int *mark=calloc(B+1,sizeof(int));
  i128 CAP=((i128)1)<<100;
  for(long long ad=dmin; ad<=dmax; ad+=2){ if(gcdll(ad,a)!=1) continue;
   for(int s=0;s<2;s++){ long long d = s? -ad: ad;
    memset(mark,0,(B+1)*sizeof(int));
    long long nwarn=0;
    for(long long x0=1;x0<=B;x0++){
      if(mark[x0]||gcdll(x0,d)!=1) continue;
      i128 x=x0; long long steps=0; int id=(int)x0; int hit=0; int big=0;
      while(1){
        if(x>0 && x<=B){ if(mark[(long long)x]){ hit = (mark[(long long)x]==id); break;} mark[(long long)x]=id; }
        x = (x&1)? (a*x+d)/2 : x/2; steps++; if(x<=0) break;
        if(x > CAP){ big=1; break; }
        if(steps>5000000){ big=2; break; }
      }
      if(big==2){ printf("WARN %lld %lld %lld\n",a,d,x0); continue; }
      if(big) {nwarn++; continue;}
      if(hit){
        i128 y=x, mn=x; long long S=0; int im=0;
        do{ cyc[S]=y; if(y<mn){mn=y;im=S;} S++; y=(y&1)? (a*y+d)/2 : y/2; if(S>=(1<<20)){printf("LONG\n");break;} }while(y!=x);
        long long K=0; for(long long i=0;i<S;i++) if(cyc[i]&1) K++;
        printf("C %lld %lld %lld %lld",a,d,S,K);
        for(long long i=0;i<S;i++){putchar(' ');pr(cyc[(im+i)%S]);}
        putchar('\n');
      }
    }
    printf("D %lld %lld %lld\n",a,d,nwarn);
   }
   fflush(stdout);
  }
  return 0;
}
