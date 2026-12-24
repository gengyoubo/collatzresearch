#include <stdio.h>
#include <stdlib.h>
typedef __int128 i128;
static i128 LIM;
static inline i128 T(i128 n,long long a){ return (n&1)? a*n+3 : n/2; }
int main(int argc,char**argv){
  long long X=atoll(argv[1]); LIM=((i128)1)<<110;
  int *mark=calloc(X+1,sizeof(int));
  for(long long a=3;a<=1000;a++){
    if(a%2==0){ printf("%lld 1 0\n",a); continue; }
    for(long long i=0;i<=X;i++) mark[i]=0;
    i128 best=-1; int ncyc=0;
    for(long long x0=1;x0<=X;x0++){
      if(mark[x0]) continue;
      i128 n=x0; long long st=0; int id=(int)x0; int found=0, dead=0;
      while(1){
        if(n<=X){ if(mark[(long long)n]){ found=(mark[(long long)n]==id); break;} mark[(long long)n]=id; }
        n=T(n,a); st++;
        if(n>LIM){dead=1;break;}
        if(st>200000){ // cycle above X? Floyd
          i128 s=n,f=T(n,a); long long k=0;
          while(s!=f && k<2000000 && f<LIM){ s=T(s,a); f=T(T(f,a),a); k++; }
          if(s==f){ found=1; n=s; } else dead=1;
          break;
        }
      }
      if(found){ i128 y=n,mn=n; do{ y=T(y,a); if(y<mn)mn=y; }while(y!=n); ncyc++; if(best<0||mn<best)best=mn; }
    }
    printf("%lld %lld %d\n",a,best<0?1LL:(long long)best,ncyc);
    fflush(stdout);
  }
}
