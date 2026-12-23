// find positive cycles of T(n)=(m n+c)/2 (n odd), n/2 (n even); min element n0 odd < LIM, length<=200
#include <cstdio>
#include <cstdlib>
typedef __int128 L;
int main(int argc,char**argv){
  int mmax=atoi(argv[1]); long LIM=atol(argv[2]); int cmax=atoi(argv[3]);
  L CAP=((L)1)<<100;
  for(int m=3;m<=mmax;m+=2) for(int c=-cmax;c<=cmax;c+=2){
    for(long n0=1;n0<LIM;n0+=2){
      L n=n0; int len=0; bool ok=false;
      for(int s=0;s<200;s++){
        n = (n&1)? (m*n+c)/2 : n/2; len++;
        if(n==n0){ok=true;break;}
        if(n<n0||n>CAP) break;
      }
      if(ok){
        printf("%d %d %d",m,c,len); L x=n0;
        for(int i=0;i<len;i++){ printf(" %lld",(long long)x); x=(x&1)?(m*x+c)/2:x/2;} // may overflow print for huge, flag
        printf("\n");
      }
    }
  }
}
