/* simcyc.c -- exhaustive search of primitive K-odd-step cycles of
 *   T(n) = n/2 (n even), a*n + c (n odd),  a odd >= 3, c odd (either sign),
 * among POSITIVE integers, for a in [amin, amax], |c| in [cmin, cmax], K fixed.
 *
 * Completeness rests on the product formula: for a cycle with odd elements
 * x_1..x_K and S halvings,  2^S = prod (a + c/x_j), hence with t = 2^{S/K}:
 *    c>0 :  a < t <= a + c/x_min   =>  x_min <= c/(t-a)
 *    c<0 :  a - |c|/x_min <= t < a =>  x_min <= |c|/(a-t)
 * So for each S only a in a window of width |c| around t can occur, and the
 * cycle minimum is bounded.  We simulate every odd x <= bound with gcd(x,c)=1
 * and accept x iff it returns after exactly K odd steps (no earlier return),
 * x is the minimum of the cycle, and total halvings = S.
 *
 * usage: simcyc K amin amax cmin cmax   (c runs over odd c with cmin<=|c|<=cmax, both signs)
 * output: K c a S xmin | gaps | odd elements
 * a < 2^40, K <= 6 keeps everything inside __int128 for the x ranges reached.
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128;
typedef unsigned long long u64;

static long long gcdll(long long a, long long b){ if(a<0)a=-a; if(b<0)b=-b; while(b){long long t=a%b;a=b;b=t;} return a; }

static void print128(i128 v){ char buf[64]; int n=0; int neg=v<0; if(neg)v=-v; if(v==0){putchar('0');return;} while(v){buf[n++]='0'+(int)(v%10);v/=10;} if(neg)putchar('-'); while(n)putchar(buf[--n]); }

static long long nsim=0, maxB=0, novf=0;

static int test(int K, long long a, long long c, int S, long long x){
  i128 y=x; int tot=0; int gaps[64]; i128 el[64];
  nsim++;
  for(int j=0;j<K;j++){
    el[j]=y;
    if(y > (((i128)1)<<125)/a){ novf++; return 0; }
    y = (i128)a*y + c;
    if(y<=0) return 0;
    int v=0; while(!(y&1)){ y>>=1; v++; }
    gaps[j]=v; tot+=v;
    if(tot> S) return 0;
    if(y < x) return 0;           /* x not the minimum */
    if(y==x && j<K-1) return 0;   /* shorter period */
  }
  if(y!=x || tot!=S) return 0;
  printf("%d %lld %lld %d %lld |", K, c, a, S, x);
  for(int j=0;j<K;j++) printf(" %d", gaps[j]);
  printf(" |");
  for(int j=0;j<K;j++){ putchar(' '); print128(el[j]); }
  putchar('\n');
  return 1;
}

int main(int argc, char**argv){
  if(argc<6){ fprintf(stderr,"usage\n"); return 1; }
  int K=atoi(argv[1]); long long amin=atoll(argv[2]), amax=atoll(argv[3]);
  long long cmin=atoll(argv[4]), cmax=atoll(argv[5]);
  const long double eps=1e-7L;
  long long found=0;
  for(long long cc=cmin; cc<=cmax; cc++){
    if(!(cc&1)) continue;
    for(int sg=-1; sg<=1; sg+=2){
      long long c=sg*cc;
      for(int S=K; ; S++){
        long double t=exp2l((long double)S/(long double)K);
        if(t > (long double)amax + cc + 2) break;
        long long lo, hi;
        if(c>0){ lo=(long long)floorl(t - cc) - 1; hi=(long long)ceill(t); }
        else   { lo=(long long)floorl(t) - 1;      hi=(long long)ceill(t + cc) + 1; }
        if(lo<amin) lo=amin; if(hi>amax) hi=amax;
        for(long long a=lo; a<=hi; a++){
          if(!(a&1) || a<3) continue;
          long double del = (c>0)? (t-(long double)a) : ((long double)a - t);
          if(del <= 0) continue;              /* wrong side: impossible */
          if(del < 1e-5L){ fprintf(stderr,"tiny delta K=%d S=%d a=%lld\n",K,S,a); }
          long double Bd = (long double)cc / (del - eps);
          if(Bd < 1) continue;
          if(Bd > 4e9L){ fprintf(stderr,"huge bound K=%d S=%d a=%lld c=%lld B=%Lg\n",K,S,a,c,Bd); return 2; }
          long long B=(long long)floorl(Bd);
          if(B>maxB) maxB=B;
          for(long long x=1; x<=B; x+=2){
            if(gcdll(x,c)!=1) continue;
            found += test(K,a,c,S,x);
          }
        }
      }
    }
  }
  fprintf(stderr,"K=%d a[%lld,%lld] |c|[%lld,%lld]: found=%lld sims=%lld maxB=%lld overflow_rejects=%lld\n",K,amin,amax,cmin,cmax,found,nsim,maxB,novf);
  return 0;
}
