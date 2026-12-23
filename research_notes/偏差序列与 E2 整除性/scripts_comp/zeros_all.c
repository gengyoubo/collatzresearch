// Exact zeros of z^{(p,r)}_t = x_t - 2*3^{r-n1} x_{t+p} + 3^{2r-n12} x_{t+2p} for the shortcut 3x+1 map.
// Zero <=> E = a_{t+2p} 3^{2r} - 2*3^{r+n2} a_{t+p} + 3^{n12} a_t = 0 (a = numerators, common odd denominator).
// Candidate r from the real quadratic in u=3^r (double), exact test mod two 61-bit primes (then python re-verifies).
// mode traj NMAX PMAX : t=0 only, start n in [1,NMAX], orbit until first 1; all p with 2p<=L-1, p<=PMAX.
//      prints single-scale counts per (p,r) and every n with zeros at >=2 distinct p ("TS n p r p r ...").
// mode cyc SMAX : all primitive necklaces S<=SMAX (word not all 0), all t, 1<=p<=S-1 ; prints all zeros "Z S word t p r".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef unsigned long long u64; typedef __int128 i128; typedef unsigned __int128 u128;
static const u64 P1 = 2305843009213693951ULL; // 2^61-1
static const u64 P2 = 2305843009213693921ULL; // 2^61-31? (prime check not essential: used with P1)
static u64 mulm(u64 a, u64 b, u64 m){ return (u64)((u128)a*b % m); }
static u64 pw3a[700], pw3b[700];
static u64 modi(long long v, u64 m){ long long r = v % (long long)m; if (r<0) r += m; return (u64)r; }
static int iszero(long long a0, long long ap, long long a2p, int n2, int n12, int r, u64 m, u64 *pw){
  u64 t1 = mulm(modi(a2p,m), pw[2*r], m);
  u64 t2 = mulm(mulm(2, pw[r+n2], m), modi(ap,m), m);
  u64 t3 = mulm(pw[n12], modi(a0,m), m);
  return (t1 + t3) % m == t2 % m;
}
// find all r>=0 with exact zero; returns count, fills rs
static int findr(long long a0, long long ap, long long a2p, double l0, double lp, double l2p, int n2, int n12, int *rs){
  // signs: all same sign assumed (true for orbits not crossing 0); use magnitudes
  const double L3 = 1.0986122886681098;
  double lal = lp - (n12-n2)*L3, lbe = l2p - n12*L3; // log alpha, log beta (alpha=3^{-n1} x_p, beta=3^{-n12}x_2p)
  double s = 2*lal - lbe - l0; // log of alpha^2/(beta x)
  if (s < -1e-9) return 0;
  double del = exp(-s); double sq = (del >= 1) ? 0 : sqrt(1-del);
  double base = lal - lbe; double roots[2]; roots[0] = (base + log1p(sq))/L3; roots[1] = (base + log(del/(1+sq)))/L3;
  int cnt = 0;
  for (int k=0;k<2;k++){ double ru = roots[k]; int f = (int)floor(ru);
    for (int r=f-1; r<=f+2; r++){ if (r<0 || 2*r>=690 || r+n2>=690 || n12>=690) continue;
      int dup=0; for(int j=0;j<cnt;j++) if(rs[j]==r) dup=1; if(dup) continue;
      if (iszero(a0,ap,a2p,n2,n12,r,P1,pw3a) && iszero(a0,ap,a2p,n2,n12,r,P2,pw3b)) rs[cnt++] = r; } }
  return cnt;
}
#define MAXL 3000
#define MAXP 1500
static long long cntpr[MAXP][64];
int main(int argc, char **argv){
  pw3a[0]=pw3b[0]=1; for(int i=1;i<700;i++){ pw3a[i]=mulm(pw3a[i-1],3,P1); pw3b[i]=mulm(pw3b[i-1],3,P2);} 
  if (!strcmp(argv[1],"traj")){
    long long NMAX = atoll(argv[2]); int PMAX = atoi(argv[3]);
    long long tot_single=0, tot_ts=0;
    #pragma omp parallel
    { u64 *x = malloc(8*MAXL); double *lx = malloc(8*MAXL); int *pre = malloc(4*(MAXL+1));
      long long loc_single=0, loc_ts=0; static long long dummy;
      #pragma omp for schedule(dynamic, 8192)
      for (long long n=2; n<=NMAX; n++){
        int L=0; u64 y=n; x[L++]=y; while(y!=1 && L<MAXL){ y = (y&1)? (3*y+1)/2 : y/2; x[L++]=y; }
        for(int t=0;t<L;t++) lx[t]=log((double)x[t]);
        pre[0]=0; for(int t=0;t<L;t++) pre[t+1]=pre[t]+(int)(x[t]&1);
        int zp[256], zr[256], nz=0;
        for (int p=1; 2*p<=L-1 && p<=PMAX; p++){
          int n12 = pre[2*p], n2 = pre[2*p]-pre[p]; int rs[8];
          // values may exceed 2^63? x < 2^63 assumed for n<=1e9
          int c = findr((long long)x[0], (long long)x[p], (long long)x[2*p], lx[0], lx[p], lx[2*p], n2, n12, rs);
          for (int j=0;j<c;j++){ if(nz<256){zp[nz]=p; zr[nz]=rs[j]; nz++;}
            int rr = rs[j]<64? rs[j]:63;
            #pragma omp atomic
            cntpr[p][rr]++; }
        }
        if(nz){
          _Pragma("omp critical")
          { for(int i=0;i<nz;i++) printf("SZ %lld %d %d\n", n, zp[i], zr[i]); }
        }
        loc_single += nz;
        int distinct = 0; for(int i=0;i<nz;i++){ if(i==0 || zp[i]!=zp[i-1]) distinct++; }
        if (distinct>=2){ loc_ts++;
          #pragma omp critical
          { printf("TS %lld L=%d", n, L); for(int i=0;i<nz;i++) printf(" %d:%d", zp[i], zr[i]); printf("\n"); }
        }
      }
      #pragma omp atomic
      tot_single += loc_single;
      #pragma omp atomic
      tot_ts += loc_ts;
    }
    printf("SUMMARY NMAX=%lld PMAX=%d zeros(t=0,all p)=%lld starts_with_two_scales=%lld\n", NMAX, PMAX, tot_single, tot_ts);
    for (int p=1;p<MAXP;p++) for(int r=0;r<64;r++) if(cntpr[p][r]) printf("CNT p=%d r=%d %lld\n", p, r, cntpr[p][r]);
  } else { // cyc
    int SMAX = atoi(argv[2]);
    for (int S=1; S<=SMAX; S++){
      // enumerate necklaces via FKM, words as bit arrays a[1..S]
      int a[64]; memset(a,0,sizeof a); int words=0; long long zeros=0;
      // iterative FKM (prenecklace generation), keep those with S % p == 0 and p==S (primitive)
      int i; for(i=0;i<=S;i++) a[i]=0; i=1; // start
      // standard algorithm generating Lyndon words of length S over {0,1}
      int w[64]; int n=S; int k=1; int aa[65]; aa[0]=-1; for(int j=1;j<=n;j++) aa[j]=0; // aa[1..]
      // Duval's algorithm: generate Lyndon words up to length n
      int len=1; int word[64]; word[0]=0; 
      while (len>0){
        if (len==n){
          // word[0..n-1] is a Lyndon word
          int R=0; for(int j=0;j<n;j++) R+=word[j];
          if (R>0){ words++;
            // compute cycle numerators: x0 = c(S)/D
            i128 c=0, D; i128 p2=1; for(int j=0;j<n;j++){ c = (word[j]? 3*c + p2 : c); p2*=2; }
            i128 p3=1; for(int j=0;j<R;j++) p3*=3; D = p2 - p3;
            long long A[128]; i128 xa = c; // numerator over D; need D odd: yes
            // T on a/D: odd a (D odd) -> (3a+D)/2
            for (int t=0;t<2*n+1 && t<128;t++){ A[t]=(long long)xa; xa = (xa & 1) ? (3*xa + D)/2 : xa/2; }
            // A has period n; parity of A[t] must equal word[t]
            for (int t=0;t<n;t++) if (((A[t]%2)+2)%2 != word[t]) { fprintf(stderr,"parity mismatch S=%d\n",S); exit(1);} 
            int pre[200]; pre[0]=0; for(int t=0;t<3*n;t++) pre[t+1]=pre[t]+word[t%n];
            double la[128]; for(int t=0;t<n;t++) la[t]=log(fabs((double)A[t]));
            for (int t=0;t<n;t++) for (int p=1;p<n;p++){
              int n12 = pre[t+2*p]-pre[t], n2 = pre[t+2*p]-pre[t+p]; int rs[8];
              int c2 = findr(A[t], A[(t+p)%n], A[(t+2*p)%n], la[t], la[(t+p)%n], la[(t+2*p)%n], n2, n12, rs);
              for (int j=0;j<c2;j++){ zeros++; printf("Z %d ", S); for(int q=0;q<n;q++) putchar('0'+word[q]); printf(" %d %d %d\n", t, p, rs[j]); }
            }
          }
        }
        // next Lyndon word (Duval)
        int m = len; // extend periodically to n
        for (int j=len;j<n;j++) word[j]=word[j-len];
        len = n;
        while (len>0 && word[len-1]==1) len--;
        if (len>0) word[len-1]=1;
      }
      fprintf(stderr,"S=%d lyndon(R>0)=%d zeros=%lld\n", S, words, zeros);
    }
  }
  return 0;
}
