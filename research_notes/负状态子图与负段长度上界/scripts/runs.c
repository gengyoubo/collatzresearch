// Negative runs of I_t = A0 x_t - 2 A1 x_{t+p} + A2 x_{t+2p} along real 3x+1 shortcut orbits.
// usage: runs NMAX P1,P2,... DQ   (q' ranges over floor(p/2)-DQ .. round(0.631p)+DQ)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef __int128 i128;
#define MAXL 4000
#define HB 2048
#define MAXW 256
typedef struct { int p, q; } Win;
typedef struct {
  long long rise_neg, rise_all, nruns, nruns2, end_zero, end_pos, end_trunc, end_zero2, end_pos2, viol, overflow, states, two_states, negstates, negtwo;
  long long hist[HB], hist2[HB];
  int maxlam, maxlam2; long long arg_n, arg_n2; int arg_t, arg_t2; double arg_logx, arg_logx2;
  double maxratio; long long ratio_n; int ratio_lam;
} Stat;
static Win W[MAXW]; static int nW;
static void merge(Stat *a, const Stat *b) {
  a->rise_neg+=b->rise_neg; a->rise_all+=b->rise_all; a->nruns+=b->nruns; a->nruns2+=b->nruns2; a->end_zero+=b->end_zero; a->end_pos+=b->end_pos; a->end_trunc+=b->end_trunc;
  a->end_zero2+=b->end_zero2; a->end_pos2+=b->end_pos2; a->viol+=b->viol; a->overflow+=b->overflow; a->states+=b->states;
  a->two_states+=b->two_states; a->negstates+=b->negstates; a->negtwo+=b->negtwo;
  for(int i=0;i<HB;i++){a->hist[i]+=b->hist[i]; a->hist2[i]+=b->hist2[i];}
  if(b->maxlam>a->maxlam){a->maxlam=b->maxlam;a->arg_n=b->arg_n;a->arg_t=b->arg_t;a->arg_logx=b->arg_logx;}
  if(b->maxlam2>a->maxlam2){a->maxlam2=b->maxlam2;a->arg_n2=b->arg_n2;a->arg_t2=b->arg_t2;a->arg_logx2=b->arg_logx2;}
  if(b->maxratio>a->maxratio){a->maxratio=b->maxratio;a->ratio_n=b->ratio_n;a->ratio_lam=b->ratio_lam;}
}
int main(int argc, char **argv) {
  long long NMAX = atoll(argv[1]); long long NMIN = argc > 4 ? atoll(argv[4]) : 1; unsigned long long XMIN = argc > 5 ? strtoull(argv[5],0,10) : 0;
  int DQ = atoi(argv[3]);
  char *s = strdup(argv[2]); char *tok = strtok(s, ",");
  while (tok) { if (strchr(tok, ':')) { W[nW].p = atoi(tok); W[nW].q = atoi(strchr(tok, ':')+1); nW++; tok = strtok(NULL, ","); continue; }
    int p = atoi(tok); int lo = (int)floor(0.40*p) - DQ, hi = (int)ceil(0.80*p) + DQ; if (lo<0) lo=0;
    for (int q=lo; q<=hi && q<=p; q++) { W[nW].p=p; W[nW].q=q; nW++; } tok = strtok(NULL, ","); }
  i128 pw3[64]; pw3[0]=1; for(int i=1;i<64;i++) pw3[i]=pw3[i-1]*3;
  int nth = omp_get_max_threads();
  Stat *ST = calloc((size_t)nth*nW, sizeof(Stat));
  #pragma omp parallel
  {
    int th = omp_get_thread_num(); Stat *st = ST + (size_t)th*nW;
    unsigned long long *x = malloc(sizeof(unsigned long long)*MAXL); int *pre = malloc(sizeof(int)*(MAXL+1));
    signed char *sg = malloc(MAXL); char *two = malloc(MAXL);
    #pragma omp for schedule(dynamic, 4096)
    for (long long n = NMIN; n <= NMAX; n++) {
      int L = 0; unsigned long long y = n; x[L++] = y;
      while (y != 1 && L < MAXL) { y = (y & 1) ? (3*y+1)/2 : y/2; x[L++] = y; }
      pre[0]=0; for(int t=0;t<L;t++) pre[t+1]=pre[t]+(int)(x[t]&1);
      for (int w = 0; w < nW; w++) {
        int p = W[w].p, q = W[w].q; int T = L - 2*p; if (T <= 0) continue;
        Stat *S = st + w;
        for (int t = 0; t < T; t++) {
          int H0 = 0, H1 = pre[t+p]-pre[t]-q, H2 = pre[t+2*p]-pre[t]-2*q;
          int mx = H0; if (H1>mx) mx=H1; if (H2>mx) mx=H2; int mn = H0; if (H1<mn) mn=H1; if (H2<mn) mn=H2;
          two[t] = (mx-mn) <= 1;
          if (x[t] < XMIN || x[t+p] < XMIN || x[t+2*p] < XMIN) { sg[t] = 3; continue; }
          if (mx-mn > 40) { S->overflow++; sg[t] = 2; continue; }
          i128 I = pw3[mx-H0]*(i128)x[t] - 2*pw3[mx-H1]*(i128)x[t+p] + pw3[mx-H2]*(i128)x[t+2*p];
          sg[t] = I < 0 ? -1 : (I == 0 ? 0 : 1);
          S->states++; S->two_states += two[t];
          { double m1=0,m2=0; for(int j=0;j<p;j++){m1+=1.0/x[t+j]; m2+=1.0/x[t+p+j];} int rise = m2 < m1; S->rise_all += rise; if (I<0) S->rise_neg += rise; } if (sg[t]<0){S->negstates++; S->negtwo += two[t];}
          if (t>0 && two[t] && two[t-1] && sg[t-1]==-1 && sg[t]==1) S->viol++;
        }
        int t = 0;
        while (t < T) {
          if (sg[t] != -1) { t++; continue; }
          int a = t; int alltwo = 1; double lx = 0;
          while (t < T && sg[t] == -1) { if (!two[t]) alltwo = 0;
            for (int i=0;i<3;i++){ double l = log2((double)x[t+i*p]); if (l>lx) lx=l; } t++; }
          int lam = t - a; int trunc = (t == T) || (a == 0) || sg[t] == 3 || sg[t] == 2 || sg[a-1] >= 2;
          S->nruns++; S->hist[lam < HB ? lam : HB-1]++;
          if (t == T || sg[t] >= 2) S->end_trunc++; else if (sg[t]==0) S->end_zero++; else if (sg[t]==1) S->end_pos++;
          int alltwo_x = alltwo && (t < T) && two[t];
          if (alltwo_x && !trunc) { S->nruns2++; S->hist2[lam < HB ? lam : HB-1]++;
            if (sg[t]==0) S->end_zero2++; else if (sg[t]==1) S->end_pos2++;
            if (lam > S->maxlam2) { S->maxlam2 = lam; S->arg_n2 = n; S->arg_t2 = a; S->arg_logx2 = lx; } }
          if (lam > S->maxlam) { S->maxlam = lam; S->arg_n = n; S->arg_t = a; S->arg_logx = lx; }
          double r = lam / (lx > 1 ? lx : 1);
          if (r > S->maxratio && lam >= 5) { S->maxratio = r; S->ratio_n = n; S->ratio_lam = lam; }
        }
      }
    }
  }
  for (int th = 1; th < nth; th++) for (int w = 0; w < nW; w++) merge(ST + w, ST + (size_t)th*nW + w);
  for (int w = 0; w < nW; w++) { Stat *S = ST + w;
    printf("p=%d q=%d rise_all=%.3f rise_neg=%.3f states=%lld two=%.3f neg=%.3f negtwo=%lld overflow=%lld | runs=%lld end0=%lld end+=%lld trunc=%lld maxlam=%d (n=%lld t=%d log2x=%.1f) | two-layer runs=%lld end0=%lld end+=%lld maxlam2=%d (n=%lld t=%d log2x=%.1f) | viol(neg->pos in two-layer)=%lld | max lam/log2x=%.3f (n=%lld lam=%d)\n",
      W[w].p, W[w].q, (double)S->rise_all/S->states, S->negstates? (double)S->rise_neg/S->negstates : -1.0, S->states, (double)S->two_states/S->states, (double)S->negstates/S->states, S->negtwo, S->overflow,
      S->nruns, S->end_zero, S->end_pos, S->end_trunc, S->maxlam, S->arg_n, S->arg_t, S->arg_logx,
      S->nruns2, S->end_zero2, S->end_pos2, S->maxlam2, S->arg_n2, S->arg_t2, S->arg_logx2, S->viol, S->maxratio, S->ratio_n, S->ratio_lam);
    printf("   hist(all): "); for (int i=1;i<HB;i++) if (S->hist[i]) printf("%d:%lld ", i, S->hist[i]); printf("\n");
    printf("   hist(two): "); for (int i=1;i<HB;i++) if (S->hist2[i]) printf("%d:%lld ", i, S->hist2[i]); printf("\n");
  }
  return 0;
}
