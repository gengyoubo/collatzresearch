import csv,collections,math
rows=[(int(r['a']),int(r['b']),int(r['aW']),int(r['M']),int(r['Ich']),int(r['count'])) for r in csv.DictReader(open('mw_table.csv'))]
def bound(a,b,aW): return max(aW-(3*a-b)+1,0)+max(aW-(2*a+b)+1,0)
# correlations per class (a>=7, big classes)
by=collections.defaultdict(list)
for r in rows: by[(r[0],r[1])].append(r)
print("(a,b): N, corr(M,W), corr(M,Ich), P(Ich==M), P(M satisfies int bound | W<3)")
for k in sorted(by):
    L=by[k]; N=sum(r[5] for r in L)
    if N<1000: continue
    def corr(i,j):
        mx=sum(r[i]*r[5] for r in L)/N; my=sum(r[j]*r[5] for r in L)/N
        cxy=sum((r[i]-mx)*(r[j]-my)*r[5] for r in L)/N
        vx=sum((r[i]-mx)**2*r[5] for r in L)/N; vy=sum((r[j]-my)**2*r[5] for r in L)/N
        return cxy/math.sqrt(vx*vy)
    a,b=k
    w3=[r for r in L if r[2]<3*a]; n3=sum(r[5] for r in w3)
    ok=sum(r[5] for r in w3 if r[3]<=bound(a,b,r[2]))
    eq=sum(r[5] for r in L if r[3]==r[4])
    # band where integer theory allows only M=2: 3a-b+1 <= aW <= 3a-b+2
    band=[r for r in L if 3*a-b+1<=r[2]<=3*a-b+2]; nb=sum(r[5] for r in band); m2=sum(r[5] for r in band if r[3]==2)
    print(k,N,"%.3f %.3f %.3f  %.3f  band[3-beta+1/a,3-beta+2/a]: n=%d P(M=2)=%.3f"%(corr(2,3),corr(3,4),eq/N,ok/n3 if n3 else float('nan'),nb,m2/nb if nb else float('nan')))
# compare int-bound feasible region: among W<3, how many rational necklaces respect bound, by aW-(3a-b)
print("\n(10,3) and (9,5): for each aW>=3a-b+1 (W<3): fraction with M<=bound")
for k in [(9,5),(10,3),(10,7)]:
    a,b=k; d=collections.defaultdict(lambda:[0,0])
    for r in by[k]:
        if 3*a-b+1<=r[2]<3*a:
            d[r[2]][0]+=r[5]; d[r[2]][1]+=r[5]*(r[3]<=bound(a,b,r[2]))
    print(k," ".join("%d:%.2f"%(w,d[w][1]/d[w][0]) for w in sorted(d)))
