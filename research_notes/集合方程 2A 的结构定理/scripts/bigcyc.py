a,d=3,-467
T=lambda x:(a*x+d)//2 if x&1 else x//2
x=628767
for _ in range(6_000_000): x=T(x)
y=x; xs=[]
while True:
    xs.append(y); y=T(y)
    if y==x: break
    if len(xs)>10**7: print("no"); break
m=xs.index(min(xs)); xs=xs[m:]+xs[:m]
K=sum(v&1 for v in xs)
print("C",a,d,len(xs),K," ".join(map(str,xs)))
