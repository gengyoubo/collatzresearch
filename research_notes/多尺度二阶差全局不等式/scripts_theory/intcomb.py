# k = 0 mod 3 modes of class 3(a,b): response f0(theta)=sum_m c_m (1-cos m theta), budget = sum m^2 c_m (= f0''(0)).
# integer c_m, |m|<=M, budget in {1,2}: how small can max_j |f0(theta_j)|/(1-cos theta_j) be?
import math, itertools
a,b=114208327604,72057431991; p0=10439860591
th=[2*math.pi*((j*p0)%a)/a for j in range(1,9)]
print('theta_j (rad):',[round(t,3) for t in th])
for M in (2,3,4):
    best=[]
    rng=range(-30,31)
    for cs in itertools.product(rng,repeat=M-1):
        # solve c_1 from budget
        for B in (1,2):
            c1=B-sum((m+2)**2*cm for m,cm in enumerate(cs))
            c=(c1,)+cs
            for J in (1,3):
                val=max(abs(sum(cm*(1-math.cos((m+1)*t)) for m,cm in enumerate(c)))/(B*(1-math.cos(t))) for t in th[:J])
                best.append((J,val,B,c))
    for J in (1,3):
        bj=min((x for x in best if x[0]==J),key=lambda x:x[1])
        print('M=%d  kill j<=%d: best ratio(response/single-window response at same budget)=%.4f  B=%d c=%s'%(M,J,bj[1],bj[2],bj[3]))
