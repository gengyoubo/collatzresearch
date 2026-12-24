def fac(n):
    f={};p=2
    while p<=1000:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    return f,n
B=3*2**71
T={127:0x2e2c7fc1e68254960,131:0xdf0971aec4e60bb59f,137:0x1a4e4d2d8a05fd236b45,139:0xbcc8805bbc1372e47b,149:0x15bf7b64f95196ee2f9,151:0x141e24a43fd1c03486f,157:0x1670f5d1ce32e4d3879cd3,163:0x1f3f1ccb92039e65d1338,167:0x242216734de5ff40fcfeb,173:0x235282118c1597288738b81,179:0x13c15bf1e12b1d917b3f,181:0x5c1e1cbfdbe35d79fd2a3f,191:0x27bf7daa74ab9511295150,193:0x2276a89f79d543f95c3fff,197:0x5b6a5f8dd9d325c38d5407f,199:0x48cc28fd91925f14fabdfbff}
for b,r in T.items():
    f1,c1=fac(r); f2,c2=fac(r+1)
    ok = c1==1 and c2==1 and max(list(f1)+list(f2))==b
    print(b, r, "%.3e"%r, "log2=%.2f"%__import__('math').log2(r), ">=3*2^71" if r>=B else "<", "r%6=",r%6, "smooth&strict:",ok)
