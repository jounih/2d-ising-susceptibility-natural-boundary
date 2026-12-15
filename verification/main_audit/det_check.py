import mpmath as mp, random
mp.mp.dps=40
random.seed(1)
def gam(s,w):
    c=s+1/s-mp.cos(w); return mp.acosh(c)
def H(s,z1,g1,z2,g2): return mp.sin((z1-z2)/2)/mp.sinh((g1+g2)/2)
for s in [mp.mpf('0.6'), mp.mpf('0.9'), mp.mpc('0.7','0.3')]:
  for n in [2,4,6,3,5,7]:
    ws=[mp.mpf(random.uniform(-3,3)) for _ in range(n)]
    gs=[gam(s,w) for w in ws]
    Hm=mp.matrix(n,n)
    for i in range(n):
      for j in range(n):
        Hm[i,j]=H(s,ws[i],gs[i],ws[j],gs[j]) if i!=j else 0
    prod=mp.mpf(1)
    for i in range(n):
      for j in range(i+1,n): prod*=Hm[i,j]**2
    if n%2==0:
      d=mp.det(Hm); print('s',s,'n',n,'det/prod',mp.nstr(d/prod,15))
    else:
      dv=[mp.exp((1j*ws[k]-gs[k])/2) for k in range(n)]
      B=mp.matrix(n+1,n+1)
      for i in range(n):
        for j in range(n): B[i,j]=Hm[i,j]
        B[i,n]=-dv[i]; B[n,i]=dv[i]
      pd=mp.mpf(1)
      for k in range(n): pd*=dv[k]**2
      print('s',s,'n',n,'bordered det/(prod d^2 prod H^2)',mp.nstr(mp.det(B)/(pd*prod),15))
# check H^2 formula of line 97
s=mp.mpf('0.6'); w1,w2=0.4,1.3
g1,g2=gam(s,w1),gam(s,w2); x1,x2=mp.exp(1j*w1),mp.exp(1j*w2); y1,y2=mp.exp(-g1),mp.exp(-g2)
print('H2 formula ratio',mp.nstr(H(s,w1,g1,w2,g2)**2/((x1-x2)*(y1-y2)/((1-x1*x2)*(1-y1*y2))),15))
