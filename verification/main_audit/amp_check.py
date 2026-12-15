import mpmath as mp
mp.mp.dps=30
p=5; alpha=2*mp.pi/p; c=mp.cos(alpha); u=mp.sin(alpha); h=(p*p-3)//2
zeta=mp.exp(1j*alpha)
# b continued along radius from 0 (principal branch fine inside first quadrant disk: 1-s^4 avoids negative axis?)
def b(s): return (1-s**4)**mp.mpf(0.25)/s
# continue along path s=r*zeta, r 0->1, check branch continuity
prev=None
for r in mp.linspace(0.01,0.999,400):
    v=1-(r*zeta)**4
    if prev is not None and abs(mp.arg(v)-prev)>1: print('branch jump')
    prev=mp.arg(v)
bz=(1-zeta**4)**mp.mpf(0.25)/zeta
D=1j*c/u
Vp=(2*mp.pi)**((p-1)/mp.mpf(2))*mp.fprod(mp.factorial(j) for j in range(1,p+1))/(2**h*mp.factorial(h))
unit=(-1j*u)**(-p)*(-2j*u)**(-p*(p-1))
logc=-(-2*p)**h/(2*D**(h+1))
assembled=2*2*bz/mp.factorial(p)*(2*mp.pi)**(1-p)/mp.sqrt(p)*Vp*unit*logc
formula=-2*bz*(p*1j*u)**h/(2*u*u*c)**(h+1)*mp.fprod(mp.factorial(j)/2**j for j in range(1,p))/(mp.sqrt(p)*mp.pi**((p-1)/mp.mpf(2))*mp.factorial(h))
print('assembled',mp.nstr(assembled,12)); print('formula  ',mp.nstr(formula,12))
print('claimed   17.1139207538+10.4874241261i')
# Gaussian Vandermonde check by Mehta for p=3 numerically
f=lambda x,y,z:((x-y)*(x-z)*(y-z))**2*mp.exp(-(x*x+y*y+z*z)/2)
