import numpy as np, sys
from chi3 import X3
h=0.0025
for tag,th in [("zeta5",2*np.pi/5),("nickel",np.arccos(0.25))]:
    z=np.exp(1j*th); f=[]
    for k in range(1,17):
        eps=h*k; N=int(48/eps); N+=N%2
        f.append(X3((1-eps)*z,N))
    f=np.array(f); np.save("../logs/f_%s.npy"%tag,f)
    print(tag,"f(eps=h..)",np.round(f[:3],10))
    for m in range(1,7):
        d=np.diff(f,m)/h**m
        print(tag,"order",m,"|D^m f| at eps=%.4f.. :"%h," ".join("%.3e"%abs(x) for x in d[:8]))
