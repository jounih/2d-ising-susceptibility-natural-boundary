import numpy as np
def psi(w,d):
    # smooth even cutoff: 1 for |w|<=d+0.3, 0 for |w|>=pi-0.2
    a,b=d+0.3,np.pi-0.2; x=(np.abs(w)-a)/(b-a); x=np.clip(x,0,1)
    f=lambda t: np.where(t>0,np.exp(-1/np.maximum(t,1e-300)),0)
    return f(1-x)/(f(1-x)+f(x))
def run(C,eta,E,vs,nw=4001,nt=400):
    d=np.arccos(C-1); w=np.linspace(-np.pi,np.pi,nw); out=[]
    for v in vs:
        # a solves phi'(a)=-v with phi'=-sin w/sin phi ; cos phi=C-cos w
        ww=np.linspace(-d+1e-9,d-1e-9,200001); ph=np.arccos(C-np.cos(ww)); f=-np.sin(ww)/np.sin(ph)+v
        a=ww[np.argmin(np.abs(f))]
        # continuation in t of gamma from physical real-contour value
        z0=w.astype(complex); g=np.arccosh((C-1j*E-np.cos(z0)).astype(complex))
        g=np.where(g.real<0,-g,g)  # Re>=0 on real contour (physical, |s|<1)
        for t in np.linspace(0,1,nt)[1:]:
            z=w+1j*t*eta*(a-w)*psi(w,d); target=C-1j*E-np.cos(z)
            r=np.arccosh(target.astype(complex)); cands=[r,-r,r+2j*np.pi,-r+2j*np.pi,r-2j*np.pi,-r-2j*np.pi]
            best=min(cands,key=lambda c:0) ; # choose nearest per point
            stack=np.stack(cands); idx=np.argmin(np.abs(stack-g),axis=0); g=stack[idx,np.arange(len(w))]
        phase=(g-1j*v*z).real; m=(w-a)**2; mask=m>1e-8
        out.append((v,a,(phase[mask]/m[mask]).min(),phase.min()))
    return out
for C in [1.9,1.0,0.2]:
  for E in [0.0,1e-6,1e-2]:
    res=run(C,0.05,E,np.linspace(-1,1,9))
    print('C',C,'E',E,'min ratio over v',min(r[2] for r in res),'min phase',min(r[3] for r in res))
