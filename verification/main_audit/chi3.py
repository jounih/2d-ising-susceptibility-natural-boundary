import numpy as np, sys, time
def X3(s, N):
    b=(1-s**4)**0.25/s
    C=s+1/s
    w=-np.pi+2*np.pi*np.arange(N)/N
    g=np.arccosh(C-np.cos(w)+0j)            # Re g>=0 principal
    sh=np.sinh(g)
    tot=0j
    for i in range(N):
        w1=w[i]; g1=g[i]
        w2=w; g2=g
        w3=-(w1+w2); g3=np.arccosh(C-np.cos(w3)+0j)
        H2=(np.sin((w1-w2)/2)**2/np.sinh((g1+g2)/2)**2*
            np.sin((w1-w3)/2)**2/np.sinh((g1+g3)/2)**2*
            np.sin((w2-w3)/2)**2/np.sinh((g2+g3)/2)**2)
        f=H2/(sh[i]*sh*np.sinh(g3))/np.tanh((g1+g2+g3)/2)
        tot+=f.sum()
    return b*tot/N**2/6
if __name__=="__main__":
    mode=sys.argv[1]
    if mode=="real":
        for s in [0.1,0.2,0.3]:
            print("real s",s,X3(s,256),X3(s,512),flush=True)
    else:
        th=float(sys.argv[2]); tag=sys.argv[3]
        z=np.exp(1j*th)
        for k in range(1,13):
            eps=0.01*k
            N=int(max(768,48/eps)); N+=N%2
            t=time.time(); v=X3((1-eps)*z,N)
            extra=""
            if k in (1,6):
                v2=X3((1-eps)*z,int(N*1.4)//2*2); extra=" check %.3e"%abs(v2-v)
            print(tag,"eps %.2f N %d val %.15e %+.15ej%s t=%.0fs"%(eps,N,v.real,v.imag,extra,time.time()-t),flush=True)
