import numpy as np
for w in np.roots([4,3,1]):
    t=1/(2*w)
    for s in np.roots([1,-t,1]):
        print("w",np.round(w,6),"s",np.round(s,6),"|s|",abs(s),"arg/2pi",np.angle(s)/2/np.pi)
# TW odd-n extra candidates 2Re s=cos(2pi k/n)-1
for n in [3,5,7]:
    print(n,sorted(set(np.round([(np.cos(2*np.pi*k/n)-1)/2 for k in range(n)],6))))
