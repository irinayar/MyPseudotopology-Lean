# Independent check of the data quoted in Question 5 (TwoPrimesCollatzII): continued fraction of alpha = log_2 3 (2400 digits),
# values A*|L ln2 - A ln3| = ln2 * q_k * |q_k alpha - p_k| at the convergents, their minima per parity and the first partial quotients.
from decimal import Decimal, getcontext
from fractions import Fraction
import time
t0=time.time()
getcontext().prec=2500
ln2=Decimal(2).ln(); ln3=Decimal(3).ln()
alpha=ln3/ln2
# exact rational from the decimal expansion (2490 digits kept)
getcontext().prec=2500
num=int(alpha*Decimal(10)**2450); den=10**2450
a=[]; x_n,x_d=num,den
p_prev,q_prev,p,q=0,1,1,0
conv=[]
while len(a)<2010:
    c=x_n//x_d; a.append(c)
    p_prev,p=p,c*p+p_prev; q_prev,q=q,c*q+q_prev
    conv.append((p,q))
    x_n,x_d=x_d,x_n-c*x_d
    if x_d==0: break
print('partial quotients',len(a),'first 24:',a[:24],'time',round(time.time()-t0,1))
# digits of q_1999, q_2000 (indices from 0: a[0]=1 -> convergent 0 is 1/1)
print('digits q_1999',len(str(conv[1999][1])),'q_2000',len(str(conv[2000][1])))
getcontext().prec=60
def val(k):
    p,q=conv[k]
    # A*|L ln2 - A ln3| with A=q, L=p
    d=abs(Decimal(p)*ln2-Decimal(q)*ln3)  # needs high precision of ln: recompute at 2500
    return d
getcontext().prec=2500
def val_hp(k):
    p,q=conv[k]
    return Decimal(q)*abs(Decimal(p)*ln2-Decimal(q)*ln3)
getcontext().prec=2500
vals={}
for k in range(0,2001):
    vals[k]=val_hp(k)
getcontext().prec=30
for par in (0,1):
    pass
for par in (0,1):
    ks=[k for k in range(0,2001) if k%2==par]
    kmin=min(ks,key=lambda k:vals[k])
    print('parity',par,'min over k<=%d: index %d value %s'%(max(ks),kmin,+vals[kmin]),'A digits',len(str(conv[kmin][1])), 'A',conv[kmin][1] if len(str(conv[kmin][1]))<15 else '...')
# the quoted values
for k in range(0,40):
    p,q=conv[k]
    if (p,q) in [(301994,190537),(1054,665)]: print('found',p,q,'k',k,'value',+vals[k])
