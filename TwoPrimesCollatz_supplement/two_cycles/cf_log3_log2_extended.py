# Extends the continued-fraction record of log_2 3 (= ln3/ln2) well beyond index 2000, to get a larger explicit
# c_+(A), c_-(A) record (min over convergents of each parity of index <= k of A'*|L ln2 - A' ln3|), for the
# question of TwoPrimesCollatzII (how close 2^L can be to 3^A). Same method as cf_log3_log2_check.py, carried further.
from decimal import Decimal, getcontext
import time, sys
NDIG=int(sys.argv[1]) if len(sys.argv)>1 else 12000
NTERMS=int(sys.argv[2]) if len(sys.argv)>2 else 10000
t0=time.time()
getcontext().prec=NDIG+60
ln2=Decimal(2).ln(); ln3=Decimal(3).ln()
alpha=ln3/ln2
num=int(alpha*Decimal(10)**NDIG); den=10**NDIG
a=[]; x_n,x_d=num,den
p_prev,q_prev,p,q=0,1,1,0
conv=[]
while len(a)<NTERMS+10:
    c=x_n//x_d; a.append(c)
    p_prev,p=p,c*p+p_prev; q_prev,q=q,c*q+q_prev
    conv.append((p,q))
    x_n,x_d=x_d,x_n-c*x_d
    if x_d==0: break
print('partial quotients computed:',len(a),' time',round(time.time()-t0,1)); sys.stdout.flush()
getcontext().prec=NDIG+60
def val_hp(k):
    p,q=conv[k]
    return Decimal(q)*abs(Decimal(p)*ln2-Decimal(q)*ln3)
best={0:(None,-1),1:(None,-1)}
for k in range(0,min(NTERMS,len(conv))):
    par=k%2
    v=val_hp(k)
    if best[par][0] is None or v<best[par][0]:
        best[par]=(v,k)
    if k%2000==0: print('k=',k,'t=',round(time.time()-t0,1)); sys.stdout.flush()
for par in (0,1):
    v,k=best[par]
    p,q=conv[k]
    print('parity',par,'min over k<=%d at index %d: value %s  (A has %d digits)'%(min(NTERMS,len(conv))-1,k,str(+v)[:30],len(str(q))))
