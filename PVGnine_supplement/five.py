"""Five sites F: sum over the used classes of (p-5)((sum of x over F)^2-1) is known from C.  Every class with p<=5 gives at most 0."""
from heavysets7 import *
rows=json.load(open(sys.argv[1]+'/structures_18.json'))
def five(i,F):
    d=Data(rows[i]); m2=np.full(len(X),16)
    for u in np.array_split(np.arange(len(X)),20): m2[u]=np.minimum(16,np.where(pats(u),d.B2[:,None],99).min(0))
    F=list(F); v=np.zeros(18,int); v[F]=1; total=int(2*v@d.M@v-54-5*(v@d.C@v-28)); big=np.where(m2>10)[0]
    print(i,'sites',[f+1 for f in F],'total',total,'classes that may have p>5:',[(''.join('+' if a>0 else '-' for a in X[x]),'p<=%g'%(m2[x]/2),'term<=%g'%((m2[x]/2-5)*(int(v@X[x])**2-1))) for x in big],'other bounds',sorted(set((m2[m2<=10]/2).tolist())))
    return total>sum((m2[x]/2-5)*(int(v@X[x])**2-1) for x in big)
print(five(1694,range(9,14)),five(332,[7,8,9,16,17]),five(927,[8,9,10,11,17]))
