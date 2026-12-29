import sys,os,time
sys.path.insert(0,os.getcwd())
import comp,comp2
src=open("comp.py").read().replace(">25: raise",">80: raise"); ns={"__name__":"x"}; exec(src,ns); ns["minev"]=comp2.minev
t=time.time(); o=ns["full"](30); o=list(o.values()) if isinstance(o,dict) else list(o); print(len(o),"structures",round(time.time()-t,1),"s; first:",o[0])
shapes=[]
for sz,col,H in [x[:3] for x in o]:
    m=len(sz); left=set(range(m)); comps=[]
    while left:
        st=[left.pop()]; c=[]
        while st:
            i=st.pop(); c.append(i)
            for j in list(left):
                if H[i][j]: left.remove(j); st.append(j)
        full=all(H[i][j] or i==j or col[i]==col[j] and False for i in c for j in c)
        comps.append((sum(sz[i] for i in c if col[i]==1),sum(sz[i] for i in c if col[i]!=1),full,len(c)))
    shapes.append(tuple(sorted(comps,reverse=True)))
six=[s for s in shapes if len(s)==5 and all(a+b==6 and f and k==(a>0)+(b>0) for a,b,f,k in s)]
print(len(six),"are five complete graphs with 6 sites, different:",len(set(six))); print("others:",[s for s in shapes if s not in six])
