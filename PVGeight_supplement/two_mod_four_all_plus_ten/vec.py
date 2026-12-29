# the four vectors of the table, in the full n x n matrix Q; also that the degrees fit
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import importlib.util,sys; sp=importlib.util.spec_from_file_location("four","four.py"); f=importlib.util.module_from_spec(sp); sp.loader.exec_module(f)
V={0:[0,-1,2,-1,-1,1,1,0],1:[0,1,-1,1,1,-1,-1,0,0,0],2:[1,-1,0,0,0,0,-1,0,0,1,0,0,0,-1],3:[1]+[-1]*7+[1]*7+[-1]}
for i,x in V.items():
    n,p,_,z,cd=f.L[i]; print(n,p,x,f.full(n,p,z,cd,x))
