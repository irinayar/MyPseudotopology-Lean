# Breadth-first edge walk over classes of 18-pattern vertex laws on 10 sites (up to permutations and the change
# of all signs). Start: the 11 classes known after the first walk (T18.json: 6 old, T18new.json: 5 new). The first
# walk already used the edges of the 6 old ones (ends_edges.json). For every class not yet expanded: list its
# positive fours (ends.fours), walk each edge to its other end (ends.endpoint), and compare the end with all
# known classes (classify.iso). New classes are expanded in the next round. Stops when a round finds nothing new
# or after MAXROUND rounds.
import json,sys
sys.path.insert(0,'.')
import ends as E
import classify as C
MAXROUND=int(sys.argv[1]) if len(sys.argv)>1 else 3
old=json.load(open('T18.json')); new=json.load(open('T18new.json'))
reps=old+new; expanded=[True]*len(old)+[False]*len(new)
M=[C.masks(r) for r in reps]; INV=[C.invariant(m) for m in M]
def find(e):
    m=C.masks(e); cm=C.comp(m); im=C.invariant(m); ic=C.invariant(cm)
    for k,r in enumerate(M):
        if len(r)!=len(m): continue
        if im==INV[k] and C.iso(m,r): return k
        if ic==INV[k] and C.iso(cm,r): return k
    return -1
log={'rounds':[]}
for rnd in range(1,MAXROUND+1):
    todo=[k for k in range(len(reps)) if not expanded[k]]
    if not todo: break
    R={'expand':todo,'edges':[]}
    for k in todo:
        nc,pos=E.fours(reps[k],900+k)
        print('round',rnd,'class',k,'candidates',nc,'positive fours',len(pos),flush=True)
        for Pq in pos:
            e,u=E.endpoint(reps[k],Pq)
            for r in E.A: assert sum(r[x]*p for x,p in u.items())==E.F(2,9)
            j=find(e)
            if j<0:
                reps.append(e); M.append(C.masks(e)); INV.append(C.invariant(M[-1])); expanded.append(False); j=len(reps)-1
                print('  new class',j,'size',len(e),flush=True)
            R['edges'].append({'from':k,'add':list(Pq),'end':e,'end_class':j,'weights':{str(a):str(b) for a,b in u.items()}})
        expanded[k]=True
    log['rounds'].append(R)
    print('round',rnd,'classes now',len(reps),'unexpanded',expanded.count(False),flush=True)
log['reps']=reps; log['expanded']=expanded
json.dump(log,open('walk_out.json','w'))
print('done: classes',len(reps),'all expanded' if all(expanded) else 'NOT all expanded',flush=True)
