# Exact: for each 22-pattern vertex law, no outside pattern has image 0 in Q^45/span(A_T); so no law with support T + one pattern.
import json,sys
sys.path.insert(0,"."); sys.argv=["x"]; from exact23 import quotient
a=json.load(open('../vert_2.json'))
for idx,T in enumerate(a):
    if len(T)!=22: continue
    Q=quotient(T); print('vert_2 index',idx,'outside',len(Q),'dim',len(Q[0]),'zero images',sum(all(x==0 for x in q) for q in Q))
