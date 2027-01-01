# Three of the nine patterns of swaps30.py are impossible because of the vectors xi_o with |xi_o|^2 = 90/v_o - 18 + 2z_o and
# xi_o.xi_o' = -y.y', an even number that is 2 - 2(s.s') modulo 4.  All bounds have certificates with integers.
import itertools, sys
from fractions import Fraction as Q
from math import lcm
from swaps30 import *
def pat(**k):
    v=[0]*nT
    for n,c in k.items(): v[T.index(eval(n.replace('t','(',1).replace('_',',').replace('m','-')+')'))]=c
    return v
def no(O,row,rhs,f,G=()):     # the pattern has no weights with row.(v,m) <= rhs (and G.(v,m) <= 0 for the rows in G)
    k=len(O); E,e=moments(O,0); q=lcm(*[Q(a).denominator for a in row+[rhs]]); U=[r+[0] for r in rows(O)]+[[0]*k+[1]]+list(G)+[[int(Q(a)*q) for a in row]]
    return excluded(U,[80]*k+[8*f]+[0]*len(G)+[int(Q(rhs)*q)],E,e)
def low(O,i,b,f,G=()): return no(O,[int(j==i) for j in range(len(O)+1)],b,f,G)          # v_i > b
def high(O,i,b,f): return no(O,[-int(j==i) for j in range(len(O)+1)],-Q(b),f)    # v_i < b
dot=lambda s,t:sum(a*b for a,b in zip(s,t)); xi=lambda v,z:90/Q(v)-18+2*z
# j: two orbits of the same type with two split pairs: v > 45/8, so |xi|^2 < 2, but the product is at least 2
O=orbits(pat(t0_0_1=1,t0_1_0=1,t1_0_0=1,t0_1_m1=2,t0_1_1=1,t1_m1_0=2,t1_0_m1=2,t1_0_1=1,t1_1_0=1,t1_1_1=1)); I=[i for i in range(len(O)) if O.count(O[i])==2 and size[O[i]]==2][:2]
print('j',[str(T[O[i]]) for i in I],all(low(O,i,Q(45,8),4) for i in I),xi(Q(45,8),2)==2,dot(T[O[I[0]]],T[O[I[1]]])%2==0)
# e: four triples with v > 61/10 are orthogonal; a double has v > 9/2+1/20
O=orbits(pat(t0_0_1=2,t0_1_0=2,t1_m1_0=1,t1_0_m1=1,t1_0_1=1,t1_1_0=1,t1_m1_m1=1,t1_m1_1=1,t1_1_m1=1,t1_1_1=1)); R=[i for i in range(len(O)) if size[O[i]]==3]; D=[i for i in range(len(O)) if size[O[i]]==2]
t,d=Q(61,10),Q(91,20)
print('e',all(low(O,i,t,6) for i in R),low(O,D[0],d,6),'orthogonal',xi(t,3)**2<16 and all(dot(T[O[i]],T[O[j]])%2 for i in R for j in R if i<j),'even',all(dot(T[O[D[0]]],T[O[i]])%2==0 for i in R),'double',float(xi(d,2)),'<',float(4*4/xi(t,3)))
# d: joint bound, 4/|xi|^2 = 4v/(90-12v) >= 4/3+10/9(v-6) for triples and 90/v <= 90(a+b-v)/(ab) for a<=v<=b
O=orbits(pat(t0_0_1=1,t0_1_0=1,t1_0_0=1,t0_1_m1=1,t1_m1_0=1,t1_0_m1=1,t1_m1_m1=1,t1_m1_1=1,t1_1_m1=1,t1_1_1=2)); R=[i for i in range(len(O)) if size[O[i]]==3][:4]; D=[i for i in range(len(O)) if size[O[i]]==2]
G=[[0]*(len(O)-2)+[-1,1,0]]        # of the two triples of the same type we take the one with the larger weight
a,b=Q(23,5),Q(21,4); lo=[Q(6)]*3+[Q(11,2)]
print('d',[str(T[O[i]]) for i in R],all(low(O,i,c,8,G) for i,c in zip(R,lo)),all(high(O,i,Q(15,2),8) for i in R),all(low(O,i,a,8) and high(O,i,b,8) for i in D),'orthogonal',all(xi(x,3)*xi(y,3)<16 for x,y in itertools.combinations(lo,2)) and all(dot(T[O[i]],T[O[j]])%2 for i,j in itertools.combinations(R,2)))
for i in D:
    row=[Q(0)]*(len(O)+1)
    for j in R: row[j]=Q(10,9)
    row[i]=90/(a*b)
    print('   double',T[O[i]],'even',all(dot(T[O[i]],T[O[j]])%2==0 for j in R),no(O,row,90*(a+b)/(a*b)-14-4*Q(4,3)+4*6*Q(10,9),8,G))

# control of the proof by hand for the patterns with eight triples, with fractions.  e = weight of the single orbits (and of the double in i)
# c: three singles and the signs eps_i; i: one single (0,0,1) and the double (1,-1,0).  How many groups of sizes fit 8*size >= sum?
def need(s): return -(-s//8)
def grid(lo,hi,n): return [lo+(hi-lo)*Q(j,n) for j in range(n+1)]
for ep in itertools.product((1,-1),repeat=3):
    fit=[e for e in grid(Q(1,100),Q(5),499) if need(Q(25,2)-e-e*Q(sum(ep),2))+sum(need(Q(45,2)-e+e*Q(sum(ep),2)-x*e) for x in ep)<=8]
    print('c',ep,'possible for e in',(float(min(fit)),float(max(fit))) if fit else None)
for ep in (1,-1):       # h-group, g of the pair that is split by the single, two other g
    fit=[e for e in grid(Q(1,100),Q(5),499) for l in [Q(25,2)-(e if ep==1 else 0)] for g0 in [Q(45,2)-(e if ep==1 else 0)] for g in [Q(45,2)-(0 if ep==1 else e)] if need(l)+need(g0)+2*need(g)<=10]
    print('i',ep,'possible for e in',(float(min(fit)),float(max(fit))) if fit else None)
