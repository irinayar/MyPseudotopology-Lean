import time
exec(open('census13_g.py').read())
exec(open('census13_big.py').read())

g_small = 14146707990909081931
gprime = 74578297944336277

print('building g (small)...')
t0=time.time(); Sg = setup13(g_small); print('done', time.time()-t0)
print('building gprime (big)...')
t0=time.time(); Sgp = setup13_big(gprime); print('done', time.time()-t0)

MAXT = 10000000
t0 = time.time()
survivors = []
for t in list(range(1, MAXT+1, 2)) + list(range(-1, -MAXT-1, -2)):
    if test_t13(t, Sg):
        continue
    if test_t13_big(t, Sgp):
        continue
    survivors.append(t)
t1 = time.time()
survivors.sort()
print('odd |t| <=', MAXT, ': survivor count =', len(survivors), 'time', t1-t0, 's')
print(survivors)
