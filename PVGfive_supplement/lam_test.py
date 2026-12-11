import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test22_fast import excluded22
M = int(sys.argv[1]); T0 = time.time()
ex = excluded22(M, [-300, -278, -222, -74, 68, 84, 156, 182])
print(M, "excluded", ex, "time", round(time.time() - T0), flush=True)
