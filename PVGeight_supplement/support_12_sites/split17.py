import pickle, sys
src, dst = [int(a) for a in sys.argv[1].split(",")], int(sys.argv[2]); nxt = dst
for p in src:
    O, todo = pickle.load(open(f"t17_{p}.pkl", "rb"))
    chunks = [todo[i::3] for i in range(3)]
    pickle.dump((O, chunks[0]), open(f"t17_{p}.pkl", "wb"))
    for ch in chunks[1:]: pickle.dump((O, ch), open(f"t17_{nxt}.pkl", "wb")); print(p, "->", nxt, len(ch)); nxt += 1
