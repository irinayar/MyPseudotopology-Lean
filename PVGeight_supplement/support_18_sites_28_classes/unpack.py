# writes cert/<number>.json for every certificate in certs.json; run before checkc.py
import json,os
os.makedirs("cert",exist_ok=True)
for c in json.load(open("certs.json")): json.dump(c,open(f"cert/{c[0]}.json","w"))
