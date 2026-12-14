#!/bin/sh
cd "$(dirname "$0")"
for t in 169994 -184300 -198606 -241524 282764; do
  for k in 0 1 2 3 4 5 6 7 8 9; do
    /c/Users/Irina/AppData/Local/Programs/Python/Python313/python.exe -I streamB.py 422461983356340643827440098583799941137 708588 826686 $t $k 10 > v11_${t}_$k.txt 2>&1 &
  done
  wait
  echo "t $t done $(date '+%H:%M')  hits: $(cat v11_${t}_*.txt | grep -c 'HIT')  parts: $(cat v11_${t}_*.txt | grep -c 'part')" >> v11_summary.txt
done
