#!/bin/sh
# second program (streamC.py) on g(708588,826686): the four remaining exclusions, 12 parts each, low priority
cd "$(dirname "$0")"
for t in -198606 -241524 282764 -184300; do
  for k in 0 1 2 3 4 5 6 7 8 9 10 11; do
    nice -n 10 /c/Users/Irina/AppData/Local/Programs/Python/Python313/python.exe -I streamC.py 422461983356340643827440098583799941137 708588 826686 $t $k 12 > c11_${t}_$k.txt 2>&1 &
  done
  wait
  echo "second program t $t done $(date '+%a %H:%M')  hits: $(cat c11_${t}_*.txt | grep -c 'HIT (passes)')  parts: $(cat c11_${t}_*.txt | grep -c 'part')" >> c11_summary.txt
done
