#!/bin/bash
# Cluster model for D = 20..400, pairs {2,3} and {2,7}, by the program ../../TwoPrimes_supplement/programs/nonres
# (mode scan: D l xlo xhi J0/D). Keeps the summary line of every run in run.txt, then summarizes.
cd "$(dirname "$0")" || exit 1
P=../../TwoPrimes_supplement/programs/nonres
dotnet build -c Release "$P" -v q > /dev/null || exit 1
dll=$(ls "$P"/bin/Release/*/nonres.dll | head -1)
export DOTNET_ROLL_FORWARD=Major
: > run.txt
for l in 3 7; do
  for D in $(seq ${1:-20} ${2:-400}); do
    dotnet "$dll" scan "$D" "$l" 3.4 6 1 | grep -m1 '^D=' >> run.txt
  done
done
echo "lines: $(wc -l < run.txt)   (then: python -I summary.py run.txt)"
