#!/bin/bash
# The seven cases of the table: arguments D pA nA pB nB samples seed (lower sets of the levels below nA and nB).
cd "$(dirname "$0")" || exit 1
dotnet build -c Release -v q > /dev/null || exit 1
for a in "14 2 6 3 5" "20 2 6 3 5" "30 2 6 3 5" "20 2 6 7 4" "30 2 6 7 4" "20 2 6 5 4" "20 2 7 3 6"; do
  echo "### $a"
  dotnet bin/Release/net9.0/rlow.dll $a 2000 1 | grep -E '^N1|^D=|f in \(0\.5,1\]'
done
