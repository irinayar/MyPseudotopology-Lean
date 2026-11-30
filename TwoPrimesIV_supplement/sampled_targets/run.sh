#!/bin/bash
# Pseudo-random targets t in [-X/2, X/2] (seed 17); all witnesses with |k| <= X are listed by the program
# ../../TwoPrimes_supplement/programs/witness (mode check). One summary line per height.
cd "$(dirname "$0")" || exit 1
W=../../TwoPrimes_supplement/programs/witness
dotnet build -c Release "$W" -v q > /dev/null || exit 1
dll=$(ls "$W"/bin/Release/*/witness.dll | head -1)
export DOTNET_ROLL_FORWARD=Major
scan() {   # D count X1 X2 ...
  D=$1; N=$2; shift 2
  for X in "$@"; do
    H=$((X/2))
    dotnet "$dll" "$D" check "$X" "$N" 17 -"$H" "$H" | awk -v D="$D" -v X="$X" '/witnesses=/ {split($4,a,"="); n=a[2]; s+=n; s2+=n*n; c++; if(min==""||n<min)min=n; if(n==0)z++} END{m=s/c; printf "D=%s X=%s targets=%d mean=%.2f var=%.2f min=%d zero=%d lnX/L^2=%.3f\n",D,X,c,m,s2/c-m*m,min,z,log(X)/(log(D)^2)}'
  done
}
scan 20 300 40000000 100000000 250000000 600000000
scan 30 300 3000000000 10000000000 30000000000 100000000000 300000000000
scan 24 300 100000000 300000000 1000000000
