use strict; use warnings;
my @p = (2,3,5); my @n = (9,5,4); my @m = (13,8,6); my @a = (453,215,553);
my @P = map { $p[$_] ** $n[$_] } 0..2;
my $M1 = $a[1]*$P[2] - $a[2]*$P[1]; my $M2 = $a[2]*$P[0] - $a[0]*$P[2]; my $M3 = $a[0]*$P[1] - $a[1]*$P[0];
print "M = $M1 $M2 $M3; relation = ", $M1*$P[0]+$M2*$P[1]+$M3*$P[2], "\n";
my $Y = 6.45; print "n,m at Y: ", join(" ", map { int($Y/log($p[$_])) . "," . int(1.5*$Y/log($p[$_])) } 0..2), "\n";
# digits of the two ends and a middle point of [553/625, 553/625 + 5^-7), exactly, with denominator 5^7*2^20*3^12
my $den = 5**7 * 2**14 * 3**9; my $lo = $den / 625 * 553; my $width = $den / 5**7;
for my $x ($lo, $lo + int($width/2), $lo + $width - 1) {
  my @out;
  for my $i (0..2) { my $r = $x; my $d = ''; for my $k (1..$m[$i]+1) { $r *= $p[$i]; my $g = int($r / $den); $r -= $g * $den; $d .= $g if $k > $n[$i]; } push @out, "base $p[$i]: $d"; }
  print join("  ", @out), "\n";
}
