using System;
using System.Collections.Generic;
using System.Numerics;
// Empirical covering height for claim (A): smallest X (on a geometric grid) such that every integer |t| <= eta X is a difference
// a - b with a in B_3(1/D) cap [-X, X] and b in B_2(1/D) cap [-2X, 2X]  (eta = 1/2).  Brute force.  Usage: cover D [Xmax] [eta]
class C {
  static List<long> Ball(long p, long D, long xmax) {
    var lv = new List<long>(); for (long n = 1; ; n++) { BigInteger q = BigInteger.Pow(p, (int)(n * n)); if (q > (BigInteger)D * xmax) break; lv.Add((long)q); }
    var res = new List<long>();
    for (long k = 0; k <= xmax; k++) { bool ok = true; foreach (long q in lv) { long r = k % q; long d = Math.Min(r, q - r); if (D * d >= q) { ok = false; break; } } if (ok) res.Add(k); }
    return res;
  }
  static void Main(string[] a) {
    long D = long.Parse(a[0]); long Xmax = a.Length > 1 ? long.Parse(a[1]) : 20000000; double eta = a.Length > 2 ? double.Parse(a[2], System.Globalization.CultureInfo.InvariantCulture) : 0.5;
    var A3 = Ball(3, D, Xmax); var B2 = Ball(2, D, 2 * Xmax);
    // symmetric sets: elements +-k
    long found = -1;
    for (double xd = 100; xd <= Xmax; xd *= 1.25) {
      long X = (long)xd; long T = (long)(eta * X);
      // A = {-a..a : a in A3, a <= X}, B = {-b..b : b in B2, b <= 2X}
      var Al = new List<long>(); foreach (long x in A3) { if (x > X) break; Al.Add(x); if (x != 0) Al.Add(-x); }
      var Bl = new List<long>(); foreach (long x in B2) { if (x > 2 * X) break; Bl.Add(x); if (x != 0) Bl.Add(-x); }
      Al.Sort(); Bl.Sort();
      var cnt = new int[2 * T + 1]; var cov = new bool[2 * T + 1]; long left = 2 * T + 1; long hits = 0; bool full = (a.Length > 3);
      foreach (long av in Al) {
        // b with av - b in [-T, T]  <=>  b in [av - T, av + T]
        int lo = Bl.BinarySearch(av - T); if (lo < 0) lo = ~lo; 
        for (int j = lo; j < Bl.Count && Bl[j] <= av + T; j++) { hits++; int idx = (int)(av - Bl[j] + T); cnt[idx]++; if (!cov[idx]) { cov[idx] = true; left--; } }
        if (left == 0 && !full) break;
      }
      double lam = (double)hits / (2 * T + 1); double s2 = 0; foreach (int c in cnt) s2 += (double)c * c; double Cw = (s2 / (2 * T + 1)) / (lam * lam);
      Console.WriteLine($"D={D} X={X} |A|={Al.Count} |B|={Bl.Count} lambda_eff={lam:F3} uncovered={left} frac={(double)left/(2*T+1):F4} exp(-lambda)={Math.Exp(-lam):F4} Cwin={Cw:F3} 4/3+1/lam={4.0/3+1/lam:F3}");
      if (left == 0 && found < 0) { found = X; break; }
    }
    if (found > 0) { double L = Math.Log(D); Console.WriteLine($"FIRST FULL COVERAGE at X={found}: ln X / L^2 = {Math.Log(found) / (L * L):F3}"); }
  }
}
