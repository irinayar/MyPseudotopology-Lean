using System;
using System.Collections.Generic;
using System.Linq;
// Log-model of the multi-stage recursion (note AB) at constructed heights: merged order of the levels of both balls with J_n >= 1,
// 1D stage windows A_s = min(2(2 J_n + 1), 4 (1 + r)/D), r = w_Ylast / w (ratio of the last chosen weight of the other chain to the current weight),
// relative error r_1(S) = sum_{s=1}^{S} 2^{s-1} e_s / A_s with e_s = 1 (all stages treated as 1D: optimistic for 2D stages).
// Usage: stagemodel p q x L0 L1 step
class P {
  static void Main(string[] a) {
    int p = int.Parse(a[0]), q = int.Parse(a[1]); var ci = System.Globalization.CultureInfo.InvariantCulture; double x = double.Parse(a[2], ci), L0 = double.Parse(a[3], ci), L1 = double.Parse(a[4], ci), st = double.Parse(a[5], ci);
    double al = Math.Log(p), be = Math.Log(q);
    for (double L = L0; L <= L1; L += st) {
      int N = (int)Math.Ceiling(Math.Sqrt((x * L * L + L) / al)) + 1, M = (int)Math.Ceiling(Math.Sqrt((x * L * L + L) / be)) + 1;
      // levels with J >= 1: rho_n = l^(2n-1)/D >= 1
      var lev = new List<(int chain, int n, double lnw, double lnJ)>();
      for (int n = 1; n < N; n++) { double lnrho = (2 * n - 1) * al - L; if (lnrho >= 0) lev.Add((0, n, (n - 1.0) * (n - 1) * al, lnrho)); }
      for (int m = 1; m < M; m++) { double lnrho = (2 * m - 1) * be - L; if (lnrho >= 0) lev.Add((1, m, (m - 1.0) * (m - 1) * be, lnrho)); }
      lev = lev.OrderByDescending(t => t.lnw).ToList();
      double lastP = (N - 1.0) * (N - 1) * al, lastQ = (M - 1.0) * (M - 1) * be; // top levels chosen in stage 0
      var lnA = new List<double>(); int cntJgeD = 0;
      foreach (var t in lev) {
        double lastOther = t.chain == 0 ? lastQ : lastP; double lnr = lastOther - t.lnw; if (lnr < 0) lnr = 0;
        double lnWw = Math.Log(4) + Math.Log(1 + Math.Exp(Math.Min(lnr, 700))) - L; if (lnr > 700) lnWw = Math.Log(4) + lnr - L;
        double lnAw = Math.Log(2) + Math.Log(2) + t.lnJ; double lnAs = Math.Min(lnAw, lnWw); lnA.Add(lnAs);
        if (t.lnJ >= L) cntJgeD++;
        if (t.chain == 0) lastP = t.lnw; else lastQ = t.lnw;
      }
      // relative error r(S) = sum_{s=1}^S 2^{s-1}/A_s, S = number of certified stages from the top; find largest S with r(S) < 0.1
      double r = 0; int Sbest = 0; for (int s = 1; s <= lnA.Count; s++) { r += Math.Exp((s - 1) * Math.Log(2) - lnA[s - 1]); if (r < 0.1) Sbest = s; else if (r > 1e6) break; }
      int below1 = lnA.Count(v => v < 0);
      Console.WriteLine($"L={L:F0} levels(J>=1)={lev.Count} levels(J>=D)={cntJgeD} certifiable stages={Sbest} ({100.0 * Sbest / lev.Count:F1}% of levels with J>=1, {100.0 * Sbest / Math.Max(1, cntJgeD):F0}% of those with J>=D) stages with A<1: {below1}");
    }
  }
}
