using System;
using System.Collections.Generic;
using System.Numerics;
// Fluctuation of the exact four-term representation count R_low(z) = #{(t1,t2,s1,s2): t1-t2-s1+s2 = z} of two lower digit sets
// around its uniform envelope, at random shifts z.  Usage: rlow D pA nTopA pB nTopB nsamples [seed]
class P {
  static List<(long w, long J)> Lower(int p, long D, int nTop) {
    var L = new List<(long, long)>();
    for (int n = 1; n < nTop; n++) { BigInteger q = BigInteger.Pow(p, n * n), qp = BigInteger.Pow(p, (n - 1) * (n - 1)); long J = (long)((q - 1) / (D * qp)); if (J > 0) L.Add(((long)qp, J)); }
    return L;
  }
  static double R2f(List<(long w, long J)> L, long y) {
    double wt = 1;
    for (int i = L.Count - 1; i >= 0; i--) { long a = (long)Math.Round((double)y / L[i].w); long J2 = 2 * L[i].J; if (Math.Abs(a) > J2) return 0; y -= a * L[i].w; double q = (J2 + 1 - Math.Abs(a)); wt *= q * q; }
    return y == 0 ? wt : 0;
  }
  static double R(List<(long w, long J)> L, long y) {
    double wt = 1;
    for (int i = L.Count - 1; i >= 0; i--) { long a = (long)Math.Round((double)y / L[i].w); long J2 = 2 * L[i].J; if (Math.Abs(a) > J2) return 0; y -= a * L[i].w; wt *= (J2 + 1 - Math.Abs(a)); }
    return y == 0 ? wt : 0;
  }
  static void Enum(List<(long w, long J)> L, int i, long x, double wt, List<(long, double)> o) {
    if (i < 0) { o.Add((x, wt)); return; }
    long J2 = 2 * L[i].J; for (long a = -J2; a <= J2; a++) Enum(L, i - 1, x + a * L[i].w, wt * (J2 + 1 - Math.Abs(a)), o);
  }
  static double Size(List<(long w, long J)> L) { double s = 1; foreach (var t in L) s *= 2 * t.J + 1; return s; }
  static double H4c(double x, double[] w) { double s = 0; foreach (var wi in w) s += wi / 2; double prod = 1; foreach (var wi in w) prod *= wi; double t = x + s, r = 0;
    for (int m = 0; m < 16; m++) { double sh = 0; int bits = 0; for (int i = 0; i < 4; i++) if ((m >> i & 1) != 0) { sh += w[i]; bits++; } double y = t - sh; if (y > 0) r += ((bits & 1) == 0 ? 1 : -1) * y * y * y / 6; } return r / prod; }
  static void Main(string[] a) {
    long D = long.Parse(a[0]); int pA = int.Parse(a[1]), nA = int.Parse(a[2]), pB = int.Parse(a[3]), nB = int.Parse(a[4]); int ns = int.Parse(a[5]); int seed = a.Length > 6 ? int.Parse(a[6]) : 1;
    var LA = Lower(pA, D, nA); var LB = Lower(pB, D, nB);
    var supp = new List<(long, double)>(); Enum(LA, LA.Count - 1, 0, 1, supp);
    var supp2 = new List<(double, double)>(); foreach (var (x, w) in supp) supp2.Add((x, w * w));
    double hA = 0, hB = 0; foreach (var t in LA) hA += (double)t.J * t.w; foreach (var t in LB) hB += (double)t.J * t.w;
    double sizeA = Size(LA), sizeB = Size(LB); double[] ww = { 2 * hA, 2 * hA, 2 * hB, 2 * hB }; double S = 2 * (hA + hB);
    double env0 = sizeA * sizeA * sizeB * sizeB * H4c(0, ww);
    double hA2 = 0, hB2 = 0; for (int i = 0; i < LA.Count - 1; i++) hA2 += (double)LA[i].J * LA[i].w; for (int i = 0; i < LB.Count - 1; i++) hB2 += (double)LB[i].J * LB[i].w; var tA = LA[LA.Count - 1]; var tB = LB[LB.Count - 1]; double W1 = 2 * hA2 + 2 * hB2; double N1 = (4.0 * tA.J + 1) * (4.0 * tB.J + 1) * (2 * W1) / (4.0 * tA.J * tA.w + 4.0 * tB.J * tB.w);
    Console.WriteLine($"N1={N1:F2} (topA J={tA.J} w={tA.w}; topB J={tB.J} w={tB.w})");
    Console.WriteLine($"D={D} |TA|={sizeA} |TB|={sizeB} hullA={hA} hullB={hB} supp={supp.Count} Renv(0)={env0:E3} levelsA={LA.Count} levelsB={LB.Count}");
    var rng = new Random(seed); var rows = new List<(double f, double ratio, double env, double neff)>();
    for (int s = 0; s < ns; s++) {
      double u = rng.NextDouble() * 2 - 1; // uniform in [-1,1] of S, but weight toward bulk via sqrt to get more tail? use direct
      long z = (long)(u * S);
      double env = sizeA * sizeA * sizeB * sizeB * H4c((double)z, ww); if (env <= 0) continue;
      double Rv = 0, Rs = 0; foreach (var (x, w) in supp) { double rb = R(LB, x + z); if (rb != 0) { Rv += w * rb; Rs += w * w * R2f(LB, x + z); } }
      rows.Add((env / env0, Rv / env, env, Rs > 0 ? Rv * Rv / Rs : 0));
    }
    // bins by f = env/env0
    double[] edges = { 1.0, 0.5, 0.2, 0.1, 0.05, 0.01, 0.001, 0.0001, 0 };
    for (int b = 0; b + 1 < edges.Length; b++) {
      var sel = rows.FindAll(r => r.f <= edges[b] && r.f > edges[b + 1]); if (sel.Count == 0) continue;
      double m = 0, m2 = 0, me = 0; foreach (var r in sel) { m += r.ratio; me += r.env; } m /= sel.Count; me /= sel.Count; foreach (var r in sel) m2 += (r.ratio - m) * (r.ratio - m); double sd = Math.Sqrt(m2 / sel.Count);
      double mn = 1e9, mx = 0; foreach (var r in sel) { mn = Math.Min(mn, r.ratio); mx = Math.Max(mx, r.ratio); }
      double mne = 0; foreach (var r in sel) mne += r.neff; mne /= sel.Count;
      Console.WriteLine($"Neff={mne:E2} sd^2*Neff={sd * sd * mne:F3} f in ({edges[b + 1]},{edges[b]}]: n={sel.Count} meanEnv={me:E2} mean ratio={m:F5} sd={sd:E3} min={mn:F4} max={mx:F4} sd*sqrt(env)={sd * Math.Sqrt(me):F3}");
    }
  }
}
