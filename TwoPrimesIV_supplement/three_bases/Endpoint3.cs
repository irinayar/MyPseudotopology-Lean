using System;
using System.Collections.Generic;
using System.Numerics;
using System.Text;

// Three pairwise coprime bases p[0..2], ratio R. For a piece of Y on which n_i = floor(Y/ln p_i) and
// m_i = floor(R Y/ln p_i) are constant, count the non-zero configurations beta_i = a_i / P_i (P_i = p_i^n_i)
// whose intervals [beta_i, beta_i + h_i), h_i = p_i^-(m_i+1), have a common point.
public static class Endpoint3
{
    static BigInteger FloorDiv(BigInteger a, BigInteger b) { BigInteger q = BigInteger.Divide(a, b); if (a % b != 0 && ((a < 0) != (b < 0))) q -= 1; return q; }
    static BigInteger RoundDiv(BigInteger a, BigInteger b) { return FloorDiv(2 * a + b, 2 * b); }

    static void ExtGcd(BigInteger a, BigInteger b, out BigInteger x, out BigInteger y)
    {
        BigInteger x0 = 1, x1 = 0, y0 = 0, y1 = 1;
        while (b != 0)
        {
            BigInteger q = a / b, r = a - q * b; a = b; b = r;
            BigInteger t = x0 - q * x1; x0 = x1; x1 = t;
            t = y0 - q * y1; y0 = y1; y1 = t;
        }
        x = x0; y = y0;
    }

    static double Ratio(BigInteger a, BigInteger b) { return (double)((a * 1000000000000L) / b) / 1e12; }

    public class Piece { public int Count; public double Expected; public List<double> Positions = new List<double>(); public bool Capped; }

    public static Piece Solve(int[] p, int[] n, int[] m)
    {
        var P = new BigInteger[3]; var E = new BigInteger[3];
        for (int i = 0; i < 3; i++) { P[i] = BigInteger.Pow(p[i], n[i]); E[i] = BigInteger.Pow(p[i], m[i] + 1 - n[i]); }
        // strict bounds: lo[k] < M_k * (factor) < hi[k]; written as -Pa < M*Ea and M*Eb < Pb
        // M_0 = (b1-b2) P1 P2, M_1 = (b2-b0) P2 P0, M_2 = (b0-b1) P0 P1
        int[] up = { 2, 0, 1 };   // M_k * E[up[k]] < P[upP[k]]
        int[] upP = { 1, 2, 0 };
        int[] dn = { 1, 2, 0 };   // -M_k * E[dn[k]] < P[dnP[k]]
        int[] dnP = { 2, 0, 1 };
        BigInteger S = BigInteger.One << 60;
        var W = new BigInteger[3];
        for (int k = 0; k < 3; k++) { W[k] = P[upP[k]] / E[up[k]] + P[dnP[k]] / E[dn[k]]; if (W[k] < 1) W[k] = 1; }
        BigInteger x, y; ExtGcd(P[0], P[1], out x, out y);
        var g = new BigInteger[] { P[1], -P[0], 0 };
        var h = new BigInteger[] { x * P[2], y * P[2], -1 };
        Func<BigInteger[], BigInteger[]> T = v => new BigInteger[] { v[0] * S / W[0], v[1] * S / W[1], v[2] * S / W[2] };
        Func<BigInteger[], BigInteger[], BigInteger> dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
        int guard = 0;
        while (true)
        {
            var tg = T(g); var th = T(h);
            if (dot(tg, tg) > dot(th, th)) { var t = g; g = h; h = t; var u = tg; tg = th; th = u; }
            BigInteger mu = RoundDiv(dot(tg, th), dot(tg, tg));
            if (mu == 0) break;
            h = new BigInteger[] { h[0] - mu * g[0], h[1] - mu * g[1], h[2] - mu * g[2] };
            if (++guard > 20000) throw new Exception("reduction did not stop");
        }
        var res = new Piece();
        BigInteger D = P[0] * P[1] * P[2];
        for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) res.Expected += Ratio(D, P[i] * E[i] * P[j] * E[j]);
        var gd = new double[3]; var hd = new double[3];
        for (int k = 0; k < 3; k++) { gd[k] = Ratio(g[k], W[k]); hd[k] = Ratio(h[k], W[k]); }
        for (int l = -40; l <= 40; l++)
        {
            double klo = double.NegativeInfinity, khi = double.PositiveInfinity; bool empty = false;
            for (int k = 0; k < 3; k++)
            {
                double c = l * hd[k];
                if (Math.Abs(gd[k]) < 1e-11) { if (Math.Abs(c) > 3) empty = true; continue; }
                double a = (-2.0 - c) / gd[k], b = (2.0 - c) / gd[k];
                klo = Math.Max(klo, Math.Min(a, b)); khi = Math.Min(khi, Math.Max(a, b));
            }
            if (empty || klo > khi) continue;
            if (khi - klo > 20000) { res.Capped = true; khi = klo + 20000; }
            for (long kk = (long)Math.Floor(klo) - 1; kk <= (long)Math.Ceiling(khi) + 1; kk++)
            {
                if (kk == 0 && l == 0) continue;
                var M = new BigInteger[] { kk * g[0] + l * h[0], kk * g[1] + l * h[1], kk * g[2] + l * h[2] };
                bool ok = true;
                for (int k = 0; k < 3 && ok; k++)
                    ok = M[k] * E[up[k]] < P[upP[k]] && -M[k] * E[dn[k]] < P[dnP[k]];
                if (!ok) continue;
                res.Count++;
                // a0 P1 - a1 P0 = M_2, so a0 = M_2 y mod P0
                BigInteger a0 = (M[2] * y) % P[0]; if (a0 < 0) a0 += P[0];
                res.Positions.Add(Ratio(a0, P[0]));
            }
        }
        return res;
    }

    // brute force over numerators, for small P_i only
    public static int Brute(int[] p, int[] n, int[] m)
    {
        var P = new long[3]; var H = new long[3];
        for (int i = 0; i < 3; i++) { P[i] = (long)Math.Pow(p[i], n[i]); H[i] = (long)Math.Pow(p[i], m[i] + 1); }
        int count = 0;
        for (long a0 = 0; a0 < P[0]; a0++)
        {
            long c1 = a0 * P[1] / P[0], c2 = a0 * P[2] / P[0];
            for (long a1 = c1 - 3; a1 <= c1 + 3; a1++)
                for (long a2 = c2 - 3; a2 <= c2 + 3; a2++)
                {
                    long[] a = { a0, a1, a2 };
                    bool ok = true, equal = true;
                    for (int i = 0; i < 3; i++)
                        for (int j = 0; j < 3; j++)
                        {
                            if (i == j) continue;
                            BigInteger diff = (BigInteger)a[j] * P[i] - (BigInteger)a[i] * P[j]; // (b_j-b_i) P_i P_j
                            if (diff != 0) equal = false;
                            if (!(diff * H[i] < (BigInteger)P[i] * P[j])) ok = false;
                        }
                    if (ok && !equal) count++;
                }
        }
        return count;
    }

    public static List<double[]> Pieces(int[] p, double R, double yMin, double yMax)
    {
        var br = new List<double> { yMin, yMax };
        for (int i = 0; i < 3; i++)
        {
            double L = Math.Log(p[i]);
            for (int k = 1; k * L <= yMax; k++) if (k * L > yMin) br.Add(k * L);
            for (int k = 1; k * L / R <= yMax; k++) if (k * L / R > yMin) br.Add(k * L / R);
        }
        br.Sort();
        var list = new List<double[]>();
        for (int i = 0; i + 1 < br.Count; i++) if (br[i + 1] - br[i] > 1e-9) list.Add(new double[] { br[i], br[i + 1] });
        return list;
    }

    public static string Check(int[] p, double R, double yMax)
    {
        int pieces = 0, bad = 0, total = 0;
        foreach (var iv in Pieces(p, R, 1.0, yMax))
        {
            double Y = 0.5 * (iv[0] + iv[1]);
            var n = new int[3]; var m = new int[3];
            for (int i = 0; i < 3; i++) { n[i] = (int)Math.Floor(Y / Math.Log(p[i])); m[i] = (int)Math.Floor(R * Y / Math.Log(p[i])); }
            int b = Brute(p, n, m), s = Solve(p, n, m).Count;
            pieces++; total += b; if (b != s) bad++;
        }
        return string.Format("brute-force check, bases {0},{1},{2}, R={3}, Y<={4}: pieces {5}, configurations {6}, mismatches {7}", p[0], p[1], p[2], R, yMax, pieces, total, bad);
    }

    public static string Run(int[] p, double R, double yMax, int blocks)
    {
        var sb = new StringBuilder();
        sb.AppendFormat("bases {0},{1},{2}  R={3}\n", p[0], p[1], p[2], R);
        sb.Append("  Y range        pieces   share of Y with a configuration   mean count   mean expected   capped\n");
        var hist = new int[10]; int hits = 0;
        for (int blk = 0; blk < blocks; blk++)
        {
            double a = Math.Max(2.0, blk * yMax / blocks), b = (blk + 1) * yMax / blocks;
            double len = 0, good = 0, cnt = 0, exp = 0; int np = 0, capped = 0;
            foreach (var iv in Pieces(p, R, a, b))
            {
                double Y = 0.5 * (iv[0] + iv[1]), w = iv[1] - iv[0];
                var n = new int[3]; var m = new int[3];
                for (int i = 0; i < 3; i++) { n[i] = (int)Math.Floor(Y / Math.Log(p[i])); m[i] = (int)Math.Floor(R * Y / Math.Log(p[i])); }
                var s = Solve(p, n, m);
                np++; len += w; if (s.Count > 0) good += w; cnt += w * s.Count; exp += w * s.Expected; if (s.Capped) capped++;
                foreach (var q in s.Positions) { hist[Math.Min(9, (int)(q * 10))]++; hits++; }
            }
            sb.AppendFormat("  {0,6:F0}-{1,-6:F0}  {2,6}   {3,10:F3}                       {4,8:F3}   {5,12:F3}   {6,5}\n", a, b, np, good / len, cnt / len, exp / len, capped);
        }
        sb.AppendFormat("  positions of beta_0 mod 1 in tenths ({0} configurations): {1}\n", hits, string.Join(" ", hist));
        return sb.ToString();
    }
}
