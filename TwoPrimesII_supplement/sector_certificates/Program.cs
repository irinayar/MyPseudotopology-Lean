// Independent exact verifier of the lattice certificates for the partial frequency sets,
// the weighted-top certificate and the resonance numbers. Data are read from JSON files;
// only the matrices and the choice of digits are used, every other number is recomputed.
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Text.Json;

readonly struct Q
{
    public readonly BigInteger N, D;
    public Q(BigInteger n, BigInteger d)
    {
        if (d.Sign < 0) { n = -n; d = -d; }
        var g = BigInteger.GreatestCommonDivisor(n, d);
        if (g > 1) { n /= g; d /= g; }
        N = n; D = d;
    }
    public static implicit operator Q(BigInteger n) => new Q(n, 1);
    public static implicit operator Q(int n) => new Q(n, 1);
    public static Q operator +(Q a, Q b) => new Q(a.N * b.D + b.N * a.D, a.D * b.D);
    public static Q operator -(Q a, Q b) => new Q(a.N * b.D - b.N * a.D, a.D * b.D);
    public static Q operator *(Q a, Q b) => new Q(a.N * b.N, a.D * b.D);
    public static Q operator /(Q a, Q b) => new Q(a.N * b.D, a.D * b.N);
    public static bool operator <=(Q a, Q b) => a.N * b.D <= b.N * a.D;
    public static bool operator >=(Q a, Q b) => a.N * b.D >= b.N * a.D;
    public double Log10 => N.IsZero ? double.NegativeInfinity : BigInteger.Log10(BigInteger.Abs(N)) - BigInteger.Log10(D);
    public string Sci
    {
        get
        {
            if (N.IsZero) return "0";
            double l = Log10; int e = (int)Math.Floor(l);
            return $"{Math.Pow(10, l - e):F6}e{e}";
        }
    }
}

static class P
{
    static BigInteger Pow(int b, int e) => BigInteger.Pow(b, e);
    static BigInteger Len(int prime, int j, BigInteger D) => 2 * (Pow(prime, 2 * j - 1) / D) + 1;
    static void Check(bool ok, string what) { if (!ok) throw new Exception("CHECK FAILED: " + what); }
    static BigInteger Int(JsonElement e) => BigInteger.Parse(e.ValueKind == JsonValueKind.String ? e.GetString()! : e.GetRawText());

    static bool Nonsingular(List<BigInteger[]> rows, long mod)
    {
        int n = rows.Count;
        var a = rows.Select(r => r.Select(x => (long)(((x % mod) + mod) % mod)).ToArray()).ToArray();
        for (int c = 0; c < n; c++)
        {
            int piv = -1;
            for (int r = c; r < n; r++) if (a[r][c] != 0) { piv = r; break; }
            if (piv < 0) return false;
            (a[c], a[piv]) = (a[piv], a[c]);
            long inv = (long)BigInteger.ModPow(a[c][c], mod - 2, mod);
            for (int r = c + 1; r < n; r++)
            {
                if (a[r][c] == 0) continue;
                long f = a[r][c] * inv % mod;
                for (int k = c; k < n; k++) a[r][k] = (a[r][k] - f * a[c][k]) % mod;
                for (int k = c; k < n; k++) if (a[r][k] < 0) a[r][k] += mod;
            }
        }
        return true;
    }

    // column sums r_j after checking all congruences and nonsingularity
    static BigInteger[] ColumnSums(List<BigInteger[]> rows, BigInteger[] w, BigInteger M)
    {
        int h = w.Length;
        Check(rows.Count == h && rows.All(r => r.Length == h), "square matrix");
        foreach (var r in rows)
        {
            BigInteger s = 0;
            for (int j = 0; j < h; j++) s += r[j] * w[j];
            Check(s % M == 0, "row congruence");
        }
        Check(Nonsingular(rows, 2147483647L) || Nonsingular(rows, 65537), "nonsingular");
        var c = new BigInteger[h];
        for (int j = 0; j < h; j++) foreach (var r in rows) c[j] += BigInteger.Abs(r[j]);
        return c;
    }

    static (Q U, Q L) UL(BigInteger[] r, BigInteger[] N)
    {
        BigInteger un = 1, ln = 1, d = 1;
        for (int j = 0; j < r.Length; j++)
        {
            un *= N[j] + r[j] - 1;
            ln *= BigInteger.Max(0, N[j] - r[j] + 1);
            d *= N[j];
        }
        return (new Q(un, d), new Q(ln, d));
    }

    static List<BigInteger[]> Matrix(JsonElement m) => m.EnumerateArray().Select(r => r.EnumerateArray().Select(Int).ToArray()).ToList();

    static BigInteger Isqrt(BigInteger n)
    {
        if (n < 2) return n;
        var x = BigInteger.One << (int)((n.GetBitLength() + 1) / 2);
        while (true) { var y = (x + n / x) >> 1; if (y >= x) return x; x = y; }
    }
    static Q SqrtUp(Q a)
    {
        BigInteger scale = BigInteger.One << 400;
        var v = Isqrt(a.N * scale * scale / a.D) + 2;
        var s = new Q(v, scale);
        Check(s * s >= a, "square root enclosure");
        return s;
    }

    static void Heights(BigInteger D, int p, int q, int s, int t, out BigInteger u, out BigInteger v)
    {
        u = Pow(q, s * s); v = Pow(p, t * t);
        Check(v >= 20 * D * u, "v >= 20Du");
        Check(D * D * v < Pow(q, (s + 1) * (s + 1)) && D * D * v < Pow(p, (t + 1) * (t + 1)), "next level");
    }
    static double Window(BigInteger D, BigInteger v) => BigInteger.Log(D * v) / Math.Pow(BigInteger.Log(D), 2);

    static int Inactive(int prime, BigInteger D) { int a = 0; while (Pow(prime, 2 * a + 1) < D) a++; return a; }

    static void Main(string[] args)
    {
        string dir = args[0];
        var basis = JsonDocument.Parse(File.ReadAllText(Path.Combine(dir, "basis_certificates.json"))).RootElement.GetProperty("cases").EnumerateArray().ToList();

        // 1. the ten partial certificates
        var cert = new Dictionary<string, (BigInteger D, int s, int t, int digitPrime, int modPrime, int modExp, int[] idx, List<BigInteger[]> rows)>();
        foreach (var c in basis)
        {
            var name = c.GetProperty("name").GetString()!;
            BigInteger D = Int(c.GetProperty("D"));
            int s = (int)Int(c.GetProperty("s")), t = (int)Int(c.GetProperty("t"));
            int dp = (int)Int(c.GetProperty("digit_prime")), mp = (int)Int(c.GetProperty("modulus_prime")), me = (int)Int(c.GetProperty("modulus_exponent"));
            var idx = c.GetProperty("selected_indices").EnumerateArray().Select(x => (int)Int(x)).ToArray();
            var rows = Matrix(c.GetProperty("basis_rows"));
            cert[name] = (D, s, t, dp, mp, me, idx, rows);
        }
        Q Excess(string name, BigInteger D)
        {
            var c = cert[name];
            BigInteger M = Pow(c.modPrime, c.modExp);
            Check(c.digitPrime != c.modPrime, "unit weights");
            Check(c.idx.Distinct().Count() == c.idx.Length && c.idx.All(j => j >= 1 && j <= (c.digitPrime == 2 ? c.t : c.s)), "digits of the lower sets");
            var w = c.idx.Select(j => BigInteger.ModPow(c.digitPrime, (j - 1) * (j - 1), M)).ToArray();
            var N = c.idx.Select(j => Len(c.digitPrime, j, D)).ToArray();
            var r = ColumnSums(c.rows, w, M);
            var (U, L) = UL(r, N);
            return (U - 1) * (1 - L);
        }

        var heights = new (BigInteger D, int s, int t, BigInteger Dmin, string tag, string[] cuts)[]
        {
            (10000, 17, 22, 8193, "D10000", new[]{ "D10000_p_mod_inactive_q", "D10000_p_mod_3pow60" }),
            (1000000, 25, 32, 524289, "D1000000", new[]{ "D1000000_p_mod_inactive_q", "D1000000_p_mod_3pow200" }),
            (100000000, 33, 42, 33554433, "D100000000", new[]{ "D100000000_p_mod_inactive_q", "D100000000_p_mod_3pow300", "D100000000_p_mod_3pow350" }),
        };
        long total = 0;
        foreach (var h in heights)
        {
            Heights(h.D, 2, 3, h.s, h.t, out var u, out var v);
            Heights(h.Dmin, 2, 3, h.s, h.t, out _, out _);
            int ap = Inactive(2, h.D), aq = Inactive(3, h.D);
            Check(ap == Inactive(2, h.Dmin) && aq == Inactive(3, h.Dmin), "inactive levels constant on the interval");
            BigInteger gp = Pow(2, ap * ap), gq = Pow(3, aq * aq);
            var qm = cert[h.tag + "_q_mod_inactive_p"];
            Check(Pow(qm.modPrime, qm.modExp) == gp && qm.digitPrime == 3, "modulus g_p");
            Check(Pow(3, cert[h.tag + "_p_mod_inactive_q"].modExp) == gq, "modulus g_q");
            long regular = (long)(h.D - h.Dmin + 1);
            for (BigInteger x = 1; x <= h.D; x *= 2) if (x >= h.Dmin) regular--;
            for (BigInteger x = 1; x <= h.D; x *= 3) if (x >= h.Dmin) regular--;
            total += regular;
            Q EY = Excess(h.tag + "_q_mod_inactive_p", h.D);
            Q lam = new Q(22, 7 * h.D - 22), lamMin = new Q(22, 7 * h.Dmin - 22);
            Q sg = SqrtUp(EY), om = SqrtUp(1 + EY);
            Q rec = (sg + lam * om) * (sg + lam * om), recMin = (sg + lamMin * om) * (sg + lamMin * om);
            Console.WriteLine($"{h.tag} (s,t)=({h.s},{h.t}) a_p={ap} a_q={aq} g_p=2^{ap * ap} window={Window(h.D, v):F4} windowAtDmin={Window(h.Dmin, v):F4} regular radii in [{h.Dmin},{h.D}]={regular}");
            Console.WriteLine($"   E_Y[g_p] <= {EY.Sci}; band bound at D: {rec.Sci}; on the interval: {recMin.Sci}");
            foreach (var cut in h.cuts)
            {
                var c = cert[cut];
                BigInteger Qm = Pow(3, c.modExp);
                Check(gp * Qm < 2 * u, "disjoint: g_p Q < 2u");
                Q EZ = Excess(cut, h.D);
                Console.WriteLine($"   Q=3^{c.modExp} dim={c.idx.Length} digits {c.idx.Min()}..{c.idx.Max()}: L_Q <= {EZ.Sci}; with band: {(EZ + rec).Sci}; interval: {(EZ + recMin).Sci}");
            }
        }
        Console.WriteLine($"total regular radii in the three intervals: {total}");

        // 2. weighted top digit at D = 10^12
        {
            BigInteger D = BigInteger.Pow(10, 12); int s = 64, t = 81;
            Heights(D, 2, 3, s, t, out var u, out var v);
            var bj = JsonDocument.Parse(File.ReadAllText(Path.Combine(dir, "joint_gmp_float_D1000000000000_s64_t81_h99_l1.json"))).RootElement;
            var wj = JsonDocument.Parse(File.ReadAllText(Path.Combine(dir, "weighted_top_D1000000000000_J333333333333_h100_l1.json"))).RootElement;
            (BigInteger[] w, BigInteger[] N) Digits(JsonElement list)
            {
                var d = list.EnumerateArray().Select(e => (p: (int)Int(e.GetProperty("prime")), j: (int)Int(e.GetProperty("j")))).ToList();
                Check(d.Distinct().Count() == d.Count && d.All(x => (x.p == 2 && x.j <= t) || (x.p == 3 && x.j <= s)), "digits of the lower sets");
                return (d.Select(x => BigInteger.ModPow(x.p, (x.j - 1) * (x.j - 1), u)).ToArray(), d.Select(x => Len(x.p, x.j, D)).ToArray());
            }
            var (w0, N0) = Digits(bj.GetProperty("selected_digits"));
            var r0 = ColumnSums(Matrix(bj.GetProperty("basis")), w0, u);
            var (U0, L0) = UL(r0, N0);
            Q E0 = (U0 - 1) * (1 - L0);
            var (w1, N1) = Digits(wj.GetProperty("lower_selected_digits"));
            var w = w1.Append(v % u).ToArray();
            var r = ColumnSums(Matrix(wj.GetProperty("basis")), w, u);
            var (Us, Ls) = UL(r.Take(N1.Length).ToArray(), N1);
            BigInteger a = r[^1] - 1;
            Q Ej(BigInteger j)
            {
                Q U = Us * (1 + new Q(a, j));
                Q one = 1 - new Q(a, j);
                Q L = one >= 0 ? Ls * one : 0;
                return (U - 1) * (1 - L);
            }
            BigInteger lo = 1, hi = D + 1;
            while (lo < hi) { var m = (lo + hi) / 2; if (m <= D && Ej(m) <= E0) hi = m; else lo = m + 1; }
            BigInteger js = lo;
            BigInteger S1(BigInteger n) => n * (n + 1) / 2;
            BigInteger S2(BigInteger n) => n * (n + 1) * (2 * n + 1) / 6;
            // sum over j = x..y of j^2 E(j)
            Q Range(BigInteger x, BigInteger y)
            {
                Q sum = 0;
                if (x > y) return sum;
                var y1 = BigInteger.Min(y, a);
                if (x <= y1) sum += (Us - 1) * (S2(y1) - S2(x - 1)) + Us * a * (S1(y1) - S1(x - 1));
                var x2 = BigInteger.Max(x, a + 1);
                if (x2 <= y)
                {
                    Q A = (Us - 1) * (1 - Ls), B = a * (Us - Ls), C = Us * Ls * (a * a);
                    sum += A * (S2(y) - S2(x2 - 1)) + B * (S1(y) - S1(x2 - 1)) + C * (y - x2 + 1);
                }
                return sum;
            }
            var before = BigInteger.Min(js - 1, D - 1);
            Q total2 = E0 * S2(before) + Range(js, D - 1);
            Q last = Ej(D) <= E0 ? Ej(D) : E0;
            Q K0 = new Q(D * (2 * D * D + 1), 3);
            Q w_excess = (2 * total2 + (D * D) * last) / K0;
            Q C1 = new Q(4, 3) * (1 + new Q(5, D)) * (1 + w_excess);
            Q Cplain = new Q(4, 3) * (1 + new Q(5, D)) * (1 + E0);
            Console.WriteLine($"D=10^12 (s,t)=(64,81) window={Window(D, v):F4}: lower digits {N0.Length}; E0={E0.N * 1000000000 / E0.D}e-9 ; top-digit lattice dim {w.Length}, first j with E(j)<=E0: {js}");
            Console.WriteLine($"   weighted excess <= {w_excess.N * 1000000000 / w_excess.D}e-9 (floor); C <= {C1.N * 1000000000 / C1.D}e-9 (floor); without top digit C <= {Cplain.N * 1000000000 / Cplain.D}e-9");
        }

        // 3. resonances at the top conductor
        foreach (var (D, s, t, R) in new (BigInteger, int, int, int)[] { (10000, 17, 22, 50), (1000000, 25, 32, 1000), (100000000, 33, 42, 1000) })
        {
            Heights(D, 2, 3, s, t, out var u, out var v);
            int ap = Inactive(2, D);
            BigInteger g = Pow(2, ap * ap);
            BigInteger Y = 1; for (int j = 1; j <= s; j++) Y *= Len(3, j, D);
            Q BY = new Q(2, 3) * new Q(u, Y);
            Q VZ = 0; for (int j = 1; j <= t; j++) { BigInteger J = Pow(2, 2 * j - 1) / D; VZ += new Q(Pow(2, 2 * (j - 1) * (j - 1)) * J * (J + 1), 3); }
            Q VM = new Q(BigInteger.Pow(D, 4) - 1, 5 * (2 * D * D + 1));
            Q Eu = (40 * VZ + 20 * VM * (v * v)) / (g * g * u * u);
            Q low = BY * (1 - Eu);
            BigInteger ginv = 0;
            { BigInteger a0 = g % u, m0 = u, x0 = 0, x1 = 1; while (a0 != 0) { var qt = m0 / a0; (m0, a0) = (a0, m0 - qt * a0); (x0, x1) = (x1, x0 - qt * x1); } ginv = ((x0 % u) + u) % u; }
            Check(g * ginv % u == 1, "inverse");
            var terms = new List<double>(); int count = 0; BigInteger worstLossNum = 0;
            for (int r = -R; r <= R; r++)
            {
                if (r == 0 || r % 3 == 0) continue;
                count++;
                BigInteger b = ((ginv * r) % u + u) % u;
                double lg = 0;
                for (int j = 1; j <= s; j++)
                {
                    BigInteger N = Len(3, j, D);
                    BigInteger m = (Pow(3, (j - 1) * (j - 1)) * b) % u;
                    BigInteger dist = BigInteger.Min(m, u - m);
                    if (dist.IsZero) continue;
                    // |factor| <= min(1, 1/(2 N ||theta||))
                    double f = BigInteger.Log10(u) - BigInteger.Log10(2 * N * dist);
                    lg += 2 * Math.Min(0, f);
                }
                terms.Add(lg);
            }
            double mx = terms.Max();
            double mass = mx + Math.Log10(terms.Sum(x => Math.Pow(10, x - mx)));
            Q lossR = Eu * (R * R);
            Console.WriteLine($"resonances D={D} (s,t)=({s},{t}): B_Y(top)*(1-E_u) >= {low.Sci}; E_u={Eu.Sci}; R={R}: {count} frequencies, p-and-kernel factor >= 1 - {lossR.Sci}; q-factor mass <= 10^{mass:F2}");
        }
    }
}
