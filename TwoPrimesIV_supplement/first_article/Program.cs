using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;

class P
{
    static BigInteger J(int l, int n, BigInteger d) => BigInteger.Pow(l, 2 * n - 1) / d;

    // T_N = { sum_{n<=N} l^{(n-1)^2} j_n : |j_n| <= J_n }
    static List<long> T(int l, int top, long d)
    {
        var set = new List<long> { 0 };
        for (int n = 1; n <= top; n++)
        {
            long w = (long)BigInteger.Pow(l, (n - 1) * (n - 1));
            long j = (long)J(l, n, d);
            set = set.SelectMany(t => Enumerable.Range((int)-j, (int)(2 * j + 1)).Select(i => t + w * i)).ToList();
        }
        return set;
    }

    static Dictionary<long, long> Diff(List<long> a)
    {
        var r = new Dictionary<long, long>();
        foreach (var x in a)
            foreach (var y in a)
            {
                r.TryGetValue(x - y, out long c);
                r[x - y] = c + 1;
            }
        return r;
    }

    static long Energy(Dictionary<long, long> a, Dictionary<long, long> b)
    {
        long e = 0;
        foreach (var kv in a)
            if (b.TryGetValue(kv.Key, out long c)) e += kv.Value * c;
        return e;
    }

    static void Ratios(long d, int N, int M)
    {
        var A = T(2, N, d); var B = T(3, M, d);
        var Y = T(2, N - 1, d); var Z = T(3, M - 1, d);
        long u = (long)BigInteger.Pow(2, (N - 1) * (N - 1));
        long v = (long)BigInteger.Pow(3, (M - 1) * (M - 1));
        long ja = (long)J(2, N, d), jb = (long)J(3, M, d);
        if (A.Count != A.Distinct().Count() || A.Count != Y.Count * (2 * ja + 1)) throw new Exception("digits A");
        if (B.Count != B.Distinct().Count() || B.Count != Z.Count * (2 * jb + 1)) throw new Exception("digits B");
        long E = Energy(Diff(A), Diff(B));
        long c0 = Energy(Diff(Y), Diff(Z));
        long w0 = (2 * ja + 1) * (2 * jb + 1);
        long origin = w0 * c0;
        long W = Y.Max() * 2 + Z.Max() * 2;
        BigInteger sum = 0; long hull = 0;
        for (long m = -2 * ja; m <= 2 * ja; m++)
            for (long n = -2 * jb; n <= 2 * jb; n++)
                if (Math.Abs(m * u - n * v) <= W)
                {
                    sum += (2 * ja + 1 - Math.Abs(m)) * (2 * jb + 1 - Math.Abs(n));
                    hull++;
                }
        double per = Math.Pow((double)Y.Count * Z.Count, 2) / (2 * W + 1);
        double eq = per * (double)sum;
        Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
            "D={0} ({1},{2}) |A|={3} |B|={4} W={5} v/2={6} hull={7} E={8} origin={9} share={10:F4}% E/Eq={11:F5} offorigin/Eq={12:F5} offorigin/offEq={13:F5}",
            d, N, M, A.Count, B.Count, W, v / 2.0, hull, E, origin, 100.0 * origin / E, E / eq,
            (E - origin) / eq, (E - origin) / (eq - per * w0)));
    }

    static void Large()
    {
        int p = 2, q = 13, N = 360, M = 187;
        BigInteger D = BigInteger.Parse("547913827473197943798655644509661401435107249699612745874973254291260277773069");
        BigInteger u = BigInteger.Pow(p, (N - 1) * (N - 1)), v = BigInteger.Pow(q, (M - 1) * (M - 1));
        BigInteger s = BigInteger.Min(u, v), big = BigInteger.Max(u, v);
        BigInteger tu = BigInteger.Pow(p, N * N), tv = BigInteger.Pow(q, M * M);
        BigInteger T = BigInteger.Min(tu, tv);
        BigInteger root = Sqrt(big * T);
        BigInteger k = root / s, X = k * s - 1;
        bool regular = !IsPower(D, p) && !IsPower(D, q);
        BigInteger U = 0;
        for (int n = 1; n < M; n++) U += BigInteger.Pow(q, (n - 1) * (n - 1)) * J(q, n, D);
        BigInteger Jn = J(q, M, D);
        BigInteger Jp = BigInteger.Min(Jn, (X + U) / s);
        Console.WriteLine("s is the q-step: " + (s == v) + "; regular: " + regular);
        Console.WriteLine("D*u<=X: " + (D * u <= X) + "  D*v<=X: " + (D * v <= X) + "  D*X<p^(N^2): " + (D * X < tu) + "  D*X<q^(M^2): " + (D * X < tv));
        Console.WriteLine("U>=1: " + (U >= 1) + "  2U<s: " + (2 * U < s) + "  k<=J_M: " + (k <= Jn));
        Console.WriteLine("J'=k: " + (Jp == k) + "  floor(X/s)=k-1: " + (X / s == k - 1));
        double lnD = BigInteger.Log(D), lnX = BigInteger.Log(X);
        double a = Math.Log(p), b = Math.Log(q);
        double AS = 1 / Math.Sqrt(a) + 1 / Math.Sqrt(b), c = (1 / a + 1 / b) / 4;
        double xS = Math.Pow((AS + Math.Sqrt(AS * AS - 4 * c)) / 2, 2);
        Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
            "lnD={0:F4} xS={1:F6} lnX/ln^2D={2:F5} margins {3:F2} {4:F2}  lnk={5:F2}  bits k={6}",
            lnD, xS, lnX / (lnD * lnD), lnX - (xS + 0.01) * lnD * lnD, (xS + 0.5) * lnD * lnD - lnX,
            BigInteger.Log(k), (long)Math.Ceiling(BigInteger.Log(k, 2))));
        Console.WriteLine("digits of k=" + k.ToString().Length + ", of s=" + s.ToString().Length);
    }

    static bool IsPower(BigInteger d, int l)
    {
        while (d % l == 0) d /= l;
        return d == 1;
    }

    static BigInteger Sqrt(BigInteger n)
    {
        BigInteger x = BigInteger.One << (int)(n.GetBitLength() / 2 + 1);
        while (true)
        {
            BigInteger y = (x + n / x) >> 1;
            if (y >= x) break;
            x = y;
        }
        if (x * x > n || (x + 1) * (x + 1) <= n) throw new Exception("sqrt");
        return x;
    }

    static void Main()
    {
        Ratios(20, 4, 3);
        foreach (long d in new long[] { 20, 26, 30, 40 }) Ratios(d, 5, 4);
        Large();
    }
}
