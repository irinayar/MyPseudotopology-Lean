using System;
using System.Numerics;
using System.Text;

public static class Example
{
    // first pieces beyond yStart with a configuration; prints a_i, P_i, exponents and M
    public static string Find(int[] p, double yStart, double yMax, int howMany)
    {
        var sb = new StringBuilder(); int found = 0;
        foreach (var iv in Endpoint3.Pieces(p, 1.5, yStart, yMax))
        {
            double Y = 0.5 * (iv[0] + iv[1]);
            var n = new int[3]; var m = new int[3];
            for (int i = 0; i < 3; i++) { n[i] = (int)Math.Floor(Y / Math.Log(p[i])); m[i] = (int)Math.Floor(1.5 * Y / Math.Log(p[i])); }
            var s = Endpoint3.Solve(p, n, m);
            if (s.Count == 0) continue;
            sb.AppendFormat("Y in ({0:F4}, {1:F4})  n={2},{3},{4}  m={5},{6},{7}  count={8}  beta0={9}\n",
                iv[0], iv[1], n[0], n[1], n[2], m[0], m[1], m[2], s.Count, string.Join(" ", s.Positions));
            var P = new BigInteger[3]; for (int i = 0; i < 3; i++) P[i] = BigInteger.Pow(p[i], n[i]);
            if (P[0] < 3000000)
            {
                var H = new BigInteger[3]; for (int i = 0; i < 3; i++) H[i] = BigInteger.Pow(p[i], m[i] + 1);
                for (long a0 = 0; a0 < (long)P[0]; a0++)
                    for (int d1 = -2; d1 <= 2; d1++)
                        for (int d2 = -2; d2 <= 2; d2++)
                        {
                            var a = new BigInteger[] { a0, a0 * P[1] / P[0] + d1, a0 * P[2] / P[0] + d2 };
                            bool ok = true, eq = true;
                            for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++)
                            {
                                if (i == j) continue;
                                BigInteger diff = a[j] * P[i] - a[i] * P[j];
                                if (diff != 0) eq = false;
                                if (!(diff * H[i] < P[i] * P[j])) ok = false;
                            }
                            if (ok && !eq)
                                sb.AppendFormat("   a={0},{1},{2}  P={3},{4},{5}  M={6},{7},{8}\n", a[0], a[1], a[2], P[0], P[1], P[2],
                                    a[1] * P[2] - a[2] * P[1], a[2] * P[0] - a[0] * P[2], a[0] * P[1] - a[1] * P[0]);
                        }
            }
            if (++found >= howMany) break;
        }
        return sb.ToString();
    }
}
