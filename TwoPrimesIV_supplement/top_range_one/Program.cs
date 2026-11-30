// Exact collision energy of the one-sided balls A = {0<=k<=X : P_3(k) < 1/D}, B = {0<=k<=X : P_2(k) < 1/D},
// found by testing every k against the definition; E = sum_h r_A(h) r_B(h) with r the numbers of ordered differences.
// Usage: ballenergy D X [X ...]
using System;
using System.Collections.Generic;

long D = long.Parse(args[0]);
for (int a = 1; a < args.Length; a++)
{
    long X = long.Parse(args[a]);
    var A = Ball(3, D, X); var B = Ball(2, D, X);
    long hA = A[^1], hB = B[^1], h = Math.Min(hA, hB);
    var rA = Diff(A, h); var rB = Diff(B, h);
    System.Numerics.BigInteger E = 0;
    for (long i = 0; i < rA.Length; i++) if (rA[i] != 0 && rB[i] != 0) E += (i == 0 ? 1 : 2) * (System.Numerics.BigInteger)rA[i] * rB[i];
    double nA = A.Count, nB = B.Count;
    double C = (2.0 * X + 1) * (double)E / (nA * nA * nB * nB), lambda = nA * nB / (2.0 * X + 1);
    Console.WriteLine($"D={D} X={X} |A|={A.Count} max A={hA} |B|={B.Count} max B={hB} E={E} lambda={lambda:F1} 1/lambda={1 / lambda:F4} C={C:F4}");
}

static List<long> Ball(long p, long D, long X)
{
    var moduli = new List<long>(); long prev = 1; var q = new System.Numerics.BigInteger(p);
    for (int n = 1; ; n++)
    {
        var qn = System.Numerics.BigInteger.Pow(p, n * n);
        moduli.Add((long)qn);
        if (qn > D * (System.Numerics.BigInteger)X) break;   // above this level k/q < 1/D automatically
    }
    var res = new List<long>();
    for (long k = 0; k <= X; k++)
    {
        bool ok = true;
        foreach (var m in moduli)
        {
            long t = k % m; long d = Math.Min(t, m - t);
            if ((Int128)d * D >= m) { ok = false; break; }
        }
        if (ok) res.Add(k);
    }
    return res;
}

static long[] Diff(List<long> S, long h)
{
    var r = new long[h + 1];
    for (int i = 0; i < S.Count; i++)
        for (int j = i; j < S.Count; j++)
        {
            long d = S[j] - S[i];
            if (d > h) break;
            r[d]++;
        }
    return r;
}
