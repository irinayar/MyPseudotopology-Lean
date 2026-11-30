using System;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Text.Json;

// Sum of alpha_j = (r_j - 1)/N_j for the published 124-dimensional matrix, from the data file alone.
class P
{
    static void Main(string[] args)
    {
        using var doc = JsonDocument.Parse(File.ReadAllText(args[0]));
        var root = doc.RootElement;
        BigInteger D = BigInteger.Parse(root.GetProperty("D").GetRawText());
        int s = root.GetProperty("s").GetInt32(), t = root.GetProperty("t").GetInt32();
        var digits = root.GetProperty("selected_digits").EnumerateArray().ToArray();
        var rows = root.GetProperty("basis").EnumerateArray()
            .Select(r => r.EnumerateArray().Select(x => BigInteger.Parse(x.GetRawText())).ToArray()).ToArray();
        int h = digits.Length;
        BigInteger u = BigInteger.Pow(3, s * s);
        var w = new BigInteger[h];
        var N = new BigInteger[h];
        bool anyP = false;
        for (int j = 0; j < h; j++)
        {
            int l = digits[j].GetProperty("prime").GetInt32(), k = digits[j].GetProperty("j").GetInt32();
            w[j] = BigInteger.Pow(l, (k - 1) * (k - 1));
            N[j] = 2 * (BigInteger.Pow(l, 2 * k - 1) / D) + 1;
            if (N[j] != BigInteger.Parse(digits[j].GetProperty("N").GetRawText())) throw new Exception("N differs");
            if (k > (l == 3 ? s : t)) throw new Exception("digit above the lower set");
            if (l == 2) anyP = true;
        }
        int congruent = rows.Count(r => Enumerable.Range(0, h).Aggregate(BigInteger.Zero, (a, j) => a + r[j] * w[j]) % u == 0);
        BigInteger num = 0, den = 1;
        for (int j = 0; j < h; j++)
        {
            BigInteger r = rows.Aggregate(BigInteger.Zero, (a, row) => a + BigInteger.Abs(row[j]));
            num = num * N[j] + (r - 1) * den;
            den *= N[j];
            BigInteger g = BigInteger.GreatestCommonDivisor(num, den);
            num /= g; den /= g;
        }
        Console.WriteLine($"h={h} rows={rows.Length} s={s} t={t} congruences={congruent} digit of 2 present={anyP}");
        Console.WriteLine($"20*sum <= 11 : {20 * num <= 11 * den}");
        Console.WriteLine($"sum alpha ~ {(double)(num * 1000000000000 / den) / 1e12:F12}");
    }
}
