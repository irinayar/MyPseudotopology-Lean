// Consistency of the search programs with the stored matrices, in exact arithmetic.
// It does not run the search programs. Argument: the folder matrix_search.
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Security.Cryptography;
using System.Text.Json;

static class P
{
    static void Check(bool ok, string what) { if (!ok) throw new Exception("CHECK FAILED: " + what); }
    static BigInteger Int(JsonElement e) => BigInteger.Parse(e.ValueKind == JsonValueKind.String ? e.GetString()! : e.GetRawText());
    static BigInteger[][] Matrix(JsonElement m) => m.EnumerateArray().Select(r => r.EnumerateArray().Select(Int).ToArray()).ToArray();
    static JsonElement Load(string path) => JsonDocument.Parse(File.ReadAllText(path)).RootElement;
    static string Sha(string path) => Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(path))).ToLowerInvariant();

    // Is the integer basis size reduced and does it satisfy the Lovasz condition with delta = 3/4 ?
    static bool Reduced(BigInteger[][] b)
    {
        int n = b.Length;
        var d = new BigInteger[n + 1];
        var lam = new BigInteger[n][];
        d[0] = 1;
        for (int i = 0; i < n; i++)
        {
            lam[i] = new BigInteger[n];
            for (int j = 0; j <= i; j++)
            {
                BigInteger u = 0;
                for (int c = 0; c < b[i].Length; c++) u += b[i][c] * b[j][c];
                for (int k = 0; k < j; k++)
                {
                    var num = d[k + 1] * u - lam[i][k] * lam[j][k];
                    var quo = BigInteger.DivRem(num, d[k], out var rem);
                    Check(rem.IsZero, "exact division");
                    u = quo;
                }
                if (j < i) lam[i][j] = u; else d[i + 1] = u;
            }
            Check(d[i + 1] > 0, "independent rows");
            for (int j = 0; j < i; j++) if (2 * BigInteger.Abs(lam[i][j]) > d[j + 1]) return false;
            if (i > 0)
            {
                var l = lam[i][i - 1];
                if (4 * d[i + 1] * d[i - 1] < 3 * d[i] * d[i] - 4 * l * l) return false;
            }
        }
        return true;
    }

    static BigInteger[][] Scaled(BigInteger[][] basis, BigInteger[] scale) =>
        basis.Select(r => r.Select((x, j) => x * scale[j]).ToArray()).ToArray();

    // The selection and scaling rules of generate_joint_float.py
    static void Joint(string path)
    {
        var c = Load(path);
        BigInteger D = Int(c.GetProperty("D"));
        int s = (int)Int(c.GetProperty("s")), t = (int)Int(c.GetProperty("t")), h = (int)Int(c.GetProperty("h"));
        BigInteger u = BigInteger.Pow(3, s * s);
        var cand = new List<(BigInteger N, int p, int j)>();
        foreach (var (p, top) in new[] { (2, t), (3, s) })
            for (int j = 1; j <= top; j++)
            {
                BigInteger N = 2 * (BigInteger.Pow(p, 2 * j - 1) / D) + 1;
                if (N > 1) cand.Add((N, p, j));
            }
        var sel = cand.OrderByDescending(x => x.N).ThenByDescending(x => x.p).ThenByDescending(x => x.j).Take(h)
                      .OrderBy(x => x.p).ThenBy(x => x.j).ToList();
        var stored = c.GetProperty("selected_digits").EnumerateArray().Select(e => (N: Int(e.GetProperty("N")), p: (int)Int(e.GetProperty("prime")), j: (int)Int(e.GetProperty("j")))).ToList();
        Check(sel.SequenceEqual(stored), "selected digits");
        var w = sel.Select(x => BigInteger.ModPow(x.p, (x.j - 1) * (x.j - 1), u)).ToArray();
        Check(w.SequenceEqual(c.GetProperty("weights").EnumerateArray().Select(Int)), "weights");
        var max = sel.Max(x => x.N);
        var scale = sel.Select(x => (max + x.N - 1) / x.N).ToArray();
        Check(scale.SequenceEqual(c.GetProperty("scales").EnumerateArray().Select(Int)), "scales");
        var B = Matrix(c.GetProperty("basis"));
        Check(Reduced(Scaled(B, scale)), "LLL reduced in the scaling of the program");
        Console.WriteLine($"{Path.GetFileName(path)}: dimension {h}; digits, weights and scales follow the rule of the program; LLL reduced (3/4): yes");
    }

    static int Additions(string childPath, string parentPath)
    {
        var child = Load(childPath);
        Check(child.GetProperty("parent_sha256").GetString() == Sha(parentPath), "parent hash");
        var B = Matrix(Load(parentPath).GetProperty("basis"));
        int n = B.Length, count = 0;
        foreach (var op in child.GetProperty("exact_row_additions").EnumerateArray())
        {
            var a = op.EnumerateArray().Select(x => (int)Int(x)).ToArray();
            Check(a[0] != a[1] && Math.Abs(a[2]) == 1, "unimodular step");
            B[a[0]] = B[a[0]].Select((x, k) => x + a[2] * B[a[1]][k]).ToArray();
            count++;
        }
        var C = Matrix(child.GetProperty("basis"));
        for (int i = 0; i < n; i++) Check(B[i].SequenceEqual(C[i]), "row additions give the stored matrix");
        return count;
    }

    static void Main(string[] args)
    {
        string root = args[0];
        string J = Path.Combine(root, "joint_lattice"), W = Path.Combine(root, "weighted_top");
        string h99 = Path.Combine(J, "joint_gmp_float_D1000000000000_s64_t81_h99.json");
        string h99l = Path.Combine(J, "joint_gmp_float_D1000000000000_s64_t81_h99_l1.json");
        string h124 = Path.Combine(J, "joint_gmp_float_D1000000000000000_s80_t101_h124.json");
        string w100 = Path.Combine(W, "weighted_top_D1000000000000_J333333333333_h100.json");
        string w100l = Path.Combine(W, "weighted_top_D1000000000000_J333333333333_h100_l1.json");

        // 1. the ten small certificates of generate_bases.py
        int cases = 0;
        foreach (var c in Load(Path.Combine(root, "inactive_modulus", "basis_certificates.json")).GetProperty("cases").EnumerateArray())
        {
            BigInteger D = Int(c.GetProperty("D")), Q = Int(c.GetProperty("Q"));
            int p = (int)Int(c.GetProperty("digit_prime"));
            int top = (int)Int(c.GetProperty(p == 2 ? "t" : "s"));
            var idx = c.GetProperty("selected_indices").EnumerateArray().Select(x => (int)Int(x)).ToArray();
            int h = idx.Length;
            Check(idx.SequenceEqual(Enumerable.Range(top - h + 1, h)), "top digits");
            var N = idx.Select(j => 2 * (BigInteger.Pow(p, 2 * j - 1) / D) + 1).ToArray();
            var max = N.Max();
            var scale = N.Select(n => (max + n - 1) / n).ToArray();
            Check(scale.SequenceEqual(c.GetProperty("integer_column_scales").EnumerateArray().Select(Int)), "scales");
            Check(idx.Select(j => BigInteger.ModPow(p, (j - 1) * (j - 1), Q)).SequenceEqual(c.GetProperty("residue_weights").EnumerateArray().Select(Int)), "weights");
            Check(Reduced(Scaled(Matrix(c.GetProperty("basis_rows")), scale)), "LLL reduced: " + c.GetProperty("name").GetString());
            cases++;
        }
        Console.WriteLine($"basis_certificates.json: {cases} cases; digits, weights and scales follow the rule of the program; all LLL reduced (3/4)");

        // 2. the row additions which turn the parent matrices into the stored ones
        Console.WriteLine($"99-digit matrix: {Additions(h99l, h99)} recorded row additions applied to the parent give the stored matrix; parent hash agrees");
        Console.WriteLine($"100-column matrix: {Additions(w100l, w100)} recorded row additions applied to the parent give the stored matrix; parent hash agrees");
        var wl = Load(w100l); var w0 = Load(w100);
        Check(wl.GetProperty("base_sha256").GetString() == Sha(h99l), "base of the refined weighted matrix");
        Check(w0.GetProperty("base_sha256").GetString() == Sha(h99), "base of the unrefined weighted matrix");

        // 3. the unrefined weighted matrix
        {
            var Q = Int(w0.GetProperty("Q"));
            var len = w0.GetProperty("lengths").EnumerateArray().Select(Int).ToArray();
            var max = len.Max();
            var scale = len.Select(n => (max + n - 1) / n).ToArray();
            Check(scale.SequenceEqual(w0.GetProperty("scales").EnumerateArray().Select(Int)), "scales");
            var B = Matrix(w0.GetProperty("basis"));
            var wt = w0.GetProperty("weights").EnumerateArray().Select(Int).ToArray();
            Check(B.All(r => (r.Select((x, k) => x * wt[k]).Aggregate(BigInteger.Zero, (a, b) => a + b) % Q).IsZero), "congruences");
            Check(Reduced(Scaled(B, scale)), "LLL reduced (weighted)");
            Console.WriteLine($"unrefined weighted matrix: dimension {B.Length}; LLL reduced (3/4): yes");
        }

        // 4. the large joint matrices
        Joint(h99);
        Joint(h124);
        Console.WriteLine("ALL CHECKS PASSED");
    }
}
