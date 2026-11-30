// Independent check of one target: count all k with |k| <= X, P_3(k) < 1/D and P_2(k - t) < 1/D.
// The k with P_3(k) < 1/D are generated as digit sums (weights 3^((n-1)^2), |j| <= floor(3^(2n-1)/D)),
// and every one is then tested against the definition for both primes.
// Usage: nowitness D X t [t ...]
using System;
using System.Collections.Generic;
using System.Numerics;

long D = long.Parse(args[0]), X = long.Parse(args[1]);
var ball = new List<long> { 0 };
long hull = 0;
for (int n = 1; ; n++)
{
    var w = BigInteger.Pow(3, (n - 1) * (n - 1));
    if (w - hull > X) break;                       // no element with a non-zero digit here lies in [-X, X]
    long J = (long)(BigInteger.Pow(3, 2 * n - 1) / D);
    if (J == 0) continue;
    long weight = (long)w;
    var next = new List<long>();
    long top = Math.Min(J, (X + hull) / weight + 1);
    foreach (var x in ball)
        for (long j = -top; j <= top; j++)
            next.Add(x + j * weight);
    ball = next;
    hull += J * weight;
}
ball.RemoveAll(k => Math.Abs(k) > X);
long failed = 0;
foreach (var k in ball) if (!Near(3, k, D)) failed++;
Console.WriteLine($"D={D} X={X}: {ball.Count} k with |k| <= X from the digit sums, failing the definition: {failed}");
for (int a = 2; a < args.Length; a++)
{
    long t = long.Parse(args[a]), count = 0;
    foreach (var k in ball) if (Near(2, k - t, D)) count++;
    Console.WriteLine($"t={t}: witnesses={count}");
}

static bool Near(long p, long k, long D)
{
    var a = BigInteger.Abs(k);
    for (int n = 1; ; n++)
    {
        var q = BigInteger.Pow(p, n * n);
        var r = a % q;
        var d = BigInteger.Min(r, q - r);
        if (d * D >= q) return false;
        if (q > D * a) return true;                 // all higher levels are then below 1/D
    }
}
