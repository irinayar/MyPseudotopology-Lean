using System;
using System.Text;

// Prints every figure of the three-base computation. See README.md.
public static class Program
{
    public static void Main()
    {
        var sets = new[] { new[] { 2, 3, 5 }, new[] { 3, 5, 7 }, new[] { 2, 5, 7 } };

        Console.WriteLine("== table: 2 <= Y <= 1200");
        foreach (var p in sets) Console.WriteLine(Endpoint3.Run(p, 1.5, 1200, 1));

        Console.WriteLine("== the same in blocks of Y; the last block is 1000 <= Y <= 1200");
        foreach (var p in sets) Console.WriteLine(Endpoint3.Run(p, 1.5, 1200, 6));

        Console.WriteLine("== comparison with a search through all numerators");
        Console.WriteLine(Endpoint3.Check(new[] { 2, 3, 5 }, 1.5, 12.5));
        Console.WriteLine(Endpoint3.Check(new[] { 3, 5, 7 }, 1.5, 13));
        Console.WriteLine(Endpoint3.Check(new[] { 2, 3, 7 }, 1.4, 10));
        Console.WriteLine();

        Console.WriteLine("== first pieces with a solution, bases 2,3,5");
        Console.Write(Example.Find(new[] { 2, 3, 5 }, 2, 40, 8));
    }
}
