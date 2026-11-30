# TwoPrimes II: sector, resonance and weighted-top certificates

This directory supplies data and a .NET 9 verifier for the certificate table after Theorem `thm:band`, the resonance table after Proposition `prop:resonance`, and the trial at D = 10^12 in Section `sec:basis` of TwoPrimes II.

## Reproduce

From this directory, with .NET SDK 9 installed:

```sh
dotnet build -c Release
dotnet run -c Release --no-build -- certs
```

The three JSON files are preserved byte for byte. Program.cs reconstructs digit weights and lengths and checks matrix row congruences and nonsingularity modulo a prime; the box theorem requires nonsingularity, not equality of the determinant with the modulus. It recomputes the rational energy envelopes, interval/radius counts, and weighted-top trial. The resonance table needs no data file. The displayed resonance contribution bounds are the bounds of this verifier; they are sharper than the earlier discovery-run bounds. The programs which found the matrices are in `../matrix_search`. The old PENDING status inside the weighted-top JSON records its discovery-time status, not the outcome of the verifier.

## Numerical display and verification scope

The supplied output.txt is the original program output. The rational arithmetic in the verifier is exact, but scientific-notation mantissas and window/logarithmic values are rounded for display. Values explicitly marked "(floor)" are truncations of a computed rational bound, NOT outward-rounded upper bounds. For a certified upper number add one unit in the last displayed place to a floor, or use directed rounding on the exact rational; do not interpret a nearest-rounded mantissa as a rigorous inequality.

An additional independent integer/rational replay checked all ten partial matrices and both high-dimensional matrices modulo 65537, their row congruences, the exact partial rational excess values, all three interval counts (total 66,923,085 regular reciprocal radii), and the weighted-top crossing j = 409,322,015. In the weighted trial the rigorous upper displays at 10^-9 precision are E0 <= 1.334191625, weighted excess <= 1.308942200, C <= 3.078589600 and unweighted C <= 3.112255499. In particular C < 3.079. For the resonance envelope, a separate fixed-point integer calculation with outward rounding verifies the three upper exponents -145.05, -316.58, -557.45 as printed. For upper bounds on the loss factor use 6.591451e-3, 1.595489e-22, 2.609898e-57, respectively. For the three lower bounds on B_Y(top)(1-E_u) use 4.652321e55, 2.001404e125, 5.941779e222. The original .NET verifier was executed by its author; the independent replay did not rebuild it.

These are finite certificates for the specified partial frequency sets and the specified weighted trial. They do not give a bound for the entire high-conductor sum, an all-scale theorem, or formal verification. No claim of a C <= 2.3 certificate is made.

## File identities (SHA-256)

- certs/basis_certificates.json (66088 bytes): `a913bf57c01a331a1bf7f48f113cade04ff9948fb0aae6f7b96209d24914a7a4`
- certs/joint_gmp_float_D1000000000000_s64_t81_h99_l1.json (425768 bytes): `2816d8e7c517815f24b51fac1d802c03557170ca09a19ff870316e6052ab18cf`
- certs/weighted_top_D1000000000000_J333333333333_h100_l1.json (472581 bytes): `633addd82fd675873b1aa57b096620345f67567d1677c87d27bc2b563e687a76`
- Program.cs (15284 bytes): `b714f95b3c4e0b34575be837b89055d898f356fbe6a04fe46fd54ea22b6c6f68`
- verify_hc.csproj (193 bytes): `965670f322bdad934ff9f75b79cb2fc7f7a802b3e0762033f7e07885652ad333`
- output.txt (2178 bytes): `274f50764b8e4c92f4680603b7cbeade3bee9be1cc08e7fa360b05ebc1fefc10`
