"""(1) Exact values of the multiplier counterexample (D = 100, u = 3^12, I = [-7972, 7972]).
(2) Exact lower bound for Gamma_D at one constructed height of the pair {2, 11}, with one lattice vector in
place of the first minimum.  Standard library only.   Usage: python -I two_certificates.py"""
import math, sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

sys.set_int_max_str_digits(0)

# (1)
D, u, J = 100, 3 ** 12, 7972
l = 2 * J + 1
w = {m: (D - abs(m)) ** 2 for m in range(-D + 1, D)}
K0 = sum(w.values())
assert D + l <= u
# number of pairs (i, i') of I with i - i' = -m modulo u is l - |m|
coupled = F(u, l * l) * sum(w[m] * (l - abs(m)) for m in w) / K0
formula = F(u, l) * (1 - F(D * (D * D - 1), 2 * l * (2 * D * D + 1)))
mean_bound = 1 + F(3 * D, 2 * D * D + 1) * (F(u, l) - 1)
print("coupled value", coupled, "=", float(coupled), "| closed form agrees:", coupled == formula)
print("bound for the mean over an independent unit", mean_bound, "=", float(mean_bound))

# (2)
getcontext().prec = 120
D = 26881171418161354484126255515800135873611119
e100 = Decimal(100).exp()
print("D = ceil(e^100):", Decimal(D - 1) < e100 < Decimal(D))
u, v = 11 ** 10000, 2 ** 34596                  # level 101 of 11, level 187 of 2
low = D * max(u, v)
high_num = min(2 ** 34969, 11 ** 10201)         # divided by D


def root5_ceil(n):
    x = 1 << (n.bit_length() // 5 + 1)
    while True:
        y = (4 * x + n // x ** 4) // 5
        if y >= x:
            break
        x = y
    while x ** 5 > n:
        x -= 1
    while x ** 5 < n:
        x += 1
    return x


# X = ceil((low^4 * high)^(1/5)) with high = high_num / D, i.e. the least X with X^5 D >= low^4 high_num
N = low ** 4 * high_num
X = root5_ceil(-(-N // D))
assert X ** 5 * D >= N and (X - 1) ** 5 * D < N


def hull(p, top_level):
    total = 0
    for n in range(1, top_level):
        total += (p ** (2 * n - 1) // D) * p ** ((n - 1) ** 2)
    return total


UA, UB = hull(11, 101), hull(2, 187)
JA = min(11 ** 201 // D, (X + UA) // u)
JB = min(2 ** 373 // D, (X + UB) // v)
print("admissible:", low <= X, X * D < high_num, "| both top ranges at least D:", JA >= D, JB >= D)
W = 2 * (UA + UB)
a, b = u * (JA + 1), v * (JB + 1)
P, Q = min(a, b), max(a, b)
pos = lambda z: z if z > 0 else 0
A0 = F(4 * P * W - pos(W - Q + P) ** 2 + pos(W - P - Q) ** 2, u * v)
h, hh = sorted((UA, UB))
H0 = F(3 * hh - h, 6 * hh * hh)
C0 = F(2 * X * (3 * Q - P), 3 * Q * Q)
C_low, C_high = C0 - F(2 * X * W, Q * Q), C0
A_eff_high = C_high * (JA + 1) * (JB + 1) / (2 * X * H0)
m = 8057304185093168797446471875755262502976458775
n = 2507906556890199509233030291601785283693578851
gauge = max(F(m, JA + 1), F(n, JB + 1), F(abs(m * u - n * v), W))
scale = 10 ** 40
sqrt_low = F(math.isqrt(A0.numerator * scale * scale // A0.denominator), scale)
assert sqrt_low ** 2 <= A0
gamma_low = C_low * (1 + (2 * sqrt_low + 1 + 2 / gauge) / A_eff_high)
quoted = F(5172003920613075469043653801, 3835082975000000000000000000)


def show(name, q):
    print(name, Decimal(q.numerator) / Decimal(q.denominator) if q.denominator.bit_length() < 4000
          else float(q))


getcontext().prec = 30
print("gauge of the vector  %.15g" % float(gauge), "(an upper bound for the first minimum)")
print("A0 %.12g | A_eff %.12g | log A_eff %.10g | gauge * A_eff %.8g" %
      (float(A0), float(A_eff_high), math.log(float(A_eff_high)), float(gauge * A_eff_high)))
print("C_cont between %.15f and %.15f" % (float(C_low), float(C_high)))
print("lower bound for Gamma_D %.20f" % float(gamma_low))
print("exceeds the quoted rational:", gamma_low > quoted, "| exceeds 1.3486:", gamma_low > F(13486, 10000),
      "| below 1.35:", gamma_low < F(135, 100))
