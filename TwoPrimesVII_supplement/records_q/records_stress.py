"""Stress test of thm:records of TwoPrimesVII on several irrationals.
For each alpha and each side, compute by exact integer arithmetic (alpha to 100 digits)
the strict running minima ("records") of A*eps(A), eps_+ = ceil(A a)-A a, eps_- = A a-floor(A a),
and compare with A_* and the convergents of the right parity.
Original claim: every record A > A_* is a convergent denominator (odd index above, even index below).
Strengthened claim tested here (proved in VII, Lemma lem:half): every record A >= 2 above, and every record below, is a convergent denominator."""
import sys
from decimal import Decimal, getcontext
getcontext().prec = 140
def log(x): return Decimal(x).ln()
def sqrt(x): return Decimal(x).sqrt()
def floor(x): return x.to_integral_value(rounding='ROUND_FLOOR')
pi = Decimal('3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745028410270193852110555964462294895493038196')
e = Decimal(1).exp()
S = 10**110
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300000

def cf_conv(a_int_scaled, S, count=60):
    # continued fraction of alpha = a/S (S huge): exact for first terms while precision lasts
    from fractions import Fraction
    x = Fraction(a_int_scaled, S)
    qs = []
    pm2, qm2, pm1, qm1 = 0, 1, 1, 0
    cvs = []
    for k in range(count):
        a = x.numerator // x.denominator
        p, q = a * pm1 + pm2, a * qm1 + qm2
        cvs.append((k - 1 + 1, p, q))  # index k (a_0 is k=0)
        pm2, qm2, pm1, qm1 = pm1, qm1, p, q
        fr = x - a
        if fr == 0 or q > 10**40:
            break
        x = 1 / fr
    return cvs

def run(name, alpha):
    a = int(floor(alpha * Decimal(S)))
    cvs = cf_conv(a, S)
    conv = {}
    for k, p, q in cvs:
        if q <= N:
            conv.setdefault(q, set()).add(k % 2)
    out = {}
    for side in ("above", "below"):
        best = None
        Astar = None
        recs = []
        for A in range(1, N + 1):
            r = (A * a) % S  # A*alpha*S mod S  -> fractional part * S
            eps = (S - r) if side == "above" else r
            val = A * eps  # scaled by S
            if best is None or val < best:
                best = val
                recs.append(A)
            if Astar is None and 2 * val <= S:
                Astar = A
        # expected parity: above <-> convergent index k odd; below <-> k even
        par = 1 if side == "above" else 0
        bad = [A for A in recs if A >= 2 and not (A in conv and par in conv[A])]   # strengthened claim: every record A>=2 (above) / every record (below, A=1=q_0 included) is a convergent
        bad1 = [A for A in recs if A == 1 and not (A in conv and par in conv[A])]
        # convergents with right parity <= N that are NOT records beyond A_*
        miss = [q for q, ks in conv.items() if par in ks and (Astar is not None and q > Astar) and q not in recs]
        nonconv_before = [A for A in recs if Astar is not None and A <= Astar and not (A in conv and par in conv[A])]
        out[side] = (Astar, len(recs), bad, miss, nonconv_before)
        print(f"{name:12s} {side:5s} A_*={Astar} #records={len(recs)} violations(record A>=2 not a convergent)={bad} A=1 record not a convergent: {bool(bad1)} "
              f"convergents>A_* that are not records={miss} non-convergent records <=A_*: {len(nonconv_before)}")
    return out

if __name__ == "__main__":
    tests = {
        "log2(3)": log(3) / log(2), "log2(5)": log(5) / log(2), "log2(7)": log(7) / log(2),
        "log2(9)": log(9)/log(2), "log2(11)": log(11)/log(2), "log2(13)": log(13)/log(2),
        "sqrt2": sqrt(2), "sqrt2-1": sqrt(2) - 1, "pi": pi, "e": e, "golden": (1 + sqrt(5)) / 2,
        "ln2": log(2), "pi-3": pi - 3, "1/e": Decimal(1) / e, "sqrt(3)-1": sqrt(3) - 1, "log10(2)": log(2)/log(10),
    }
    for n, v in tests.items():
        run(n, v)
