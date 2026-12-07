"""2^L - 3^A and Collatz cycles (TwoPrimesVI question; note for the Collatz work).

A nontrivial cycle of the map n -> (3n+1)/2^v on odd numbers with A odd elements n_1..n_A (smallest m) and L halvings in all satisfies
prod (3 + 1/n_i) = 2^L, so the offset delta = L ln2 - A ln3 = sum ln(1 + 1/(3 n_i)) lies in (0, A/(3m)].
Hence 2^L > 3^A and delta(A) := min over L of the positive offsets = ceil(A log2 3) ln 2 - A ln 3 must be <= A/(3m).
With m > M0 (all n <= M0 known to reach 1), a cycle needs delta(A) <= A/(3 M0). The best upper approximations L/A of log2(3) from above
(semiconvergents) are the only A where delta(A) reaches a new minimum; this program lists them with 150 digits and finds the least A with
delta(A) <= A/(3 M0) for several M0. Finite computation, standard library only."""
from decimal import Decimal as D, getcontext

getcontext().prec = 150
LN2, LN3 = D(2).ln(), D(3).ln()
x = LN3 / LN2

# continued fraction of x
a, y = [], x
for _ in range(60):
    q = int(y)
    a.append(q)
    y = 1 / (y - q)

# convergents h/k; approximations from above are the odd-indexed ones (x = [a0; a1, ...], p1/q1 > x) and their semiconvergents
conv = []
h0, h1, k0, k1 = 0, 1, 1, 0
for q in a:
    h0, h1 = h1, q * h1 + h0
    k0, k1 = k1, q * k1 + k0
    conv.append((h1, k1))
above = []
for i in range(1, len(conv) - 1):
    if i % 2 == 1:  # conv[i] > x
        hp, kp = conv[i - 1]
        hc, kc = conv[i]
        # semiconvergents between conv[i-2] side: (h_{i-1}*j + h_{i-2}) ... use standard: for j=1..a[i+1], (hc*j + hp, kc*j + kp) alternates side; take those above x
    # simpler: collect all fractions (h_i*j + h_{i-1})/(k_i*j + k_{i-1}) and keep those > x
for i in range(1, len(conv)):
    hp, kp = conv[i - 1]
    hc, kc = conv[i]
    for j in range(0, a[i + 1] + 1 if i + 1 < len(a) else 1):
        L, A = hc * j + hp, kc * j + kp
        if A > 0 and D(L) / D(A) > x:
            above.append((A, L))
above = sorted(set(above))
best, records = None, []
for A, L in above:
    d = L * LN2 - A * LN3
    if best is None or d < best:
        best = d
        records.append((A, L, d))
print("partial quotients of log2(3):", a[:30])
print("record small positive offsets delta = L ln2 - A ln3 (A = number of odd steps, L = halvings):")
for A, L, d in records[:40]:
    print("  A = %d, L = %d, delta = %.6e, A*delta = %.6f" % (A, L, d, A * d))
for M0e in (40, 60, 68, 71):
    M0 = D(2) ** M0e
    hit = next(((A, L, d) for A, L, d in records if d <= A / (3 * M0)), None)
    if hit:
        # any A below hit[0] has delta(A) >= delta of the last record before it, check all A up to hit via records is enough
        print("M0 = 2^%d: least A among record offsets with delta <= A/(3 M0): A = %d (L = %d)" % (M0e, hit[0], hit[1]))

# Rigorous lower bound for A: for A in [A_i, A_{i+1}) one has delta(A) >= delta_i, so a cycle needs A >= 3 M0 delta_i there.
print("rigorous lower bounds (every A below is impossible for a cycle all of whose elements exceed M0):")
for M0e in (40, 60, 68, 71):
    M0 = D(2) ** M0e
    lb = None
    for i, (A, L, d) in enumerate(records):
        nxt = records[i + 1][0] if i + 1 < len(records) else None
        need = max(D(A), 3 * M0 * d)
        if nxt is None or need < nxt:
            lb = need
            break
    Aint = int(lb) if lb == int(lb) else int(lb) + 1
    Lmin = int(D(Aint) * x) + 1
    print("  M0 = 2^%d: A >= %d, so L >= %d and A + L >= %d" % (M0e, Aint, Lmin, Aint + Lmin))

N = 10 ** 12
rs = [(A, L, d) for A, L, d in records if A <= N]
mn = min(rs, key=lambda r: r[0] * r[2])
print("for 1 <= A <= 10^12: least A*delta over positive offsets = %.6f at A = %d, L = %d (taken at a best approximation from above;"
      " %d of them up to 10^12); hence m < A/(3 delta) <= A^2/(3*%.6f) = %.3f A^2 for a cycle with A <= 10^12" % (mn[0] * mn[2], mn[0], mn[1], len(rs), mn[0] * mn[2], 1 / (3 * mn[0] * mn[2])))
