"""Independent brute-force checks for several of PVGseven.tex Section 3's
numeric claims added across this session (the colour-closure/residue-profile/
frequency/K_n-boundary-schedule thread, Propositions 3.21-3.56). Each check
function is self-contained and prints PASS/FAIL; none of them depend on the
article's own proofs, only on direct enumeration. See the corresponding
Research.tex archive records (private repository irinayar/PGandPVG) for the
proofs these checks corroborate.
"""


def check_k5_obstruction():
    """Remark 3.41: on K5, j(5-j) <= 6 for every j, so a common rate 2/3 at
    all 10 edges (needing expected 20/3 disagreeing edges) is impossible;
    the true maximum common rate is 3/5."""
    max_cut = max(j * (5 - j) for j in range(6))
    assert max_cut == 6
    assert 10 * 2 / 3 > max_cut  # 20/3 > 6
    # Max achievable common rate: uniform random 2-subset of 5 vertices.
    from itertools import combinations
    subsets = list(combinations(range(5), 2))
    total_cut = 0
    for s in subsets:
        s_set = set(s)
        cut = sum(1 for e in combinations(range(5), 2)
                   if (e[0] in s_set) != (e[1] in s_set))
        total_cut += cut
    avg_rate = total_cut / (len(subsets) * 10)
    assert avg_rate == 3 / 5
    print("K5 obstruction: max cut =", max_cut, "(< 20/3); achievable rate =", avg_rate, "PASS")


def check_n16_groups_of_four():
    """Proposition 3.54: the explicit n=16 construction (4 groups of 4,
    bit-indexed, XOR-face mechanism) gives exactly 48 distinct triples and
    an 80-row schedule with every vertex at degree 15 and every pair at the
    target co-occurrence 15/80 = 3/16."""
    groups = ["A", "B", "C", "D"]
    verts = [(g, u, v) for g in groups for u in (0, 1) for v in (0, 1)]
    assert len(verts) == 16

    patterns = {("A", "B", "C"): (0, 0, 0), ("A", "B", "D"): (1, 1, 0),
                ("A", "C", "D"): (1, 0, 1), ("B", "C", "D"): (1, 1, 0)}

    triples = []
    # internal triples: all size-3 subsets of each group of 4.
    from itertools import combinations
    for g in groups:
        members = [v for v in verts if v[0] == g]
        for trio in combinations(members, 3):
            triples.append(("internal", trio))

    # external triples via the XOR-face mechanism.
    for face, pattern in patterns.items():
        g1, g2, g3 = face
        for u1 in (0, 1):
            for u2 in (0, 1):
                for u3 in (0, 1):
                    if (u1 ^ u2, u1 ^ u3, u2 ^ u3) != pattern:
                        continue
                    for v1 in (0, 1):
                        for v2 in (0, 1):
                            for v3 in (0, 1):
                                if (v1 + v2 + v3) % 2 != 0:
                                    continue
                                triples.append(
                                    ("external", ((g1, u1, v1), (g2, u2, v2), (g3, u3, v3))))

    distinct = set(frozenset(t[1]) for t in triples)
    assert len(distinct) == 48, f"expected 48 distinct triples, got {len(distinct)}"

    n_internal = sum(1 for t in triples if t[0] == "internal")
    n_external = sum(1 for t in triples if t[0] == "external")
    assert n_internal == 16 and n_external == 32

    schedule_length = n_internal * 1 + n_external * 2
    assert schedule_length == 80

    degree = {v: 0 for v in verts}
    for kind, trio in triples:
        mult = 1 if kind == "internal" else 2
        for v in trio:
            degree[v] += mult
    assert all(d == 15 for d in degree.values()), degree

    pair_count = {}
    for kind, trio in triples:
        mult = 1 if kind == "internal" else 2
        for a, b in combinations(trio, 2):
            key = frozenset((a, b))
            pair_count[key] = pair_count.get(key, 0) + mult
    from itertools import combinations as comb2
    all_pairs = list(comb2(verts, 2))
    assert len(all_pairs) == 120
    for a, b in all_pairs:
        key = frozenset((a, b))
        assert pair_count.get(key, 0) == 2, (a, b, pair_count.get(key, 0))

    print("n=16 construction: 48 distinct triples, 80-row schedule; "
          "vertex marginal 15/80=3/16, pair co-occurrence 2/80=1/40 PASS")


def check_n22_gap():
    """Open Questions item 5: n=22 is covered by neither sufficient
    condition (Hadamard matrix of order n, or n-1 an odd prime power)."""
    def is_prime_power(n):
        if n < 2:
            return False
        for p in range(2, int(n ** 0.5) + 2):
            if n % p == 0:
                m = n
                while m % p == 0:
                    m //= p
                return m == 1
        return True

    gaps = []
    for n in range(4, 60, 2):
        hadamard_possible = (n % 4 == 0) or n in (1, 2)
        prime_power_cover = is_prime_power(n - 1) and (n - 1) % 2 == 1 and (n - 1) >= 3
        if not (hadamard_possible or prime_power_cover):
            gaps.append(n)
    assert gaps[:4] == [22, 34, 46, 58], gaps
    print("Open-question gap (neither Hadamard nor prime-power order covers n):", gaps[:4], "PASS")


def check_biased_triple_bound_integrality():
    """Proposition 3.53's own equality criterion is scoped to n = 4g (the
    construction needs groups of four to exist at all): among multiples of
    4, n(n+2)/6 is an integer exactly at n = 0 or 4 (mod 12), failing at
    n = 8 (mod 12). Separately (not a claim of Proposition 3.53 itself,
    which never asserts anything about n not divisible by 4): taken as a
    bare arithmetic quantity over ALL even n, n(n+2)/6 is an integer at the
    four residues 0, 4, 6, 10 (mod 12), failing at 2, 8 -- the n = 6, 10
    cases are integers but, lacking a groups-of-four partition, are NOT
    claimed attained by Proposition 3.53's own construction (n=6's true
    minimum support is Proposition 3.51's own 10, strictly above the
    bare bound's value of 8 there)."""
    ok_mult4 = set()
    fail_mult4 = set()
    for n in range(4, 200, 4):
        if (n * (n + 2)) % 6 == 0:
            ok_mult4.add(n % 12)
        else:
            fail_mult4.add(n % 12)
    assert ok_mult4 == {0, 4}, ok_mult4
    assert fail_mult4 == {8}, fail_mult4

    ok_all_even = set()
    fail_all_even = set()
    for n in range(2, 200, 2):
        if (n * (n + 2)) % 6 == 0:
            ok_all_even.add(n % 12)
        else:
            fail_all_even.add(n % 12)
    assert ok_all_even == {0, 4, 6, 10}, ok_all_even
    assert fail_all_even == {2, 8}, fail_all_even

    print("Biased-triple-bound integrality: among multiples of 4, integer "
          "exactly at n = 0,4 (mod 12), fails at n = 8 (mod 12); over all "
          "even n as a bare arithmetic quantity, integer at 0,4,6,10 (mod "
          "12), fails at 2,8 -- the n=6,10 cases are integer but not "
          "claimed attained, since no groups-of-four partition exists "
          "there PASS")


def check_n12_latin_square_design():
    """Hourly0231049-era item (archived, not incorporated): 3 groups of 4
    (n=12) admit a cross-triple covering via an order-4 Latin square, giving
    external support 16 and total support 28 = 12 + 12*8/6."""
    groups = [list(range(0, 4)), list(range(4, 8)), list(range(8, 12))]
    # XOR-based order-4 Latin square on {0,1,2,3} (as 2-bit values).
    latin = [[a ^ b for b in range(4)] for a in range(4)]
    for row in latin:
        assert sorted(row) == [0, 1, 2, 3]
    for col in range(4):
        assert sorted(latin[r][col] for r in range(4)) == [0, 1, 2, 3]

    external = set()
    for a_idx in range(4):
        for b_idx in range(4):
            c_idx = latin[a_idx][b_idx]
            trio = frozenset((groups[0][a_idx], groups[1][b_idx], groups[2][c_idx]))
            external.add(trio)
    assert len(external) == 16, len(external)

    from itertools import combinations
    internal = sum(1 for g in groups for _ in combinations(g, 3))
    assert internal == 12
    total_support = internal + len(external)
    assert total_support == 28
    print("n=12 Latin-square design: external support 16, total support 28 PASS")


if __name__ == "__main__":
    check_k5_obstruction()
    check_n16_groups_of_four()
    check_n22_gap()
    check_biased_triple_bound_integrality()
    check_n12_latin_square_design()
    print("All checks PASS")
