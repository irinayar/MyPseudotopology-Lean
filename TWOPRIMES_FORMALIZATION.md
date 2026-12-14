# TwoPrimes: Lean checks for the two-prime square-chain metrics (21 November 2026)

Modules: `LeanCheck/TwoPrimesTransfer.lean`, `TwoPrimesBall.lean`, `TwoPrimesTable.lean` (axiom report `TwoPrimesAxioms.lean`), `TwoPrimesRange.lean`, `TwoPrimesChildren.lean`, `TwoPrimesMonotone.lean` (axiom report `TwoPrimesAxioms2.lean`) and, added on 23 November 2026 for TwoPrimes_v5, `TwoPrimesFejer.lean`, `TwoPrimesUnimodal.lean`, `TwoPrimesCutBall.lean` (axiom report `TwoPrimesAxioms3.lean`; these three need only Mathlib) and, added on 23 November 2026 for TwoPrimes_v7, `TwoPrimesBlock.lean` (axiom report `TwoPrimesAxioms4.lean`; needs only Mathlib) and, added on 23 November 2026 for TwoPrimes_v8, `TwoPrimesLevels.lean` (axiom report `TwoPrimesAxioms5.lean`; needs only Mathlib) and, added on 23 November 2026 for TwoPrimes_v9, `TwoPrimesSweep.lean` (axiom report `TwoPrimesAxioms6.lean`; needs only Mathlib). Typechecked with Lean 4.35.0 and Mathlib, no `sorry`; every declaration depends only on `propext`, `Classical.choice`, `Quot.sound`. The modules use only the layer `MixedPrimeBasics`, `MixedPrimeRadii`, `MixedPrimeSplit` (the pseudonorm `Pn S k = sup_{q ∈ S} ‖k/q‖`, the scale sets `sqScales ℓ = {ℓ^(n²)}`, subadditivity and `Pn (m k) ≤ |m| Pn k`); no diagonal density and no analysis is assumed.

Notation: `P_ℓ = Pn (sqScales ℓ)`. For a radius `η`, an integer `m` is a witness for the unit target if `Pn S3 m < η` and `Pn S2 (m - 1) < η`.

| Declaration | Statement |
|---|---|
| `transfer_unit` | `S2, S3` nonempty, `t ≠ 0`, `m` a witness for the unit target at radius `η` ⟹ `Pn S3 (t m) < |t| η` and `Pn S2 (t m - t) < |t| η`. |
| `transfer_height` | If moreover `|m| ≤ H`, there is `k` with `|k| ≤ |t| H` and the same two bounds; so `h_ε(t) ≤ |t| h_{ε/|t|}(1)` for the least witness heights. |
| `witness_mono` | A witness at radius `η` is a witness at every radius `η' ≥ η` (monotonicity of `h_ε`). |
| `transfer_unit_sq` | `transfer_unit` for `S3 = sqScales 3`, `S2 = sqScales 2`. |
| `half_ratio_bounds` | For `Q ≥ 2`: `1/3 ≤ ⌊Q/2⌋/Q ≤ 1/2`. |
| `nrm_far_multiple` | For `ℓ ≥ 2`, `b < n²`: `‖ ℓ^b ⌊ℓ^(n²-b)/2⌋ / ℓ^(n²) ‖ ≥ 1/3`. |
| `exists_far_multiple` | For `ℓ ≥ 2` and every `b` there is a multiple `k` of `ℓ^b` with `Pn (sqScales ℓ) k ≥ 1/3`. |
| `no_adic_nbhd_in_ball` | For `δ ≤ 1/3` the ball `{P_ℓ < δ}` contains no `ℓ`-adic neighbourhood `ℓ^b ℤ` of `0`: the topology of `(ℤ, P_ℓ)` is strictly finer than the `ℓ`-adic topology (the finer-than part is `MixedPrime.valuation_bound`). |
| `ExplicitOK`, `explicit_m8`, `explicit_m16`, `explicit_m32`, `explicit_m64` | Exact arithmetic side conditions of the refined explicit null-witness bound `u(1/m) ≤ N = 2^(a₂²) 3^(a₃²) (2m)^d` (minimality of `a₂, a₃`, and `2 m N < 2^((R₂+1)²)`, `2 m N < 3^((R₃+1)²)`) for `m = 8, 16, 32, 64`, with `N = 805306368` at `m = 8`. The pigeonhole step is not part of Lean. |
| `near_coincidence_5_4` | `128·2^25 < 100·3^16 < 129·2^25`: the square levels `2^25` and `3^16` differ by a factor in `(1.28, 1.29)`. |
| `card_le_of_cover` | Finite sets `A, B` of integers such that every `t` with `|t| ≤ M` is `a - b` with `a ∈ A`, `b ∈ B` satisfy `2M + 1 ≤ |A||B|` (the counting step of the theorem that the exponent of the range claim is at least `x_S`). |
| `unit_target_dvd`, `Pn_three_one`, `unit_target_lower` | If `P₃(k) < ε ≤ 1/3`, `P₂(k - 1) < ε` and `ε ≤ 2^(-(2⌊√(a-1)⌋+1))` (`a ≥ 1`), then `2^a ∣ k - 1` and `2^a ≤ |k - 1|`; `P₃(1) ≥ 1/3` (uses `MixedPrime.valuation_bound`). |
| `nrm_ge_of_mem_Icc`, `gap_ge`, `exists_gap` | `ε 2^(n²) ≤ k ≤ (1 - ε) 2^(n²)` implies `P₂(k) ≥ ε`; for `0 ≤ ε < 1/2` and every `H` there is `s` such that no integer `b` with `|b - s| ≤ H` has `P₂(b) < ε` (the ball has arbitrarily long gaps; basis of "no bound is uniform in the target"). |
| `children_iff` | `r ≤ θ ≤ 1 - r`, `|s| < r`: `|j + s| < J + θ ↔ |j| ≤ J` for integers `j`, natural `J`. |
| `not_dvd_pow_of_not_pow`, `children_of_regular` | `D` not a power of the prime `ℓ` implies `D ∤ ℓ^m`; for `D ≥ 2` not a power of `ℓ` and `|s| < 1/D`: `|j + s| < ℓ^m / D ↔ |j| ≤ ⌊ℓ^m / D⌋` (Lemma 4.1 of TwoPrimes_v2, the child count of the digit model). |
| `fib`, `card_diff_eq`, `card_same_eq`, `card_diff_le` | In a finite abelian group `G` with `φ : X → G`: `#{(x, x') : φ x - φ x' = d} ≤ #{(x, x') : φ x = φ x'}` (Cauchy-Schwarz on the fibre sizes). |
| `collision_le` | `#{(x, y, x', y') : φ x + ψ y = φ x' + ψ y'} ≤ |Y|² #{(x, x') : φ x = φ x'}`: the collision probability of a sum is at most that of one summand (Lemma G1, finite abelian group form; the integer case follows by reducing modulo a large integer, not formalized). |

Added for TwoPrimes_v5 (Section 8 of the article; elementary finite statements only):

| Declaration | Statement |
|---|---|
| `eq_of_modEq_of_mem_Icc`, `card_congr_pairs` | For naturals `J, N` with `2J < N`: two integers of `[-J, J]` that are congruent modulo `N` are equal, and exactly `2J + 1` pairs of `[-J, J]²` are congruent modulo `N` (the counting core of the Fejer averaging identity `∑_{r mod N} F_J(r/N) = N/(2J+1)`; the trigonometric form is not formalized). |
| `unimodal_sum_le_integral_add_max` | If `f : ℝ → ℝ` is monotone on `[x₀, x₀+p]` and antitone on `[x₀+p, x₀+p+q]` then `∑_{i=0}^{p+q} f(x₀+i) ≤ ∫_{x₀}^{x₀+p+q} f + f(x₀+p)` (sum of a unimodal function ≤ integral + maximum; the chord-sum step of the lattice-point lemma). |
| `cluster_mid_card_le_one`, `cut_count_bounds` | For a union of clusters `j q + Y j` (`j ∈ I`, `Y j ⊂ [-U, U]`, `0 < q`, `2U < q`) and every integer `x`: at most one cluster is cut by `x` (`j q - U ≤ x < j q + U`), and the number of elements `≤ x` lies between the total size of the clusters with `j q + U ≤ x` and that total plus `M` when every cluster has at most `M ≥ 0` elements (the discrete counting step of the near-uniformity theorem for cut balls, Theorem 8.1 of TwoPrimes_v5). |

Added for TwoPrimes_v7 (Section 7, block collision lemma; elementary finite statements only):

| Declaration | Statement |
|---|---|
| `occupancy_le_nat`, `occupancy_le` | A finite set `S` of integers inside a window `[a, b]` of `N = b - a + 1` consecutive integers such that no `x ∈ S` has `x + t ∈ S` (`t ≠ 0`, or `t = T > 0` natural) satisfies `2 |S| ≤ N + |t|` (the occupancy bound `n_i ≤ (X/K + |t| + 1)/2` of Proposition 7.3 of TwoPrimes_v7). |
| `block_cs` | `(∑_{n ∈ S} μ n)^2 ≤ |S| ∑_{n ∈ S} (μ n)^2` for real `μ` on a finite set of integers (Cauchy-Schwarz on one block). |

Added for TwoPrimes_v8 (Section 8.4, level-structure proposition; elementary steps only):

| Declaration | Statement |
|---|---|
| `two_floor_add_one_ge` | For a real `ρ ≥ 1`: `ρ ≤ 2 ⌊ρ⌋ + 1` (so `2 J_n + 1 ≥ ρ_n` when `ρ_n ≥ 1`). |
| `sum_odd_Ico` | For naturals `n₀ ≤ N`: `∑_{n ∈ [n₀, N)} (2 n - 1) = (N-1)^2 - (n₀-1)^2` in `ℤ` (the exponent bookkeeping in the lower bound for `|A|`). |

Added for TwoPrimes_v9 (Section 8.4, level structure for general pairs of primes; elementary step only):

| Declaration | Statement |
|---|---|
| `sweep_decrease`, `sweep_bound` | Real phases `φ j` (`j < K`) all in the zone `(a-2, 2)` with `2 < a`, each step `φ (j+1) = φ j + a` or `φ j + a - b`, satisfy `φ j = φ 0 - j (b - a)` and `(K-1)(b-a) < 4 - a`: among `K` consecutive levels with `(K-1)(b-a) ≥ 4 - a` one is outside the zone (the circle step in the choice of levels). |

Added for TwoPrimes_v16 (Section 6, explicit null-witness bound with arcs of length `1/m`; module `TwoPrimesTable2`):

| Declaration | Statement |
|---|---|
| `arc_diff_lt` | For real `m > 0` and reals `x, y` with `⌊m x⌋ = ⌊m y⌋`: `|x - y| < 1/m` (two points of one half-open arc of length `1/m` differ by less than `1/m`; the arc step of the pigeonhole argument). |
| `ExplicitArcsOK`, `arcs_m8`, `arcs_m16`, `arcs_m32`, `arcs_m64` | Arithmetic side conditions of the explicit bound with `m` arcs, `N = 2^(a₂²) 3^(a₃²) m^d`, `m N < 2^((R₂+1)²)`, `m N < 3^((R₃+1)²)` for `(m; a₂, a₃, R₂, R₃, d) = (8; 2,1,4,3,4), (16; 2,1,5,4,6), (32; 3,2,7,5,7), (64; 3,2,8,6,9)`, and `2^4 · 3 · 8^4 = 196608`. The pigeonhole step itself is not formalized. |

Not formalized (stated in the TwoPrimes notes): the real-analysis part of the level-structure proposition (choice of the levels by the sweep over three consecutive `N`, asymptotics with logarithms), the comparison of the difference distribution with the triangular law, the block masses and the final assembly of the block collision lemma; the digit-set model of the balls as a whole (only its child count, `children_of_regular`, is checked) and the product formula for their autocorrelation, the collision-energy computations and certificates (computer-assisted, exact integer arithmetic, outside Lean), the completion `X_p` and its identification with `{x ∈ ℤ_p : ‖f_n(x)‖ → 0}`, non-local-compactness of `X_p`, the pigeonhole step of the explicit bound, and the energy estimate `C(r,X) ≤ 8/3 − δ` (open). Also not formalized from v5: the analytic parts of the near-uniformity theorem for cut balls (comparison of the linear function with the uniform law, the Kolmogorov distance), the principal Fourier part (Fourier analysis), the planar lattice-point lemma (needs Minkowski's second theorem, the Brunn-Minkowski and Rogers-Shephard inequalities), the layer-cake theorem for log-concave weights, and all computer-assisted certificates.

To recheck: `lake build` and `#print axioms` for each declaration above (`TwoPrimesAxioms.lean`, `TwoPrimesAxioms2.lean`, `TwoPrimesAxioms3.lean`, `TwoPrimesAxioms4.lean`, `TwoPrimesAxioms5.lean`, `TwoPrimesAxioms6.lean`, `TwoPrimesAxioms7.lean`).

## Unit-target witnesses (module `TwoPrimesWitness`, appendix table of unit-target heights)

| Declaration | Statement |
|---|---|
| `Small p D x` | for every `n ≥ 1` some multiple of `p^(n²)` is closer to `x` than `p^(n²)/D` (that is, `‖x/p^(n²)‖ < 1/D`; the values tend to 0, so this is `P_p(x) < 1/D`). |
| `small_of_check` | a finite test (levels `1..N` and `D·|x| < p^((N+1)²)`) implies `Small p D x`. |
| `unit_witness` | for every `D` with `8 ≤ D ≤ 3000` a row of the explicit table gives `k` with `Small 3 D k` and `Small 2 D (k-1)`. |

This certifies upper bounds `h_D(1) ≤ |k|` for the least witness height. **Minimality is not formalized.** Axiom report: `TwoPrimesAxioms8.lean` (only `propext`, `Classical.choice`, `Quot.sound`). The programs and data of the article are in `TwoPrimes_supplement/`.

## Appendix statements and lattice completeness (module `TwoPrimesAppendix`)

| Declaration | Statement |
|---|---|
| `box_sqnorm_lt`, `partial_le_sqnorm`, `coeff_expansion`, `no_point_lost` | the proposition "No lattice point is lost": if `w + ∑ z_i b_i` lies in the open box `(-1,1)^n`, every partial sum of the squared Gram–Schmidt terms is below `n`. The interval arithmetic and the program `latcert` are **not** formalized. |
| `fibre_card`, `sum_sq_formula`, `parity_energy`, `parity_disjoint` | the parity family showing that the threshold 8/3 is sharp: multiplicities `m - |d|`, the sum `3(m^2 + 2 ∑ (m-k)^2) = m(2m^2+1)`, and disjointness. The assembly into the energy of the two sets and the Kolmogorov distance are not formalized. |
| `peak_sum` | the finite sum in the resonance-peak formula (the reduction to this sum is not formalized). |
| `decomposition` | the exact three-term identity for `C - C_model`, as algebra in the two weighted sums. |
| `nrm_sub_le`, `chain_estimate` | `‖(x - r)/q‖ ≤ ‖x/q‖ + b_N/b_{N+1}`, the approximation estimate of the general divisibility chain (the completion statement is not formalized). |

Axiom report: `TwoPrimesAxioms9.lean` (only `propext`, `Classical.choice`, `Quot.sound`).

## Far-apart top steps and non-resonance (module `TwoPrimesNonresonance`)

Smaller step `u = q^(s^2)` (from the larger prime `q`), larger step `v = p^(t^2)`.

| Declaration | Statement |
|---|---|
| `U_upper`, `U_lower` | the largest element of the lower digit set lies between (step)/(2D) and (step)/D. |
| `gauge_lower`, `bound` | if `v >= 20 D u`, `X >= D v` and `D >= 100`, then for every nonzero integer pair `c (1 + (2 sqrt A0 + 1 + 2/G)/A_eff) <= 1.85`, where `c` is any number in the enclosure of the continuous energy and `G` the gauge of the pair. |
| `rotation`, `irrational_ratio`, `exists_far` | heights `X = D v` with `v >= K D u` exist for all large `D`, in every window `[x0, x2]` with `x0 ln p > 1` and `x0 ln q > 9/4`. |
| `nonresonance` | both together, with the actual digit-set data and both top ranges at least `D`. |
| `exists_far_two_three` | the existence statement for the primes 2, 3 and the window `[3.4, 6]` (the hypotheses are satisfiable). |

**Assumed, not formalized:** the enclosure `C0 - 2XW/Q^2 <= C_cont <= C0` and the formulas for the area `A0` and `H(0)` of the cluster model (they enter as hypotheses and definitions), and the inequality `C_model <= Gamma_D` (geometry of numbers). The energy bound on the actual balls (the remaining hypothesis) is open and not formalized.

Axiom report: `TwoPrimesAxioms10.lean` (only `propext`, `Classical.choice`, `Quot.sound`).

## The energy at far-apart heights (module `TwoPrimesFormula`)

Top steps `u`, `v` with `v >= 20 D u`, height `X = D v`, radius parameter `D >= 100`; `Y`, `Z` finite sets of integers with `D |y| < u`, `D |z| < v`, `0` in `Z`, `|Z| >= 5`. `A = {j u + y in [0, X]}`, `B = {k v + z in [0, X]}`. `H D` is the kernel `K_D(theta) = sum_{|m|<D} (D-|m|)^2 e(m theta)`, written as a double sum of cosines.

| Declaration | Statement |
|---|---|
| `H_eq`, `H_succ_le` | `K_D = 2 sum_{j<D} F_j + F_D` (Fejer kernels), and `K_{D+1} <= (1 + 4/(D-2)) K_D`. |
| `H_ge_near`, `weight_le_far` | the weight `K_D/K_D(0)` is at least `4/pi^2` within `1/(2D)` of an integer, and at most `3/(4 D^2 delta^2)` at distance `delta`. |
| `energy_formula` | `(1 - 5/D)(4/3) kappa_D <= C <= (1 + 5/D)(4/3) kappa_D`. |
| `energy_le_kappa` | `C <= 1.36 kappa`. |
| `Setting.one_le_kappaD`, `Setting.kappaD_le_kappa` | `1 <= kappa_D <= kappa`. |
| `energy_lower`, `energy_of_kappaD`, `kappaD_of_energy`, `near_sum_le` | `C >= (4/3)(1 - 5/D)`; `kappa_D <= 1.64` gives `C <= 2.3`; `C <= 2.3` gives `kappa_D <= 1.82`; the frequencies near the integers carry at most `(pi^2/4)(kappa_D - 1)`. |
| `Setting.card_setB`, `setting_satisfiable` | `|B| = D |Z| + 1`; the hypotheses are satisfiable. |

**Assumed, not formalized:** that the balls of radius `1/D` below the height are the sets `A` and `B` formed with the lower digit sets (the digit theorem of the first article), and that these digit sets satisfy the listed properties. A bound for `kappa_D` is open.

Axiom report: `TwoPrimesAxioms11.lean` (only `propext`, `Classical.choice`, `Quot.sound`).

## More top clusters (module `TwoPrimesMultiple`)

Heights `X = M v` with `M >= 100` top clusters, `M` separate from the radius parameter. The finite-set statements need only `100 |y| < u`, `100 |z| < v`, `v >= 2000 u`, `0` in `Z` and `M >= 100` (`Wide M u v Y Z`); there is no lower bound on `|Z|`. A setting of `TwoPrimesFormula` at radius `1/D` gives this (`wide_of_setting`), and `Z = {0}` is allowed (`wide_singleton`). (Before 2026-11-26 the hypothesis `|Z| >= 5` was assumed.)

| Declaration | Statement |
|---|---|
| `energy_formula_multiple` | `(1 - 5/M)(4/3) kappa_M <= C <= (1 + 5/M)(4/3) kappa_M`, where `C` is the normalized energy at `X = M v`. |
| `energy_of_kappa_lt` | `kappa_M <= K` and `200 K <= M (69 - 40 K)` give `C <= 2.3`. |
| `phi_le_four_kappa`, `kappa_le_thirtytwo` | `P_H/H^2 <= 4 kappa_H`; `kappa_M <= 32 kappa_H` for `H <= M`. |
| `blk_transfer`, `block_transfer` | `H^2 P_j <= (j + H - 1)^2 P_H`, where `P_j = sum_xi G(xi) F_j(xi v/u)`. |
| `kappa_transfer` | `kappa_M <= (1 + 3h/M + 4h^2/M^2) P_H/H^2` with `h = H - 1`, for all `M, H >= 1`. |
| `small_conductor` | for `gcd(v, Q) = 1`, `sum_{0<b<Q} W_M(b v/Q) <= pi^2 Q^2/(4 M^2)`. |
| `exists_far_multiple` | for `mu >= 0`, `(mu+1)^2 < 4 x0 ln p`, `(mu+2)^2 < 4 x0 ln q` and large `D`, one pair of levels serves every `1 <= M <= D^mu`, in the window `[x0, x2]`. |

**Assumed, not formalized:** the identification of the balls with the digit sets, as in the previous section; the passage from `C <= 2.3` to witnesses; the use of one radius from each short range. A bound for `kappa_M` is open.

Axiom report: `TwoPrimesAxioms12.lean` (only `propext`, `Classical.choice`, `Quot.sound`).

## Witnesses from a positive density of differences (module `TwoPrimesEffective`)

For a base `p` the levels have the weights `p^(n^2)`, and `Small p s k` says that `k` is within `s`
of `0` modulo `1` after division by every such weight.

* `abs_digit_le_of_far`, `card_marked_le`: a digit product of modulus at least `η` has at most
  `24 D² log(1/η)` levels whose argument is visibly away from the integers.
* `run`: along levels which are not of this kind the phase is only multiplied, with no wrap-around.
* `rigidity`: if the digit products of two coprime bases are both at least `η` at `θ`, then `θ` is
  extremely close to an integer.
* `exists_four`: a Fourier positivity criterion on a large cyclic group.
* `witness_of_density`: let `V` be a set of at least `X/K` integers, each a difference `a - b` with
  `|a|, |b| ≤ X`, `a` small for `p` and `b` small for `q` at the radius `s`. Let
  `B = ⌊12 D² log(50K)⌋` and `X ≥ exp(4^(2B+1) A₀)`. Then every `|t| ≤ exp(3 A₀)` has `k` with
  `|k| ≤ 8X` which is small for `p`, with `k - t` small for `q`, at the radius `4(s + 1/D)`.

Not formalized: the existence of such sets `V` for two primes (a uniform density estimate, which
the module takes as a hypothesis) and the choice of the heights `X`. Axioms: `TwoPrimesAxioms13`.

## Only a density of differences is needed (module `TwoPrimesSupport`)

Notation as in `TwoPrimesEffective`.

* `witness_of_support`: let `W` be a set of at least `Y/K` integers, each a difference `a - b` with
  `|a|, |b| ≤ Y`, `a` small for `q` and `b` small for `p` at the radius `1/D`. Let
  `q^(2m+1) > D` and `p^(2n+1) > D`. Then every `t` with `|t| + max(q^(m²), p^(n²)) ≤ Y` has `k`
  with `|k| ≤ 35KY`, `k` small for `q` and `k - t` small for `p` at the radius `35K/D`.
* `witness_of_energy`: the same when `Y · E ≤ K (|A| |B|)²` for the collision energy `E` of `a - b`.
* `support_of_range`: conversely, witnesses for all `|t| ≤ T` give at least `2T + 1` differences.
* `walk`: the walk with the two steps which stays in a window.

Not formalized: the existence of such sets `W` for two primes (that is the open hypothesis), and
the asymptotic consequences for height exponents. Axioms: `TwoPrimesAxioms14`.

## A dual form of bounded representations (module `TwoPrimesDual`)

A quantitative form of Kronecker's theorem (transference); no priority is claimed for the principle.

* `dist_rep_le`: if `t = Σ w i * z i` with `|z i| ≤ H * J i`, then
  `‖t θ‖ ≤ H * Σ J i * ‖w i θ‖`.
* `rep_of_dual`: if every `θ` with `‖t θ‖ > 1/10` has an index with `J i * ‖w i θ‖ ≥ c`
  (`J i ≥ 1`, `c ≤ 1/2`), then `t = Σ w i * z i` with `|z i| ≤ 2 h J i`, whenever
  `log(7 h R) ≤ 16 c² h / 3` and `Σ |w i| J i ≤ R`.
* `small_of_digits`, `witness_of_dual`: the case of the weights `q^(n²)`, `p^(n²)`; the target `t`
  then has a witness at the radius `4h/D`.

Not formalized: the asymptotic consequence for the unit-target exponent, and the dual condition
itself, which is open. Axioms: `TwoPrimesAxioms15`.

## An explicit witness at a very small radius (module `TwoPrimesWitnessLarge`)

* `rounding`: if the rows of a nonsingular integer matrix lie in the congruence lattice of the
  weights modulo `u`, every residue is `Σ d j * w j` with `2 |d j| ≤ Σ i |B i j|`.
* `unit_witness_large`: an explicit integer with `|witness| < 2^10071`, with `witness` small for the
  base 3 and `witness - 1` small for the base 2 at the radius `1/D`, `D = 1.7 * 10^18`.
  Checked by the kernel (`decide +kernel`), no `native_decide`. Minimality is not claimed.

The 124-dimensional matrix and the bounds for all targets are in `TwoPrimesBasis` below; see also
`TwoPrimes_supplement/basis124`. Axioms: `TwoPrimesAxioms16`.

## The dual criterion with a loss linear in 1/c (module `TwoPrimesDualSharp`)

* `rep_of_dual_dilated`: if every `theta` with `||t theta|| > 1/10` has an index with
  `J i * ||w i theta|| >= c` (`J i >= 1`), and `2 c H >= 1`, `log(7 h H R) <= 4h/3`,
  `sum |w i| J i <= R`, then `t = sum w i z i` with `|z i| <= 2 h H J i`.
* `abs_value_of_digits`: digit sums with `D |z n| <= L q^(2n+1)` satisfy `|value| <= (2L/D) q^(N^2)`.
* `witness_of_dual_dilated`: for the weights `q^(n^2)`, `p^(n^2)`, a witness `k` for `t` at the radius
  `4 h H / D` with `|k| <= (4 h H / D) q^(Nq^2)`.

The dual condition is a hypothesis. Axioms: `TwoPrimesAxioms17`.

## The 124-dimensional certificate inside Lean (modules `TwoPrimesBasisData`, `TwoPrimesBasis`)

`TwoPrimesBasisData` is the matrix of `TwoPrimes_supplement/basis124` as Lean data, with an inverse
modulo 2. `TwoPrimesBasis` checks by `decide +kernel` (no `native_decide`) the row congruences modulo
`3^6400`, the column sums, invertibility modulo 2 and the digit bounds at every level.

* `det_ne_zero`: the matrix is nonsingular. (Its determinant is not computed.)
* `explicit`, `explicit_witness`: for every `t` with `|t| <= 2^10300` there is `k` with
  `|k - t| < 2^10143`, `P_3(k) < 7 * 10^-18` and `P_2(k - t) < 7 * 10^-18`; the difference `k - t`
  depends only on `t` modulo `3^6400`.

The energy bound at heights of this size is in `TwoPrimesBoxCertificate` below.
Axioms: `TwoPrimesAxioms18`.

## A short lattice basis gives witnesses (module `TwoPrimesShortBasis`)

* `witness_of_short_basis`: a nonsingular integer matrix with rows in the congruence lattice modulo
  `q^(s^2)` and column sums at most `rho (2 J_j + 1)` gives a witness at the radius `3 rho / D` for
  every target of the stated size.

The existence of such matrices for all large `D` is open. Axioms: `TwoPrimesAxioms18`.

## The two claims (module `TwoPrimesClaims`)

`ClaimU p q C`: for all small `eps` the target 1 has a witness `|k| <= exp(C ln^2(1/eps))`.
`ClaimA p q B`: the range claim with the exponent `B`.

* `claimU_of_density`: differences with inverse density at most `D^(delta + o(1))`, `delta < 1`, at
  heights `ln X <= x ln^2 D`, one `D` in each short range, give `ClaimU` for all constants above
  `x/(1 - delta)^2`.
* `claimA_of_density`, `density_of_claimA`, `claimA_iff_density`: `ClaimA` for all exponents above
  `B0` is equivalent to a positive density of the differences at heights `ln X <= B ln^2 D`.
* `claimU_of_visible`: if for every large `D` every `theta` with `||theta|| > 1/10` has a level
  `l^(n^2) <= exp(x ln^2 D)` with `I_n ||l^(n^2) theta|| >= D^(delta - 1)`, `0 < delta <= 1`, then
  `ClaimU` holds for all constants above `x/delta^2`.
* `claimU_of_dual_condition`: the case of the thresholds `D^(-tau)` for all small `tau`.

The hypotheses are open. The converse direction of the dual criterion uses the digit description of
the balls and is not formalized. Axioms: `TwoPrimesAxioms19`.

## The lattice-box estimate and the energy bound (modules `TwoPrimesBox`, `TwoPrimesBoxCertificate`)

* `box_bounds`, `box_energy`: for independent uniform integer digits and **any nonsingular** matrix
  whose rows lie in the congruence lattice modulo `Q` (the rows may span a proper sublattice),
  `prod (N_j + 1 - r_j)^+ <= Q * n_c <= prod (N_j - 1 + r_j)` and
  `sum_{0<b<Q} |E e(b g / Q)|^2 <= (U - 1)(1 - L)`.
* `kappa_le`, `finite_energy`: for every `D` in `[9 * 10^14, 10^15]` the normalized collision energy
  of the sets built from the digit sets of 3 (80 levels) and 2 (101 levels) at `X = D * 2^10201` is
  less than `1.711`.
* `window`: `3.4 ln^2 D < ln X < 6 ln^2 D`.

That the two balls are these sets is the digit description of the first article and is not part of
the module. Axioms: `TwoPrimesAxioms20`.

## The dual side of the certificate (module `TwoPrimesDualGap`)

* `phase`: for every real `theta`, if `J_j ||w_j theta|| < 90` at all 124 digits then
  `||theta|| < 1/10` (the first 123 rows of the matrix are exact relations between the weights).
* `dual_gap`: for `b` not divisible by `3^6400`, `max N_j ||b w_j / 3^6400|| > 140` and
  `sum (N_j ||b w_j / 3^6400||)^2 > 336^2`.

Here `J_j = floor(l^(2m-1) / 10^15)` and `N_j = 2 J_j + 1`. The results are due to ChatGPT.
Axioms: `TwoPrimesAxioms21`.

## The weighted sum (module `TwoPrimesSum`)

* `diag`: `kappa_M >= (3M/(2M^2+1)) u / (|Y| |Z|)` for any finite sets.
* `average`: the average over the units modulo `q^R` of `sum G(xi) W_M(a xi / u)` is at most
  `1 + (3M/(2M^2+1)) (sum G - 1)`.
* `lowcond`: the frequencies of a conductor prime to `p` are bounded by one digit factor of `p`
  and the sizes of the others.
* `qmass`: the closed formula for `sum_{b mod q^a} |phi_Y(b/q^a)|^2`.

Not formalized: the two asymptotic statements and the two examples of that part of the article.
Axioms: `TwoPrimesAxioms22`.

## The normalized kernel decreases (module `TwoPrimesKernel`)

* `weight_antitone`: `W_N(theta) <= W_M(theta)` for `1 <= M <= N` and every real `theta`, where
  `W_M = K_M / K_M(0)`.
* `kappa_antitone`: hence `kappa_N <= kappa_M` for the same lower sets.

The theorem and its proof are due to ChatGPT. Axioms: `TwoPrimesAxioms23`.

## Narrower windows with one budget (module `TwoPrimesWindows`)

Sharpens `TwoPrimesEffective.witness_of_density`.

* `rigidity_joint`: if the product of the two digit products at `theta` has modulus at least
  `eta`, then `theta` is within `exp(-2.19 A)/2` of an integer, for levels up to
  `exp((9/4)^(B+1) A)` with `B = floor(24 D^2 log(1/eta))` and `A >= 2500 log q`.
* `witness_of_density_sharp`: the height `exp(4^(2B+1) A)` is replaced by `exp((9/4)^(B+1) A)`,
  with `B = floor(12 D^2 log(50K))`, for targets `|t| <= exp(2A)`.

One budget of `B+1` windows for all bases is also used in `ThreePrimesDensityM13`; its use here,
and window ratios close to `sqrt 2`, were proposed by ChatGPT. Axioms: `TwoPrimesAxioms24`.

## Free heights in bounded gaps (module `TwoPrimesFreeHeight`)

* `exists_free`: for any finite set of bases, every `[R, 2 exp(H) R]` with
  `H = (number of bases) * log(8D) + 1` contains a free height once `R` is explicitly large.
* `witness_of_density_wide`: `witness_of_density_sharp` for targets `|t| <= exp(2.19 A)/5`.
* `witness_of_free_heights`: if every large free height carries enough differences, every target
  `t` has a witness `|k| <= 16 exp(H + E A0) (1+|t|)^(E/2.19)`, `E = (9/4)^(B+1)`.  The density is
  a hypothesis.

The bounded gap and the exponent are due to ChatGPT. Axioms: `TwoPrimesAxioms25`.

## Windows with an additive allowance for rounding (module `TwoPrimesAdaptive`)

* `rigidity_adaptive`: windows `x_{j+1} = sqrt 2 x_j + 4c`, `c >= sqrt(log q)`; if the product of
  the digit products is at least `eta`, then `theta` is within `exp(-2 x0^2)/2` of an integer.
* `exists_four'`: the positivity criterion with the phase threshold as a parameter.
* `witness_of_density_adaptive`: height `64 exp(x_{B+1}^2)`, `B = floor(12 D^2 log(17K))`, targets
  `|t| <= exp(2 x0^2)/32`, witness `|k| <= 8X`.
* `xs_sq_le`: `x_j^2 <= 2^j (x0 + 4c/(sqrt 2 - 1))^2`.
* `witness_of_free_heights_adaptive`: `|k| <= C0 (1+|t|)^(2^B) exp(C1 sqrt(log(1+|t|)))`; the
  density is a hypothesis.

The windows, the constant 17 and the bounds are due to ChatGPT. Axioms: `TwoPrimesAxioms26`.

## The critical logarithmic density (module `TwoPrimesCritical`)

* `witness_of_critical_density`: fixed radius and target; if arbitrarily large heights carry sets
  with `|V| >= X/K` where `K` is as small as wanted compared with `(log X)^(1/a)`,
  `a = 12 D^2 log 2`, then the target has a witness.  The density is a hypothesis.

The criterion is due to ChatGPT. Axioms: `TwoPrimesAxioms27`.

## A sharper digit factor (module `TwoPrimesSharpFactor`)

* `digit_near_sharp`: for `0 <= y <= 1/(2J+1)` the factor is at most `1 - ((2J+1)y)^2`.
* `abs_digit_le_sharp`: `||x|| >= s/J`, `s^2 <= 1/8`, gives `|factor| <= exp(-4s^2)`.
* `run_sharp`: the visibility threshold can be `1/(sqrt 8 D J)` once `J >= 4`.
* `rigidity_sharp`: `floor(2 D^2 log(1/eta))` visible levels.
* `witness_of_density_sharpfactor`, `witness_of_critical_density_sharp`,
  `witness_of_free_heights_sharp`: the density theorem and its consequences with
  `B = floor(D^2 log(17K))` (needs `log(4D)^2 <= 4 log p x0^2`).  Densities are hypotheses.

Axioms: `TwoPrimesAxioms28`.

## Smoothing digits concentrated at the ends (module `TwoPrimesSmoothing`)

Smoothing digit: `+-J` with probability `9/20` each, uniform on `[-J,J]` with probability `1/10`.

* `abs_phi_le`: `||x|| >= (12/25D)/J`, `D >= 12`, gives `|factor| <= exp(-4/D^2)`.
* `cos_le_mean`: no digit supported on `[-J,J]` has a smaller factor than `cos(2 pi s)` at the
  distance `s/J`.
* `rigidity_smooth`: `floor(D^2 log(1/eta)/4)` visible levels.
* `witness_of_density_smooth`, `witness_of_critical_density_smooth`,
  `witness_of_free_heights_smooth`: the consequences with `B = floor(D^2 log(17K)/8)`.
  Densities are hypotheses.

Axioms: `TwoPrimesAxioms29`.

## Staggered windows (module `TwoPrimesGolden`)

* `exists_stagger`: if the two bases have at most `B` marked levels together, some `k <= B` has one
  base free on `(w (k+1), w (k+2)]` and the other on `(w k, w (k+2)]` (positions `n sqrt(log l)`).
* `w_rec`: `w k = g^(k/2) (x0+4c) - 4c`, `g` the golden ratio, satisfies
  `w (k+2)^2 > (w (k+1)+c)^2 + (w k+c)^2 + 1`.
* `rigidity_golden`, `witness_of_density_golden`, `witness_of_critical_density_golden`,
  `witness_of_free_heights_golden`: height `64 exp(g^(B+2) (x0+4c)^2)`; at a fixed radius the
  exponent `g^(B+2)/2`.  Densities are hypotheses.

Axioms: `TwoPrimesAxioms30`.

## TwoPrimesHeightLimit (axioms: TwoPrimesAxioms31)

At `θ = 1/2` every factor of the smoothing digits has modulus at least `9/10`. Hence any numbers
of levels for which a large product forces `θ` near an integer satisfy `(9/10)^(Np+Nq) < η`
(`height_limit`), and with `η = exp(-4B/D²)` the logarithm of the largest square modulus is at
least quadratic in `B` (`quadratic_height`). This limits the rigidity lemma for these digits; it
is not a lower bound for witnesses. The obstruction at `θ = 1/3` for the bases 2 and 3, from which
this form came, is due to Codex of OpenAI.

## TwoPrimesSUnit (axioms: TwoPrimesAxioms32)

Takes Corollary 1 of J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Math.
53 (1984), as the explicit hypothesis `EvertseCor1` (not proved here). From it: rigidity at a height
`(1+δ) Y` for an accuracy `exp(-Y)`, for all `Y` beyond a constant which is not computed
(`rigidity_sunit`), and, assuming the densities, witnesses `|k| ≤ C (1+|t|)^(1+δ)` at a fixed radius
(`witness_of_free_heights_sunit`). The constant `C` is not effective.

## TwoPrimesLower (axioms: TwoPrimesAxioms33)

Lower bounds for witnesses. `t = (q^(m²)-1)/2` forces `|k| > (1-2ε)t - ε` (`lower_one_level`).
For primes `p < q` and small `ε` there are arbitrarily large `t` all of whose witnesses satisfy
`|k| ≥ t / (32 R (1+R) ε)`, `R = exp(3 √(ln p ln q))` (`lower_linear`). If `m² ln q - n² ln p`
comes arbitrarily close to zero, no bound `|k| ≤ C t` holds at a radius below `1/4`
(`no_linear_bound`). No assumption beyond the stated ones.

## TwoPrimesDigits (axioms: TwoPrimesAxioms34)

Digits of one irrational number in two coprime bases `p < q`. With windows growing like the powers of
the golden ratio, at least `B+1` digit changes (and non-zero digits) of the two bases together occur
among the first `n` digits once `n log p ≥ γ^(B+2) (x0+C) - C` (`golden_digits`, elementary and
effective). With Corollary 1 of J.-H. Evertse, Compositio Math. 53 (1984), as the explicit hypothesis
`EvertseCor1` (not proved here): for every `R > 2`, every `K` and all large `Y` there are more than `K` marks with
position in `(Y, RY]` (`window_marks`; the extension from 13/4 to every `R > 2` was pointed out by ChatGPT), so the number of digit changes, and of non-zero digits,
is not `O(log n)` (`digit_changes`, `nonzero_digits`). No rate and no effective threshold.

## TwoPrimesSharp (axioms: TwoPrimesAxioms35)

The ratio 2 in the window theorem cannot be lowered. For coprime bases: for `R > 2` and irrational `ξ`
every late window `(Y, RY]` contains a digit change (`one_mark`, elementary). For `1 < R < 2`, assuming
`EvertseCor1`, every interval has, for all large `Y`, a subinterval of numbers with no non-zero digit in
either base at positions in `(Y, RY]` (`free_windows`); hence a generic real number in the sense of Baire
is irrational and has arbitrarily late such windows (`generic_free_windows`). The case `R = 2` is not
treated.

## TwoPrimesEndpoint (axioms: TwoPrimesAxioms36)

What happens at the ratio 2, for coprime bases. Every irrational has a mark in every late window
`(Y, 2Y + C]` (`one_mark_sharp`, elementary). No irrational has arbitrarily late windows `(Y, 2Y]` with
`a_k = a_{k+1} = 0` in both bases (`none_at_two`, elementary). With Furstenberg's theorem on closed
sets invariant under `×p` and `×q` as the explicit hypothesis `FurstenbergTimes` (not proved here):
the points `u/p^n`, `u q^m ≡ 1 mod p^n`, along `n log p ≈ m log q` are dense (`dense_inverse_points`),
and for every `g → ∞` a generic real number has arbitrarily late free windows `(Y, 2Y - g Y]`
(`generic_endpoint`), in particular free windows of every ratio below 2 (`generic_below_two`).

## TwoPrimesMarks (axioms: TwoPrimesAxioms37)

Several pairwise coprime bases above the ratio `s/(s-1)`, assuming the subspace theorem of
H. P. Schlickewei, Arch. Math. 29 (1977), 267-270, in the case used, as the explicit hypothesis
`SubspaceThm` (not proved here; a set of primes, at least two variables, a non-singular rational matrix, the
coordinates at the primes of the bases). For irrational `ξ`, every `R > s/(s-1)`, every `K` and all
large `Y` the bases together have more than `K` digit changes, and more than `K` non-zero digits,
with position in `(Y, RY]` (`many_digits`). For every real `ξ` and `1 < β < (s-1)R/s`: at most `K`
digit changes (non-zero digits) in one late window put `ξ` within `P exp(-βY)` of `G⁻¹ℤ` (of `ℤ`),
`G = ∏(p_i - 1)`, `P = max p_i`, uniformly in `ξ` (`uniform_digits`). No effective threshold.

## TwoPrimesThreeBases (axioms: TwoPrimesAxioms38)

Three pairwise coprime bases at the ratio `3/2`, elementary, no hypothesis beyond the stated ones.
For `Y ≥ 2 log p_i` there is `ξ` with an empty window `(Y, 3Y/2]` and truncations not all equal
exactly when a certain non-zero integer vector `M` satisfies `∑ M_k P_k = 0` and explicit bounds
(`small_relation_iff`), and then `M_k = (β_i - β_j) P_i P_j` (`relation_of_empty`).

## TwoPrimesInfOften (axioms: TwoPrimesAxioms41)

Three pairwise coprime bases at most `Pm`, elementary, no hypothesis beyond the stated ones. With
`P_i(Y) = p_i^⌊Y / log p_i⌋`: if `0 ≤ a` and `2 Pm² a² < 1`, there are arbitrarily large `Y` at which every
integer relation `r ≠ 0` with `∑ r_i P_i(Y) = 0` has an entry larger than `a exp(Y/2)` in modulus
(`frequently_no_short_relation`).

## TwoPrimesBlockRelation (axioms: TwoPrimesAxioms40)

Any number `s ≥ 2` of pairwise coprime bases at most `Pm`, elementary. For `D ≠ 0`, `A > 0` and `0 ≤ L` with
`L Pm < 1`: if `∑ t_i P_i(Y) = D` can be solved with `|t_i| ≤ L exp(Y/(s-1))` at every `Y` in
`[A, sA/(s-1)]`, then for every `ε > 0` some `Y` in this block has a relation `r ≠ 0` with
`|r_i| ≤ ((1 + Pm) L + ε) exp(Y/(s-1))` (`short_relation_in_block`).

## TwoPrimesGaps (axioms: TwoPrimesAxioms42)

Three pairwise coprime bases at most `Pm`, elementary, notation as in `TwoPrimesInfOften`. If `0 ≤ a`,
`2 Pm² a² < 1` and `0 ≤ A`, then some `Y` in `[A, 2A]` has no integer relation `r ≠ 0` with
`∑ r_i P_i(Y) = 0` and all `|r_i| ≤ a exp(Y/2)` (`short_height_in_block`). No largeness of `A` is needed.

## TwoPrimesExactRelations (axioms: TwoPrimesAxioms43)

Elementary, no hypothesis beyond the stated ones.
`exact_phase`: weights `w` without a common divisor, `h - 1` independent integer rows annihilating `w`,
positive `J` with `c Σ_j |R_ij|/J_j < 1`: if every `J_j ‖w_j θ‖ < c`, there is an integer `z` with
`J_j |w_j| |θ - z| < c` for every `j`.
`bridge`: a non-singular integer matrix whose rows `d` satisfy `Σ d_j w_j ≡ 0 (mod u)` carries over to every
real `θ` with `‖θ‖ > 1/10`: some `J_j ‖w_j θ‖ ≥ c` or `J_* ‖u θ‖ ≥ c`, under the stated size conditions.
`exact_range`: for prime-square digit weights of two primes with `h - 1` independent exact relations, every
target `t` with `12 |t| ≤ ⌈H⌉`, `H = 4 S A_*/D`, has an integer `k` with `|k| < ⌈H⌉` whose distances at all
levels, for `k` in the base `q` and `k - t` in the base `p`, are at most some `δ < 4S/D`.

## TwoPrimesExactPrice (axioms: TwoPrimesAxioms44)

Elementary, no hypothesis beyond the stated ones. For `h ≥ 2` weights `w` without a common divisor, positive
`J` and `h - 1` independent integer rows `R` annihilating `w` with every `Σ_j |R_ij|/J_j ≤ η`:
`√(Σ_j (J_j w_j)²) / Π_j J_j ≤ η^(h-1)` (`exact_price`). The determinant of the lattice of the vectors
`(z_j/J_j)` with `Σ w_j z_j = 0` is not formalized.

## TwoPrimesGrid (axioms: TwoPrimesAxioms45)

Elementary, no hypothesis beyond the stated ones. For pairwise coprime bases `p_i`, at least two of them, and
`G = Π (p_i - 1)`: `gcd_i ((p_i - 1) p_i^(n_i))` divides `G` (`gridGcd_dvd`); for `p_i ≥ 2`, `2 G ≤ 2^L` and all
`n_i ≥ L` it equals `D_* = gcd_i ((p_i - 1) p_i^L)` (`gridGcd_stable`); and no number `j / D_*` has a digit change,
in any of the bases, at a place `k` with `k log p_i > L log P`, where `P` bounds the bases
(`no_change_of_mem_grid`). This is the statement on the number `D_*` in part (a) and the first sentence of part
(b) of the proposition on the smaller set of fractions. That the approximation theorem holds with `D_*^(-1) ℤ`,
and the minimality of that set among closed sets, are not formalized.

## TwoPrimesWindow (axioms: TwoPrimesAxioms46)

Elementary, no hypothesis beyond the stated ones; coprimality of the bases is not used. For bases `p_i ≥ 2`,
`s ≥ 2` and `P_i(y) = p_i^⌊y/log p_i⌋`: a relation `Σ r_i P_i(y) = 0` carried to a height `z ≥ y` by
`r'_i = r_i Π_(k≠i) (P_k(z)/P_k(y))` is a relation at `z`, with the vector `(r_i P_i)` multiplied by a non-zero
number (`carry_isRelation`, `carry_physical`); it has the stated size (`carry_bound`); and if relations at
heights of `[z - Δ, z]`, each at most `a e^(y/(s-1))`, have linearly independent vectors `(r_i P_i(y))`, then
there are as many independent relations at `z`, each at most `a C e^(s(s-2)Δ/(s-1)) e^(z/(s-1))`, where `C`
bounds the products `Π_(k≠i) p_k` (`window_independent`). This is the carrying step and part (a) of the
proposition on short relations in windows. Its parts (b) and (c) are not formalized.

## TwoPrimesTwoBases and TwoPrimesTwoDichotomy (axioms: TwoPrimesAxioms47)

Elementary and topological; no hypothesis beyond the stated ones. For coprime bases `p < q`, a real number and
positions `k log l` of the places:

- `change_in_window`, `eventually_change`: if `h >= 1`, `p - 1` divides `h q^a`, `q - 1` divides `h p^b` and
  `h (1 + 1/q) < sqrt p`, then for large `Y` (for irrational numbers) one of the two bases has a digit change with
  position in `(Y, 2Y]`; `change_in_window` gives the explicit condition on `Y` and on the distance of the number
  from the fractions with denominator `(p - 1)(q - 1)`. `change_two_three` is the case of the bases 2 and 3.
- `all_or_nothing`: let `Λ I` be the set of limits of `q^(-m) mod p^n`, divided by `p^n`, along pairs with
  `n log p - m log q` tending into `I`. If one `Λ I` with `I` compact has an interior point, every window of
  positive length gives the whole circle.
- `generic`: in that case generic numbers have, for every `g > 0` and arbitrarily large `Y`, no non-zero digit in
  `(Y, 2Y]` and an empty interval `(Y, 2Y - g]`.
- `sparse`: if no `Λ I` has an interior point, then for every `g >= 0` the irrational numbers with arbitrarily late
  intervals `(Y, 2Y - g]` without digit changes form a nowhere dense set.

## TwoPrimesTwoExact and TwoPrimesTwoConverse (axioms: TwoPrimesAxioms48)

Elementary and topological; no hypothesis beyond the stated ones. For digits `d <= p-1`, `e <= q-1` put
`theta = d/(p-1)`, `phi = e/(q-1)`. A pair of coprime bases `p < q` is `Separating` if for all large `n, m` every
positive `nu` with `nu - theta q^m + phi p^n` an integer satisfies `theta + (1-phi)/q <= nu sqrt p` and
`theta/p + (1-phi) <= nu sqrt q`.

- `change_of_separating`: for a separating pair and an irrational number, one of the two bases has a digit change
  with position in `(Y, 2Y]` for all large `Y`.
- `not_meagre_of_not_separating`: if the pair is not separating and every window `Λ p q [c,d]` (see
  TwoPrimesTwoDichotomy) is the whole circle, the irrational numbers with arbitrarily late intervals `(Y, 2Y]`
  without digit changes are not a meagre set.

## TwoPrimesTwoGap (axioms: TwoPrimesAxioms49)

One hypothesis beyond the stated ones: `EvertseHyp (p*q)`, Corollary 1 of J.-H. Evertse, On sums of S-units and
linear recurrences, Compositio Math. 53 (1984), for sums of at most four terms and the primes dividing `pq`. It is
not proved here.

- `gap`: for coprime bases `p < q` and `g >= 0` there is `C` and for every `eps > 0` a `Y0` such that if
  `Y0 <= Y1 < Y2`, the number is farther than `exp (g - 2 Y1)` from the fractions with denominator
  `(p-1)(q-1)`, and neither base has a digit change with position in `(Y, 2Y - g]` for `Y = Y1, Y2`, then
  `Y2 <= Y1 + C` or `Y1 / eps <= Y2`.

## TwoPrimesTwoWindow (axioms: TwoPrimesAxioms50)

No hypothesis beyond the stated ones.

- `window_denominator`: for coprime bases `2 <= p < q`, `N >= 1`, `M >= N^2` and `d >= 1` with `p d <= M` there
  is `V` between `N` and `M` at which, with `n = log_p V`, `m = log_q V` (rounded down) and `u q^m = 1`
  modulo `p^n`, the number `d u / p^n` has a distance at least `1/(q+1)` from every integer.

## TwoPrimesTwoSpread (axioms: TwoPrimesAxioms51)

No hypothesis beyond the stated ones.

- `two_points_not_in_arc`: with the notation of `TwoPrimesTwoWindow`, if `p^a q^b >= 2` and `M` is large
  enough for `d (p^a q^b - 1)`, then at some `V` between `N` and `M` the numbers `d x` and `d p^a q^b x`
  (`x = u / p^n`) do not both lie, modulo 1, in one arc of length less than `1 / (q + 1)`.

## TwoPrimesShortBlock (axioms: TwoPrimesAxioms52)

Both theorems take the theorem of Evertse on sums of S-units as the hypothesis `EvertseUpTo N M`
(Corollary 1 of the 1984 paper, for at most `M = s + 1` terms and the primes which divide the product `N`
of the bases).  That theorem itself is not formalized.  The hypothesis is meant for positive `N`, as here;
for `N = 0` it would be false.

- `no_small_solution`: for `s >= 2` bases `p_i >= 2` (coprimality is not used), `D != 0` and `eta > 0`, for all
  large `Y` there are no integers `t_i` with `sum t_i P_i(Y) = D` and `|t_i| <= exp ((1/(s-1) - eta) Y)`.
- `short_relation_in_short_block`: for pairwise coprime bases at most `Pm`, `D != 0`, `L >= 0`, `theta > 0` and all
  large `A`: if the equation `sum t_i P_i(Y) = D` has a solution with `|t_i| <= L exp (Y/(s-1))` at every `Y` in
  `[A, (1+theta) A]`, then for every `eps > 0` some `Y` there has a non-zero relation with all entries at most
  `((1+Pm) L + eps) exp (Y/(s-1))`.

## TwoPrimesTwoLimits (axioms: TwoPrimesAxioms53)

No hypothesis beyond the stated ones.  For coprime `2 <= p < q`, `x p q n m` is the class modulo 1 of
`u / p^n` with `u q^m = 1` modulo `p^n`, and `limitSet p q I` is the set of limits of `x p q n m` along pairs
with `n, m -> infinity` for which `n log p - m log q` tends to a point of `I`.

- `not_subset_arc`: for `d >= 1`, `eta > 0` and `I = [-log p - eta, log q + eta]`, the set `d * limitSet p q I`
  is not contained in a closed arc of length less than `1 / (q + 1)`.
- `limitSet_infinite`: `limitSet p q [alpha, beta]` is infinite whenever `alpha < beta`.

## TwoPrimesGapsBlock (axioms: TwoPrimesAxioms54)

It takes the theorem of Evertse for three terms as the hypothesis `EvertseUpTo N 3` of `TwoPrimesShortBlock`,
with `N` the product of the three bases.

- `short_height_in_short_block`: for three pairwise coprime bases at most `Pm`, `a >= 0` with
  `2 Pm^2 a^2 < 1`, every `theta > 0` and all large `A`, some `Y` in `[A, (1+theta) A]` has no non-zero relation
  with all entries at most `a exp (Y/2)`.

## TwoPrimesBeyondGolden (axioms: TwoPrimesAxioms55)

One cited theorem is the hypothesis `Matveev`: E. M. Matveev's lower bound for a non-zero linear form in three
logarithms of positive rationals whose logarithms are linearly independent over the rationals, in the form
quoted as Theorem 3.1 of Mignotte and Voutier, arXiv:2205.08899, where the size of the coefficients is measured
against the first height.  It is not formalized.  The bound for two logarithms of coprime integers which is also
needed is derived from it.

- `bakerTwo_of_matveev`: for coprime `b, c >= 2` there is `kappa > 0` with
  `|x log c + y log b| >= (e max (|x|, |y|))^(-kappa)` for all integers `x, y` not both `0`.
- `beyond_golden`, `beyond_golden_DC`, `beyond_golden_NZ`: for coprime `p, q >= 2` there is `lam` with
  `1 < lam < (1 + sqrt 5) / 2` such that for every `delta > 0` there is `C` with the following property.  For every
  irrational `xi` at distance at least `delta` from `Z / ((p-1)(q-1))` and every `n >= 1`, the number of digit
  changes among the first `n` digits in the base `p` plus that in the base `q` is at least
  `log n / log lam - C`, and the same holds for the numbers of non-zero digits.  The statement that `lam` and `C`
  can be computed is not formalized.

## TwoPrimesSeveralGolden (axioms: TwoPrimesAxioms56)

Any number `s >= 2` of pairwise coprime bases `l t >= 2`.  Let `lam0 > 1` with `lam0 ^ s = lam0 + 1`
(`root_exists` gives it) and `G` the product of the numbers `l t - 1`.

- `several_elem`, `several_elem_digits`: no hypothesis beyond these.  For every `delta > 0` there is `C` such
  that for every irrational `xi` at distance at least `delta` from `Z / G` and every `n >= 1`, the sum over the
  bases of the numbers of digit changes among the first `n` digits is at least `log n / log lam0 - C`, and the
  same holds for the numbers of non-zero digits.
- `several_golden`, `several_golden_digits`: with the hypothesis `Matveev` of `TwoPrimesBeyondGolden`, the same
  holds with a number `lam`, `1 < lam < lam0`, in place of `lam0`.
- That `lam` and `C` can be computed is not formalized.  The constants in the proof of the growth differ from
  those of a hand proof (the sum of `s` consecutive gaps is bounded by `s` times one gap).

## TwoPrimesThreeRatio (axioms: TwoPrimesAxioms57)

One cited theorem is the hypothesis `UnitBound S C`: for non-zero rationals `a, b` and `S`-units `x, y` with
`a x + b y = 1`, `max (h x) (h y) < C max (h a) (h b) 1` with `h` the logarithmic height.  This is the theorem
of Gyory and Yu (Acta Arithmetica 123 (2006), Theorem 1) over the rationals, which gives an explicit `C`.
It is not formalized, and the explicit value of `C` is not part of the module.

- `three_ratio`, `three_ratio_digits`: three pairwise coprime bases `l i >= 2`, `S` the primes of their product,
  `C >= 0` with `UnitBound S C`, `P` any bound for the bases, `G` the product of the numbers `l i - 1`.  For every
  real `xi` and every `Y >= 2 (C+1) log (2 G P)` with `xi` at distance at least `exp (-Y)` from `Z / G`, some
  base has a digit change with position in `(Y, (2 - 1/(2 (C+1))) Y]`, and some base has a non-zero digit there.

## TwoPrimesNoCommonPrime (axioms: TwoPrimesAxioms58)

Bases `l t >= 2` which need not be coprime in pairs.  No theorem is assumed as a hypothesis.  `Lc l` is the
least common multiple of the numbers `l t - 1`.

- `count_lower`, `count_lower_digits`: `s >= 2` bases, no prime dividing all of them, `kappa > 1` with
  `kappa^s = kappa^(s-1) + 1` (existence: `root_exists`).  For every `delta > 0` there is `C` such that for every
  irrational `xi` at distance at least `delta` from `Z / Lc l` and every `n >= 1` the digit changes among the first
  `n` places of all the bases number at least `log n / log kappa - C`, and so do the non-zero digits.  That `C`
  can be computed is not formalized.
- `residual_of_common_prime`: if one prime divides all the bases and `f` tends to infinity, then the real numbers
  for which both sums are at most `f n` for arbitrarily large `n` form a residual set.
- `merge_window`, `merge_window_digits`: `T` is a binary tree with bases at the leaves whose greatest common
  divisor is `1`, `R` bounds the number `rho(A, B)` of each of its nodes, `P` bounds the bases.  For every real `xi`
  and `Y >= 0` with `xi` at distance at least `exp (-Y)` from `Z / Lc l`, some base at a leaf has a digit change,
  and some base a non-zero digit, with position in `(Y, R Y + log (2 P Lc l)]`.  The existence of such a tree,
  the least cost `rho_*` and numerical examples are not formalized.

## TwoPrimesExactRatio, TwoPrimesExactTree (axioms: TwoPrimesAxioms59)

Bases `l t >= 2` with no prime dividing all of them.  `lam l A` is the sum over the primes `r` of the bases of
`min_(i in A) v_r(l i) / log (l i)` times `log r`.  `Empty l xi Y Z`: every place `k` of every base with position
in `(Y, Z]` has `a_k = a_(k+1) = 0`.

- `multiples_near`: if the points `t x`, `1 <= t <= K`, miss an arc, `x` is close to a fraction with a bounded
  denominator.
- `residual_of_split`: `A`, `B` cover the bases, each with a common prime, and `R < lam A + lam B`.  Then the
  `xi` with arbitrarily large `Y` and `(Y, R Y]` empty form a residual set.  Hypothesis: `EvertseCor1`, the
  theorem of Evertse (Compositio Math. 53 (1984), Corollary 1), which is not formalized.
- `never_empty_at`: for a tree of merges with node numbers at most `R` and bases of greatest common divisor `1`,
  and `xi` not an integer, `(Y, R Y]` is not empty for large `Y`.  No cited theorem.
- `split_le`: such a tree has `R >= lam A + lam B` for every such `A`, `B`.
- `products_exact`: for pairwise coprime increasing `q` and the bases `prod_(j != i) q j` there are a tree with
  node numbers at most `1 + log (q last) / log (p 0)` and a split with exactly this value.
- The least cost over all trees is not defined in Lean; the statements are for every tree.

## TwoPrimesTreeRatio (axioms: TwoPrimesAxioms60)

`rhoS l A B` is the number of two sets of bases; `rhoStar l` is the least bound for the node numbers of a tree of
merges whose leaves have no common prime (`Family l`: at least one base, all at least 2, no prime dividing all).

- `block_or_pair`, `partition_le`: the lower bound given by a partition into sets with a common prime.
- `tree_or_stable`: for every `t`, a tree with node numbers at most `t`, or such a partition with all `rho > t`.
- `closure_unique`: a partition made by trees with node numbers at most `t` and with all `rho > t` is unique.
- `rhoStar_attained`, `one_lt_rhoStar`, `rhoStar_le_two`, `minimax`.
- `window_at_rhoStar`, `never_empty_rhoStar`, `split_le_rhoStar`: the statements on the ratio with `rhoStar`.
- `exact_ratio` (hypothesis `EvertseCor1` for its second part), `products_rhoStar`, `example_6_10_15`.
- `never_empty_two_coprime`: for coprime `p, q` and a non-integer `xi`, `(Y, 2 Y]` is not empty for large `Y`.
- The running of the greedy rule as an algorithm and the estimate with approximate values are not formalized.

## TwoPrimesCompletions (axioms: TwoPrimesAxioms61)

Statements which the earlier modules left out.

- `count_lower_explicit`: the lower bound for bases with no common prime with the constant
  `s + log (B / log m) / log kappa`, `B = max 1 (log (P / delta)) + log (2 P L)`, `m` at most every base,
  `P` at least every base, `L` the least common multiple of the bases less one.
- `Run`, `greedy_invariant`, `greedy_step_exists`, `greedy_reaches`, `greedy_optimal`: the rule which joins two
  sets with least `rho`, as a procedure with any choice among ties.
- `ApproxRun`, `approx_run`, `approx_final`, `approx_reaches`: the rule with lower and upper bounds of width `eps`;
  `L` is the largest over the steps of the least lower bound (the first step starts it).
- `finest`, `rhoStar_pairwise_coprime`, `early_stop_235`.
- `pair_rho`, `pairs_6_10_15`, `rhoStar_6_10_21`, `decimals_6_10_15`, `decimals_6_10_21`, `kappa_decimals`.
- `products_bounds`: two bounds for the least cost for products of numbers in `[Q, 2 Q]`.
- `three_ratio_many`: `K + 1` marks in `(Y, R0^(K+1) Y]`, with the `S`-unit bound as a hypothesis (`UnitBound`).
- The counts of arithmetic operations are not formalized.

## TwoPrimesExplicit (axioms: TwoPrimesAxioms62)

- `GYOriginal`, `gy_unitBound`, `three_ratio_gy`: the theorem of Gyory and Yu over the rationals in its original
  form (`sigma = |S| + 1`, factor `sigma^(2 sigma + 3.5) 2^(7 sigma + 27) log (2 sigma)`, maximum with `pi`) as a
  hypothesis implies the bound with `1` and `C_S = (16 sigma)^(2 (sigma + 3)) P_S (1 + ln* R_S / ln* P_S) R_S`
  when `|S| >= 3`, and with it the ratio below two for three pairwise coprime bases.
- `several_elem_explicit`: the elementary bound for pairwise coprime bases with its constant.
- `several_golden_explicit` (hypothesis `Matveev`): `mu` and `T0` depend only on the bases, and the constant of
  the bound is an explicit expression in them and the lower bound for the distance.  Values of `mu` and `T0` are
  not computed.
- `window_explicit`, `never_empty_explicit`, `two_coprime_explicit`: explicit heights.
- `third_join_235`.

## TwoPrimesMinima (axioms: TwoPrimesAxioms63)

Proposition `prop:minima` of TwoPrimesIV (heights without `s - 2` short relations among the powers) with the
explicit value stated after it.  No theorem is assumed.  `Short p Y L` says that there are `s - 2` linearly
independent relations with entries at most `L`.

- `block_explicit` (`s >= 4`): the interval `[A, (s-1) A]`, for every `A` above the two explicit bounds.
- `block_theta` (`s >= 4`): the interval `[A, (s-2+theta) A]` for every `theta > 0` and all large `A`.
- `block_three` (`s = 3`): `[A, 2 A]` for every `A >= 0`, from `TwoPrimesGaps`.
- `frequently` (`s >= 3`): such heights are arbitrarily large, which is the statement on the upper limit.

## TwoPrimesFlag, TwoPrimesCommonGrid, TwoPrimesCommonWindows, TwoPrimesMoreChanges, TwoPrimesManyForms, TwoPrimesManyProduct, TwoPrimesManyEstimate, TwoPrimesManyChanges, TwoPrimesManyDigits, TwoPrimesNoCommonMany (axioms: TwoPrimesAxioms64)

The critical ratio for several bases, with the subspace theorem as a hypothesis.

**The hypothesis.** `SubspaceThm S`: for a finite set `S` of primes, every number `k >= 2` of variables, `k`
linearly independent rational linear forms at infinity and at each prime of `S`, and every `eps > 0`, the integer
points with product of the absolute values of the forms below `max |z_i|^(-eps)` lie in finitely many proper
subspaces.  It is the theorem of Schmidt and Schlickewei restricted to integer points and rational forms.  It is
stated for `k >= 2` only: in one variable the same words would be false.  It is not proved here.

`Above l R`: for every division of the bases into `k >= 2` blocks, the sum of the numbers `lambda` of the blocks
minus `lambda` of all the bases is less than `(k - 1) R`; that is, `R` is above the critical ratio.
`exists_above` shows that `R = 3` always is.

**What is proved.**

- `generic_span`, `form_bound`: the choice of a family with generic linear relations and the estimate the
  subspace theorem gives on it.
- `flag`: the lemma on partitions (Lemma 6.12 of the article TwoPrimesV) for the single bases.
- `all_equal`, `window_changes`, `window_nonzero`: above the critical ratio, from a height on which does not
  depend on the number, an empty window comes from the common grid (Theorem 6.16 (a)).
- `more_marks`, `more_changes`, `more_nonzero`: at most `K` changes, or non-zero digits, in `(Y, R Y]` put the
  number within `P e^(-beta Y)` of the common grid at the height `R Y` (Theorem 6.17; Theorem 6.13 when no prime
  divides all the bases).
- `many_changes_of_exponent`, `many_nonzero_of_exponent`, `dc_ratio_atTop`, `nz_ratio_atTop`: Corollary 6.18, with
  the exponent hypothesis in the form `c q^(-mu) <= |xi - z/q|` for all `q >= 1`, `mu >= 0`, `mu lambda < 1`.
- `gAll_eq_one`, `many_changes_irrational`, `many_nonzero_irrational`, `dc_ratio_irrational`,
  `nz_ratio_irrational`: for bases with no prime dividing all of them, every irrational number (Theorem 6.11 (a)
  and Corollary 6.14).

**Not formalized.** Theorem 6.11 (b) and (c), Theorem 6.15, Theorem 6.16 (b) and (c) (genericity and Hausdorff
dimensions), Lemma 6.12 for blocks of several bases, and the finite computations.

## TwoPrimesEqualCuts, TwoPrimesTailDigits (axioms: TwoPrimesAxioms65)

Numbers which are not very well approximable (Theorem 6.19 and Lemma 6.20 of the article TwoPrimesV), with the
subspace theorem `SubspaceThm` as a hypothesis.

- `equal_cuts`: above the critical ratio, at most `K` marks in `(Y, R Y]` force the approximations of all the bases,
  cut at some height of that window, to be one and the same number.
- `chain` (Lemma 6.20): if a high power of a prime divisor of the base divides an integer with small signed digits,
  then it has many non-zero digits near the bottom.  Stated with the natural number `tau` in the place of the
  article's constant, and with a separate top term `M p^n`.
- `tail_marks`, `tail_changes`, `tail_nonzero`: if two bases are multiplicatively independent (`lamAll l < 1`) and
  `c q^(-mu) <= |xi - z/q|` for all `q >= 1`, then for every `K` and all large `Y` the interval
  `(Y/(4 max(mu,1)), R Y]` holds more than `K` changes, and more than `K` non-zero digits.
- `tail_dc_ratio`, `tail_nz_ratio`: the numbers of changes and of non-zero digits among the first `n` digits,
  divided by `log n`, tend to infinity.

The two examples after Theorem 6.19, which show that its assumptions cannot be left out, are not part of these
modules.

`equal_cuts` is Lemma 6.21 of the present text of the article (the cuts of all the bases are equal at some height).
The extension of Theorem 6.19 to rationals whose denominators are composed of given primes is not formalized either.

## TwoPrimesAllHeights (axioms: TwoPrimesAxioms66)

A bound of order `log n` for all large `n` (Theorem 6.22 of the article TwoPrimesV).  **No theorem is assumed.**

- `chain_real`: the lemma on expansions with a real constant `tau`.
- `marks_of_common`: a number which is a cut of all the bases has at least `log log(denominator) / log tau - C` marks.
- `empty_equal`: for two multiplicatively independent bases (`lamAll l < 1`) and `R > 2 - lambda`, an empty window
  makes the two cuts at its beginning equal.
- `all_heights_changes`, `all_heights_nonzero`: if `exp(-M (log h)^A) <= |xi - z/h|` for all `z` and all `h >= h0`,
  `A >= 1`, `M > 0`, then the numbers of digit changes, and of non-zero digits, of the two bases among the first `n`
  places are together at least `log n / max(A log tau, log R) - C` for all `n >= 1`.  `tau` is any real number above
  `1` with `log l <= (tau - 1) v_r(l) log r` for the bases `l` and their prime divisors `r`.

That the constant `C` can be computed is not part of the formal statements.  The reduction of the article's question
on bases with a common factor (Proposition 6.23) is not formalized.

## TwoPrimesDimension (axioms: TwoPrimesAxioms67)

The upper bounds for the Hausdorff dimensions in Theorems 6.11 (c), 6.15 and 6.16 (c) of the article TwoPrimesV,
for all bases and every `R > 1`, with the subspace theorem `SubspaceThm` as a hypothesis.  The bound is
`ENNReal.ofReal (E / R)` for any `E` with `sum of lambda over the blocks - (k - 1) R <= E` for every division of
the bases into `k >= 1` blocks, so for `E = E(R)`.

- `dimH_le_of_covers`: coverings by `C e^(a M)` intervals of radius `D e^(-b M)` give dimension at most `a / b`.
- `separated`: two families of approximations whose entries differ little have first entries which are equal or
  `e^(-(E + eta) Y)` apart.
- `dim_few_changes`, `dim_few_nonzero`: the set of the numbers with, for every `eps > 0`, arbitrarily late windows
  `(Y, R Y]` holding at most `eps Y` changes (non-zero digits).  This is the set `Z` of Theorem 6.15.
- `dim_empty_changes`, `dim_empty_nonzero`: arbitrarily late empty windows.

Not formalized: the lower bounds for these dimensions (they use the mass transference principle) and the genericity
statements, Theorems 6.11 (b) and 6.16 (b).

## TwoPrimesLattice, TwoPrimesFlagBlocks, TwoPrimesCover, TwoPrimesLowerDim (axioms: TwoPrimesAxioms68)

Genericity and the lower bounds for the dimensions: Theorems 6.11 (b), (c) and 6.16 (b), (c) of the article
TwoPrimesV, for all bases and `R > 1`.  Hypotheses: the subspace theorem `SubspaceThm`, and for the dimensions the
mass transference principle `MassTransference` of Beresnevich and Velani, stated for balls on the line and
`r^d`, `0 < d < 1`.  Neither is proved here.

- `covering`: a lattice `T Z^m` without non-zero points of maximum norm below `lam` is within
  `C |det T| / lam^(m-1)` of every point.  The article takes this from Minkowski's second theorem; here it is
  proved from the first one (successive minima and an ellipsoid).  No hypothesis.
- `flag_blocks`: Lemma 6.12 for blocks of several bases.
- `block_cover`: the covering step of the proof.
- `generic_empty`: if `E > lambda` of all the bases, the numbers with arbitrarily late windows of zero digits,
  farther than `P e^(-R Y)` from the common grid at the height `Y` (`farSet`), form a residual set.
- `dim_far`: the irrational numbers of that set have dimension exactly `E / R`.
- `dim_empty_eq_changes`, `dim_empty_eq_nonzero`: in every case the numbers with arbitrarily late windows without
  changes (without non-zero digits) have dimension exactly `E / R`.

Here `E` is the greatest element of `valuesE l R`, the numbers `sum of lambda over the blocks - (k - 1) R`.
With these modules all parts of Theorems 6.11 and 6.16 and Lemma 6.12 are formalized, up to the stated hypotheses.
The lower bound in Theorem 6.15 follows from that for empty windows, which its set contains; this step is not
written out as a separate statement.

## TwoPrimesSmallSol, TwoPrimesIntervalHyp, TwoPrimesCount*, TwoPrimesRate (axioms: TwoPrimesAxioms69)

A bound of higher order than `log n`: a form of Theorem 6.25 and Corollary 6.26 of the article TwoPrimesV
(Subsection 6.11).

Hypothesis: `IntervalThm`, a weakened form of the interval theorem of Evertse and Ferretti (Theorem 2.3 of
arXiv:1008.2340) over the rationals and for integer points. It is not proved here. How it differs from the
published theorem is described at the head of `TwoPrimesIntervalHyp`; that it follows from that theorem is not
formalized.

- `kernel_small`, `solve_small` (`TwoPrimesSmallSol`): integer equations with bounded entries have solutions with
  bounded entries. No hypothesis.
- `step` (`TwoPrimesCountMain`): one step of the descent of subspaces, with the sizes of its equations.
- `counted` (`TwoPrimesCounted`): for `R` above the critical ratio, `beta < R` and every `K` there are at most
  `exp(C (K+2) log (K+2))` numbers `y` such that, for `Y >= exp(C (K+2)^2)` outside all `[y, C (K+2)^3 y)`, for
  every `xi` with at most `K` marks in `(Y, R Y]` there is `c` in `[Y, R Y]` at which the cuts of all the bases
  are one number `T`, with `|xi - T| <= P exp(-beta Y)`.
- `dc_rate`, `nz_rate` (`TwoPrimesRate`): if no prime divides all the bases and `xi` is irrational, the digit
  changes (non-zero digits) of all the bases up to the place `n` number at least
  `c log n log log n / log log log n` from some place on, with `c > 0` depending on the bases only.

Differences from the article: the statements do not say that `C`, `c` or the place can be computed.
Not formalized: Corollary 6.27, the statements on signed digits, and the case of one base.

## TwoPrimesCountedDigits (axioms: TwoPrimesAxioms70)

- `counted_dc`, `counted_nz`: Theorem 6.25 of the article TwoPrimesV for digit changes and for non-zero
  digits, with `IntervalThm` as a hypothesis and without the statement that `C` can be computed.

## TwoPrimesReached, TwoPrimesPairTest (axioms: TwoPrimesAxioms71)

- `reached_dim` (`TwoPrimesReached`, with `TwoPrimesReachedEngine`, `...Lower`, `...Upper`): Theorem 6.39 of the
  article TwoPrimesV.  For any targets, if for arbitrarily large heights some number solves the inequalities with
  half of the constant, then the numbers which solve them with the constant for arbitrarily large heights have
  Hausdorff dimension `E / R`, and form a residual set when `E > 0`.  The hypotheses `SubspaceThm` and
  `MassTransference` are those of the earlier modules.
- `reached_upper`: the upper bound `E / R`, for all targets, with `SubspaceThm` only.
- `pair_test` (`TwoPrimesPairTest`): the exact test for two bases, with no hypothesis.

Differences from the article: the heights where the exponents are constant are handled by covering each interval
`[M, M + 1)` by at most `3 ^ s` choices of exponents, and the lower bound uses the mass transference principle
instead of the nested construction of the text.  Not formalized: Propositions 6.38, 6.40, 6.41, 6.43, 6.44 and
6.46, Corollaries 6.42, 6.45, 6.48 and 6.50, Theorems 6.47 and 6.49, and the rest of Subsection 6.12.

## TwoPrimesWindowRoom, TwoPrimesCornerRational, TwoPrimesUnionRoom, TwoPrimesPerBaseTwo, TwoPrimesPairsValue (axioms: TwoPrimesAxioms72, TwoPrimesAxioms73)

Elementary parts of the article TwoPrimesVI.  All use the standard axioms of Lean only, and no cited theorem.

- `room_left_end`, `room_left_end_pos` (`TwoPrimesWindowRoom`): the corollary on windows.  If the least largest
  error `m` of a stretch satisfies `m <= C e^{-(R-1) Y}` at a height `Y`, then the room `C - e^{(R-1) a} m` at the
  left end `a` is at least `C (1 - e^{-(R-1)(Y-a)})`, and at least the positive number `C (1 - e^{-(R-1) eta})` when
  `a + eta <= Y`.
- `cornerF_lt_max`, `corner_dichotomy`, `free_base` (`TwoPrimesCornerRational`): the elementary parts of the
  proposition on rational targets at the corner.  `cornerF mu delta = e^{mu delta} + e^{(mu-1) delta}` is strictly
  below the larger of its end values on the open interval (the strict endpoint-maximum inequality, proved from the
  convexity of the exponential; not a statement of strict convexity).  For a sequence of offsets dense in the interval
  (a hypothesis) the critical constants `k / F(delta_n)` satisfy: if `C <= k / M` no stretch has a solution, and if
  `k / M < C` there are arbitrarily late stretches whose room is at least `(C - k / M) / 2`.  `free_base`: if `P` is
  coprime to `g`, some `k` makes `P (x + k / g) - theta` at most `1 / (2 g)` from an integer (the third base is free).
- `union_room`, `union_room_exponent`, `finest_value` (`TwoPrimesUnionRoom`): the computation of the rule of
  joining in the example with the room of a union (three sets, rates `c, c, b`, and `e` for `A_1 u A_2`, with
  `delta < c <= e <= b < omega`): the partition which joins `A_1` and `A_2` beats the finest one by `c - delta`, the
  two other joins and one set have a smaller value, the finest partition of `{A_1 u A_2, A_3}` is then strictly the
  best, and the exponent is `omega - e`; and the value `E - (sum c - max c)` of the finest partition when no joining
  happens.

- `perbase_two_finest`, `perbase_two_value`, `perbase_two_dim` (`TwoPrimesPerBaseTwo`): the corollary on a different
  ratio for each base, for two coprime bases: the value of the finest partition is `2 - min R1 R2`, `V = max (2 - min R1 R2) 0`,
  and the algebraic simplification `V / R_* = (2 - R1) / R2` for `R1 <= R2 < 2` (not the theorem on the Hausdorff
  dimension itself).  `perbase_two_general`, `perbase_two_general_quot`: for two bases with any `lambda` of the pair,
  `V = max (2 - min R1 R2) lambda` and the quotient `max (2 - R1) lambda / R2` for `R1 <= R2` (arithmetic only).

- `pairs_join_two_negative`, `pairs_finest`, `pairs_value`, `rates_quotient`, `split_pair_raises`, `two_mixed`,
  `one_mixed_zero`, `one_mixed_positive` (`TwoPrimesPairsValue`): the arithmetic of the three pairs: a partition which
  joins two pairs has a negative value when `lambda <= 1 < R`, `V = max 0 (E - (c1+c2+c3 - max c_j))`, the quotient
  `delta / (R + max a_j)` of the corollary on rates, and the inequalities of the lemma on the maximiser (splitting a
  pair, two or more mixed sets, one mixed set with `lambda = 0`, the final numerical margin).  The logarithms
  `lambda` of the pairs enter only as hypotheses; the numerical values of the table are not computed.

- `overlap_length`, `centre_distance`, `radius_eq`, `shift_eq` (`TwoPrimesTwoRatio`, axioms: TwoPrimesAxioms74): the
  elementary steps of the exact test for two bases with two ratios: two intervals of radii `r1`, `r2` with centres at the
  distance `d` overlap in `min (2 r1) (2 r2) (r1 + r2 - d)` (for all reals), the distance of the centres is `|k - u| / M`,
  the radii are `a e1 / M`, `b e2 / M`, and the shift by `(b, a)` moves by `1 / g'`.

- `odd_steps`, `circuit_equation`, `circuit_odd`, `circuit_dvd`, `circuit_le` (`TwoPrimesCircuit`, axioms: TwoPrimesAxioms75): item (c) of the
  question on 2^L - 3^A: k odd steps n -> (3n+1)/2 give 2^k (x_k + 1) = 3^k (n + 1); a circuit satisfies n (2^(k+l) - 3^k) = 3^k - 2^k;
  D = 2^(k+l) - 3^k is odd for k + l >= 1, divides 2^l - 1, and D <= 2^l - 1 for l >= 1. odd_steps_fin is the finite-run version. circuit_ratio_bound: from D <= 2^l - 1 and 2^(k+l) <= 2*3^k, 2^k 2^(k+l) < 3^k (2^k + 2), i.e. 2^(k+l)/3^k < 1 + 2^(1-k) (the bound behind delta < 2^(1-k), without logarithms). The 3x-1 map: odd_steps_minus, circuit_equation_minus (n (3^k - 2^(k+l)) = 3^k - 2^k), circuit_dvd_minus (3^k - 2^(k+l) divides 2^l - 1). The analytic bound and the numerical data are not formalized.

- `blocks_value_nonpos` (`TwoPrimesBlocksValue`, axioms: TwoPrimesAxioms76): the case argument of Corollaries perbasecoprime, pairplusmany and
  coprimeblocks: with single blocks S (lam_i <= 1 < r_i), unions G (largest numbers M_g > 1, lambda 0) and the overall largest number R_* attained
  in S or in G, the value sum_S (lam_i - r_i) - sum_G M_g + R_* is <= 0 when G is nonempty. Not the counting or dimension statements.

- `steps_plus`, `steps_minus`, `circuit_eq_plus`, `circuit_eq_minus`, `circuit_odd_plus`, `circuit_odd_minus`, `circuit_dvd_plus`,
  `circuit_dvd_minus`, `circuit_le_plus`, `circuit_le_minus`, `plus_lt_q_pow` (`TwoPrimesCircuitQ`, axioms: TwoPrimesAxioms77): for every odd `q`,
  the iterates of the odd steps `x -> (q x +- 1)/2` without division, the circuit equations `(q-2) n (2^(k+l) - q^k) = q^k - 2^k` (maps `qx+1`) and
  `(q-2) n (q^k - 2^(k+l)) = q^k - 2^k` (maps `qx-1`), that `D` is odd, divides `2^l - 1` and is at most `2^l - 1` for `l >= 1`, that `D < q^k` for
  `qx+1` when `n >= 1` and `q >= 3`, and the concrete circuits and fixed points of the table of circuits of TwoPrimesVII (not the logarithmic bounds).

- `basis_lemma`, `half_lemma`, `concave_run`, `concave_min`, `run_gap`, `run_gap_pos`, `run_gap_pos_le` (the case `q_k = q_{k-1}` on the side below, positivity from `|e_{k+1}| > 0`), `first_run_gap`, `first_run_gap_nonneg` (`TwoPrimesRecordsQ`, axioms:
  TwoPrimesAxioms77): the basis lemma over the reals (for a unimodular pair with `e0 > 0 > e1`, every `(L, A)` with `1 <= A < Q0 + Q1` and
  `e(L, A) > 0` has `e(L, A) >= e0`, with equality only at `(P0, Q0)`); the bound `(q_{k+1} - q_k)(|e_k| + |e_{k+1}|) > 1/2` from
  `q_{k+1}|e_k| + q_k|e_{k+1}| = 1`; concavity of `f(j) = (a + j b)(c - j d)` and `f(j) >= min (f 0) (f m)`; the identity
  `f(a-1) - f(0) = (a-1)((q_k - q_{k-1})|e_k| + q_k|e_{k+1}|)` and its positivity, and `f(a-1) - f(1) = (a-2)(1 - a|e_0|) >= 0` for the first run (these two make the
  theorem on the records of one-sided approximations independent of the hypothesis `A > A_*`). The arithmetic of the constants `C_q`, `C'_q` of
  TwoPrimesVII from the cut-down least values (about 20 `norm_num` checks, to about 1000 digits). Not the continued fractions, the Stern-Brocot descent or
  the numerical certification of the partial quotients.

- `Vsum`, `bohm_sontacchi`, `bohm_cycle` (`TwoPrimesBohmQ`, axioms: TwoPrimesAxioms77): the formula of Bohm and Sontacchi,
  `n_A 2^(V_A) = q^A n_0 + s sum_{i<A} q^(A-1-i) 2^(V_i)` for `2^(v_i) n_(i+1) = q n_i + s` (`s = +-1`), by induction, and the cycle equation
  `n_0 (2^(V_A) - q^A) = s sum_{i<A} q^(A-1-i) 2^(V_i)`; the cycles of 13 and 17 of the map `5x+1` and of 17 of `3x-1` are checked in this form by `norm_num`.


- `a2_plus_eq`, `a2_minus_eq`, `a2_plus_ne`, `a2_minus_ne`, `a2_plus_window`, `a2_minus_window`, `no_square_between`, `a2_plus_L_odd`, `a2_minus_L_odd`, `concrete_cycles` (`TwoPrimesA2Q`, axioms: TwoPrimesAxioms77): the lemma on cycles with two odd elements of TwoPrimesVII (`lem:a2`). From `2^a n2 = q n1 + s`, `2^b n1 = q n2 + s` (`s = +-1`) one gets `n1 (2^(a+b) - q^2) = q + 2^a` for `T_q` and `n1 (q^2 - 2^(a+b)) = q + 2^a` for `U_q`; equal halvings force `n1 = n2`; if `2a+1 <= L` and `0 < |2^L - q^2| <= q + 2^a` then `2^L` lies strictly between `q^2` and `(q+1)^2` (for `T_q`), respectively between `(q-1)^2` and `q^2` (for `U_q`), so no square power of 2 is possible and `L` is odd; the cycles of `T_5`, `T_181`, `U_3` and the numbers `2^5 - 5^2 = 2^15 - 181^2 = 7`, `3^2 - 2^3 = 1` by `norm_num`. Not the search over `L <= 30000`, which is a computer search of the supplement (`cycles_few_A/`).


- `product_formula`, `delta_bounds` (`TwoPrimesBoundQ`, axioms: TwoPrimesAxioms77): the first bound for cycles of `T_q` of TwoPrimesVII (`prop:qxbound`), for a cycle `n 0, ..., n (A-1)` (`n A = n 0`, all `n i > 0`, `2^(v i) n (i+1) = q n i + 1`, `L = sum v i`): the product formula `2^L = prod (q + 1/n i)` in `Q` (by taking the product of the step relations and cancelling `prod n i` with the cyclic shift), and, for `0 < m <= n i`, `0 < L log 2 - A log q < A/(q m)` (logarithm of the product formula, `0 < log(1+x) < x`). Not the step `L >= ceil(A log_2 q)` (irrationality of `log_2 q`) and the passage to `delta_+(A)`, nor the searches.


- `shift_coprime`, `shift_gcd` (`TwoPrimesShiftQ`, axioms: TwoPrimesAxioms77): the shift lemma of Theorem 4 of the note on Question 2 of TwoPrimesVII (three bases, first corner decided by a pair): for coprime integers `u`, `v > 0` and real `x` there are integers `k`, `n` with `|x + k u / v - n| <= 1/(2v)` (Bezout and the nearest multiple of `1/v`), and for naturals `P`, `g > 0`: `|x + k P / g - n| <= gcd(P, g) / (2 g)`, which is the adjustment of the third base by the multiples of `1/g'`. Not the room estimates of the pair, which rest on Proposition 5.5 of TwoPrimesVI.


- `rigidity`, `balanced_lower`, `balanced_attained`, `convex_max_const` (`TwoPrimesTypeCQ`, axioms: TwoPrimesAxioms77): three elementary steps of Theorem C of TwoPrimesVIII (the corner of type C with zero targets of the pair): for coprime integers `b`, `b'` and integers `n1`, `n2` with `|b' n1 - b n2| < 1` one has `b' n1 = b n2` and `b | n1`; for `alpha, beta > 0` the least value of `max (alpha |u|) (|x + beta u|)` over `u` is `x alpha/(alpha + beta)` (lower bound for all `u`, attained at `u = -x/(alpha+beta)`); and a convex function on a convex set which is at most `f p` there and has `p + d`, `p - d` in the set satisfies `f (p +- d) = f p` (maximum principle for `1/G`). Not the structure of the critical constant, the equidistribution (Weyl) or the assembly of the theorem.


- `two_cycle_eq`, `two_cycle_converse`, `w`, `w_strictMono`, `w_parity`, `w_eq_two_pow` (`TwoPrimesTwoCycleQ`, axioms: TwoPrimesAxioms77): the equation of the cycles with two odd elements of the draft TwoPrimesCollatz. From `2^a r = q s + e` and `2^b s = q r + e` (`e = +-1`) one gets `2^a r^2 - 2^b s^2 = e (r - s)`; conversely from this equation, `s != 0` and `s | 2^a r - e` one gets `q` with both relations. The sequence `w 0 = 0, w 1 = 1, w (m+2) = 6 w (m+1) - w m` (`0, 1, 6, 35, 204, ...`) is strictly increasing, `w (2n)` is divisible by 6, `w (2n+1)` is odd, and `w m = 2^j` only for `m = 1`, `j = 0` (the step which excludes all cycles with two odd elements and `b - a = 1` except `5 <-> 7` of `U_3`). Not that all solutions of `x^2 - 2 y^2 = -1` are of this form.
- `d_mul_s`, `d_mul_r`, `d_dvd`, `d_odd` (`TwoPrimesTwoCycleQ`, axioms: TwoPrimesAxioms77): with `d = e (2^(a+b) - q^2)`, the relations give `d s = q + 2^a` and `d r = q + 2^b`; hence `d | 2^a (2^c - 1)` for `b = a + c`, and `d` is odd for odd `q` and `a >= 1`, so `d | 2^c - 1`: the divisibility behind the theorems of the draft TwoPrimesCollatz on the gaps `c` with `2^c - 1` prime and on the gaps up to 255. `fixed_point_T`, `fixed_point_U` (`TwoPrimesTwoCycleQ`, axioms: TwoPrimesAxioms77): a cycle with one odd element is `n = 1`, with `q + 1 = 2^v` for `T_q` (`q n + 1 = 2^v n`) and `q = 2^v + 1` for `U_q`. `d_mul_N` (`TwoPrimesTwoCycleQ`): if `r - s = e 2^a N` then `d (e N) = 2^c - 1`, i.e. `d |N| = 2^c - 1`. `lemma_ab` (`TwoPrimesNearPowersQ`, axioms: TwoPrimesAxioms77): for reals `0 < a < b`, `c > 0` with `a b < c (b - a)`: `A1 = ceil(c/b)` has `c <= A1 b`, `A1 a < c`, and `A0 = floor(c/b) + 1` has `c < A0 b`, `A0 a < c` (Lemma 3.12 of the draft TwoPrimesCollatz, `c = ln 2`; the logarithm inequalities of Proposition 3.13 are not formalized). `window_T`, `window_U` (`TwoPrimesWindowsQ`, axioms: TwoPrimesAxioms77): for a cycle of `T_q` with `A >= 1` odd elements `n i >= 1`, halvings `v i`, successor permutation `sigma` (`2^(v i) n (sigma i) = q n i + 1`, `q >= 1`) and `L = sum v i`: `q^A < 2^L <= (q+1)^A`; for `U_q` (`q n i = 2^(v i) n (sigma i) + 1`): `(q-1)^A <= 2^L < q^A` (the windows of the draft TwoPrimesCollatz, Proposition 3.9; proof by multiplying the relations and comparing factor by factor). `prime_factor_mod_eight` (`TwoPrimesTwoCycleQ2`, axioms: TwoPrimesAxioms77): for a prime `p != 2`, an integer `q` and `L = 2k + 1`, if `p | q^2 - 2^L` then `p % 8 = 1` or `7` (2 is a square mod `p`, since `2 (2^k)^2 = q^2`; Mathlib's `ZMod.exists_sq_eq_two_iff`): every odd prime factor of `d = |2^L - q^2|` is `+-1 mod 8`. `farey_between`, `mediant_det_left`, `mediant_det_right`, `neighbour_exists` (`TwoPrimesFareyQ`, axioms: TwoPrimesAxioms77): the Farey facts behind Propositions 3.16 and 3.17 and the proof of Theorem 3.14 of the draft: if `a/b < c/d` with `b c - a d = 1` and `h/e` lies strictly between them then `b + d <= e`, with `e = b + d` only for the mediant `h = a + c`; the mediant is a neighbour of both fractions; if `s | sigma + p j` there is `p'` with `p' s - p j = sigma` (the neighbour `p'/j = p/s + sigma/(s j)`). `path_iff`, `dual`, `cycle13`, `cycle13_id`, `cycle17`, `cycle17_id`, `cycle_T3` (`TwoPrimesTqDualQ`, axioms: TwoPrimesAxioms77): the dual theorem for the maps `T_q` (`n/2` for even `n`, `(q n + 1)/2` for odd `n`) of the subsection of the draft TwoPrimesCollatz on the inverse side of `T_q` (a result of another research chat): for odd `q` and a parity word `u` (a list of booleans, `true` = odd step) with `b = ones u` odd steps and length `l`, `Path q u n y` (from `n` the word `u` is read and the end point is `y`) holds iff `q^b n + c_u = 2^l y`, with `c_u` given by the recursion `c [] = 0`, `c (false :: u) = 2 c u`, `c (true :: u) = q^(ones u) + 2 c u` (which equals `sum q^(b-i) 2^(a_i)`); hence `y` is reached along `u` iff `q^b | 2^l y - c_u` (`dual`). The concrete cycles of the draft (`T_5` through `13` and `17`, `T_3` through `1`) are checked with their values `c = 39`, `51` (`cycle13_id`, `cycle17_id`). The lemmas on the covering of the units, the block lemma, the existence of `lambda_q` and the bounds are not formalized. The statements about logarithms and the minimum over `A` are not formalized. Not formalized: the theorems of Beukers and Nagell which are quoted, and the finite census.

Not formalized: the counting lemmas and everything which rests on the successive minima of Evertse and Ferretti,
the rule of joining for arbitrary sets, the measure and dimension statements, the numbers of the example (the finite
check is in the supplement of the article), and the constructions of the targets.
