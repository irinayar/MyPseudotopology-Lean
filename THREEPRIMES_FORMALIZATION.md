# ThreePrimes: Lean checks of two explicit upper bounds and their comparison (20 November 2026)

Modules: `LeanCheck/ThreePrimesUpper.lean`, `LeanCheck/ThreePrimesTheoremB.lean` and `LeanCheck/ThreePrimesComparison.lean` (and the variants `…M1`, `…M2`, `…M3`, `…M4` described below, and `ThreePrimesExactM5`; all imported by `LeanCheck.lean`). The first two import `LeanCheck.TVGPlusCount` (and through it `TVGPlusValuation`), reuse its pigeonhole lemma `TVGPlus.pigeonhole_box` / its predicate `InBall` and its universal divisor `TVGPlus.forced`, and use `Real.logb 2 p` for `log₂ p`. Typechecked with Lean 4.35.0 and Mathlib; no `sorry`; every declaration listed below depends only on `propext`, `Classical.choice`, `Quot.sound`. The compiler gives only deprecation warnings for `push_neg`.

**Check programs and recorded outputs** (exact-integer and decimal computations that accompany these statements: counting conditions, end-to-end pigeonhole runs, comparison tables, adversarial searches) are in the separate repository [irinayar/ThreePrimes-Supplement](https://github.com/irinayar/ThreePrimes-Supplement) (tag `supp-2026-11-21`, with a SHA-256 manifest). They are finite computations by the same agent family as the Lean files and are not an independent reproduction; this repository contains only the Lean modules.

## `ThreePrimesUpper` (Theorem "Explicit upper bound" of the article ThreePrimes, version 2)
| Declaration | Statement |
|---|---|
| `tight_ineq` | For reals `a ≥ 1`, `h ≥ 1`, `L ≥ a h² + a h`: `a h² (L + h) ≤ L²`. |
| `explicit_upper_tight` | For `S` a finite set of integers `≥ 2`, `δ > 0`, naturals `m, h, L` with `m δ ≥ 2`, `m ≤ 2^h`, a real `a ≥ 1` with `(Σ_{p∈S} √(1/log₂ p))² ≤ a` and `a h² + a h ≤ L`: some integer `k` with `1 ≤ k ≤ 2^L` has `P_p(k) < δ` for every `p ∈ S`. |
| `explicit_upper_tight_ceil` | The same with `a = max(1, g_S²)`, `g_S = Σ √(1/log₂ p)`, and `L = ⌈a h² + a h⌉`. |
| `explicit_bounds_tight` | For primes: `D_S(δ) ≤ k ≤ 2^L` (lower bound by the universal divisor `forced`). |
| `tight_le_old` | `⌈a_S h² + a_S h⌉ ≤ 4 s² h²` for nonempty `S` (`s = |S|`, `h ≥ 1`): the new exponent never exceeds the old one. |

## `ThreePrimesTheoremB` (Theorem "Explicit bound on multiples of D")
| Declaration | Statement |
|---|---|
| `nrm_sub_lt_of_box`, `pigeonhole_box_mul` | Pigeonhole on the multiples `D x`, `0 ≤ x ≤ X`: if `m^{|C|} ≤ X`, some `k = D t`, `1 ≤ t ≤ X`, has `‖k/q‖ < 1/m` on every coordinate `q = p^{n²}` of `C`. |
| `logb_D` | `log₂ D = Σ a_p² log₂ p` for `D = ∏ p^{a_p²}`. |
| `explicit_upper_mult` | For arbitrary naturals `a_p`, `δ > 0`, `m δ ≥ 2`, `m ≤ 2^h` and `h (A √(Δ+M+h) − α) ≤ M` (`A = Σ √(1/log₂ p)`, `α = Σ a_p`, `Δ = Σ a_p² log₂ p`): some integer `k` with `1 ≤ k ≤ D 2^M`, `D ∣ k`, lies in the ball (`InBall S δ k`), `D = ∏ p^{a_p²}`. |
| `quad_step`, `discQ_nonneg` | For `x ≥ t* = (hA+√Q)/2`: `h(A x − α) ≤ x² − h − Δ`; the discriminant `Q = h²A² − 4(hα − Δ − h)` is `≥ 0` (Cauchy–Schwarz). |
| `explicit_upper_B` | The closed form: the same conclusion with `M = ⌈t*² − h − Δ⌉` (`Nat.ceil`, `0` if not positive). |
| `explicit_bounds_B` | With the forced exponents `a_p = aThr p δ` (so `D = Dvis S δ`): `D_S(δ) ≤ k ≤ D_S(δ) 2^M`. |
| `size_B` | `D 2^M ≤ max(D, 2^{t*² − h + 1})` (real exponent). |

## `ThreePrimesComparison` (Theorem B is never weaker than Theorem A; article ThreePrimes, version 3, Proposition 3.4)
Imports `LeanCheck.ThreePrimesUpper` and `LeanCheck.ThreePrimesTheoremB`. No `sorry`; standard axioms only. Typechecked with Lean 4.35.0 and Mathlib with the `lean` command on all three modules in dependency order (not a full `lake build`).
| Declaration | Statement |
|---|---|
| `aThr_logb_le` | For `p ≥ 2`, `δ > 0`, `m δ ≥ 2`, `m ≤ 2^h`, `h ≥ 1`: `a_p(δ) log₂ p ≤ h − 1`. |
| `sumDelta_bounds` | If `a_p log₂ p ≤ h − 1` on `S`: `Δ ≤ (h−1) α` and `Δ ≤ (h−1)² A²`. |
| `B_le_A` | For `S` nonempty with all `p ≥ 2`, `δ > 0`, `m δ ≥ 2`, `m ≤ 2^h`, `h ≥ 1`: `(Dvis S δ : ℝ) · 2^(Mstar S (aThr · δ) h) ≤ 2^⌈max 1 (A²) h² + max 1 (A²) h⌉`, i.e. `D_S(δ) 2^M ≤ 2^L`. |

## Variants with weaker hypotheses on `m` (article ThreePrimes, versions 5 and 6)
The same three theorems with the hypothesis `m δ ≥ 2` replaced by `1 < m δ` (suffix `M1`, version 5; for example `m = ⌊1/δ⌋ + 1`) and by `1 ≤ m δ` (suffix `M2`, version 6; for example `m = ⌈1/δ⌉`). The modules `…M1`/`…M2` import the corresponding published module and reuse its lemmas unchanged; only the last step of each proof changes: every coordinate of the chain is bounded by `1/m`, so no factor `δ/2` is needed. Standard axioms only, no `sorry`; typechecked with the `lean` command in dependency order (not a full `lake build`).
| Module | Declarations | Hypothesis |
|---|---|---|
| `ThreePrimesUpperM1` | `explicit_upper_tightM1`, `explicit_upper_tight_ceilM1`, `explicit_bounds_tightM1` | `1 < m δ`, `m ≤ 2^h` |
| `ThreePrimesTheoremBM1` | `explicit_upper_multM1`, `explicit_upper_BM1`, `explicit_bounds_BM1` | `1 < m δ`, `m ≤ 2^h` |
| `ThreePrimesComparisonM1` | `aThr_logb_leM1` (`a_p log₂ p ≤ h`), `sumDelta_boundsM1`, `B_le_AM1` (shorter proof: `h α` is an integer `≥ Δ`) | `1 < m δ`, `m ≤ 2^h`, `h ≥ 1` |
| `ThreePrimesStrictM2` | `finite_lt_bound`, `Pn_sq_lt`: if the coordinates `n ≤ R` are each `< c` and the tail `n > R` is uniformly `≤ B < c`, then `Pn (sqScales p) k < c` | – |
| `ThreePrimesUpperM2` | `explicit_upper_tight_ceilM2`, `explicit_bounds_tightM2` (also `explicit_upper_tightM2`) | `1 ≤ m δ`, `m ≤ 2^h` |
| `ThreePrimesTheoremBM2` | `explicit_upper_multM2`, `explicit_upper_BM2`, `explicit_bounds_BM2` | `1 ≤ m δ`, `m ≤ 2^h` |
| `ThreePrimesComparisonM2` | `aThr_logb_leM2`, `sumDelta_boundsM2`, `B_le_AM2` | `1 ≤ m δ`, `m ≤ 2^h`, `h ≥ 1` |
In the `M2` modules the retained coordinates are finitely many and each strictly `< 1/m`, and the omitted coordinates satisfy the integer inequality `q ≥ N m + 1`, hence `‖k/q‖ ≤ N/(N m + 1) < 1/m`; `Pn_sq_lt` combines the two into a strict bound `P_p(k) < 1/m ≤ δ`. The hypothesis `0 < δ` is kept in the statements of `UpperM2` and `TheoremBM2` although it is no longer used (linter warning only). The `M1` modules are implied by the `M2` modules and are kept because article version 5 cites them.

## Variants with a real `η` in place of the natural number `h` (article ThreePrimes, version 7)
The `M3` modules replace the natural number `h` (with `m ≤ 2^h`) by a real `η` with `(m : ℝ) ≤ 2^η` (`Real.rpow`; for example `η = log₂ m`), with `1 ≤ m δ`. The count `m^|C| ≤ 2^(η|C|) ≤ 2^L` and the cut-off `N m ≤ 2^(L+η)` are done with `Real.rpow` and `Real.logb`; the strict supremum step is `Pn_sq_lt` of `ThreePrimesStrictM2`. They import the published modules and `ThreePrimesStrictM2`. Standard axioms only, no `sorry`; typechecked with the `lean` command in dependency order (not a full `lake build`).
| Module | Declarations | Hypothesis |
|---|---|---|
| `ThreePrimesUpperM3` | `explicit_upper_tightM3`, `explicit_upper_tight_ceilM3`, `explicit_bounds_tightM3` | `1 ≤ m δ`, `(m : ℝ) ≤ 2^η`, `1 ≤ η` |
| `ThreePrimesTheoremBM3` | definitions `discQR`, `tstarR`, `MstarR` (real-`η` forms of `Q`, `t*`, `M`); lemmas `discQR_nonneg`, `size_BR`; `explicit_upper_multM3`, `explicit_upper_BM3`, `explicit_bounds_BM3` | `1 ≤ m δ`, `(m : ℝ) ≤ 2^η`, `0 ≤ η` |
| `ThreePrimesComparisonM3` | `aThr_logb_leM3` (`a_p log₂ p ≤ η`), `sumDelta_boundsM3`, `tstar_le_M3`, `tstar_sq_M3`, `final_stepM3`, `B_le_A_slackM3` (`c ≤ η α − Δ`, `0 ≤ c ≤ 1`: `D_S(δ) 2^M ≤ 2^(L+1−c)`), `B_le_A_succM3` (`c = 0`: `≤ 2^(L+1)`), `B_le_A_sharpM3` (`c = 1`, hypothesis `1 ≤ η α − Δ`: `≤ 2^L`) | `1 ≤ m δ`, `(m : ℝ) ≤ 2^η`, `1 ≤ η` |
| `ThreePrimesComparisonM4` (imports `ThreePrimesComparisonM3`) | `y_le_slackM3` (`t*² − η − Δ ≤ (L − c) − Δ` for `0 ≤ c ≤ 1`, `c ≤ η α − Δ`), `B_le_A_ceilM3` (hypothesis `⌈Δ⌉ ≤ η α`: `D_S(δ) 2^M ≤ 2^L`; contains the integer case and `1 ≤ η α − Δ`) | `1 ≤ m δ`, `(m : ℝ) ≤ 2^η`, `1 ≤ η` |
| `ThreePrimesExactM5` (imports `ThreePrimesTheoremBM3`; 444 lines) | `CCset`, `cstarM5` (`c*` as `sInf`), `exact_pigeonM5` (if `m^|CCset S a m N| ≤ N` there is `k ≤ D N`, `D ∣ k`, `P_S(k) < δ`), `exact_upper_cM5` (`N = m^c`), `exact_le_multM5` (under the `hcond` of `explicit_upper_multM3`, `c₁ = ⌊M/η⌋` has `m^c₁ ≤ 2^M` and `|CCset S a m (m^c₁)| ≤ c₁`), `hcond_MstarR`, `exists_cM5`, `exact_bounds_BM5` (Theorem 3.2 of ThreePrimes_v8 for the forced exponents: `D_S(δ) ≤ k ≤ D_S(δ) m^(c*)`, `P_S(k) < δ`, `m^(c*) ≤ 2^M`, `M = MstarR S a (log₂ m)`) | `2 ≤ m`, `1 ≤ m δ`, `S` nonempty set of primes |
| `ThreePrimesCritM6` (imports `ThreePrimesTheoremBM3`; 213 lines) | `crit_core` (real core of Proposition 3.10(d) of ThreePrimes_v14 and later: `t² − a − K₀ + c < (2 − N)/(a + 2)`, strict), `crit_necessary` (`Ψ > 0 ⇒ N < 2`, `(1−c)(a+2) < 2`, `2s(a+1) < 2`), `sumG`, `sum_sq_le_sq_sum`, `sumG_le` (`G ≤ g²`), `discQR_identity` (`Q = η²(g²−G) + 4η + 4 Σ b_p (a_p − η/(2 b_p))²`), `tstarR_lower` (`t* ≥ η (g + √(g²−G))/2`), `exponent_lower` (`Δ + M ≥ ((g + √(g²−G))/2)² η² − η` for every exponent vector and every real `η ≥ 0`) | `1 ≤ a`, `0 ≤ s < 1`, `0 ≤ γ` (core; the hypotheses `0 ≤ c < 1` are not needed); `∀ p ∈ S, 2 ≤ p`, `0 ≤ η` |
| `ThreePrimesSecondM7` (imports Mathlib only; 156 lines) | `minkowski_int` (Minkowski's first theorem for `ℤ^k`: a convex symmetric set of volume `> 2^k` contains a nonzero integer point, from Mathlib's `ZSpan` lemma), `chord_le` (every chord of a symmetric convex set parallel to the first axis is at most as long as the central chord), `vol_le_proj` (`vol C ≤ (2/μ) vol(π C)` for an open symmetric convex `C ⊆ ℝ × ℝ^k` with central chord `{(t,0) : |t| μ < 1}`, by Fubini), `second_vector_core` (if `2^k < ofReal((μ/2)(1−μ/2)^k) · vol C` then `C` contains an integer point `(a,b)` with `b ≠ 0`; the geometric core of Proposition 4.1 of the ThreePrimes article in lattice coordinates) | `0 < μ < 1`, `C` open, convex, symmetric; the lattice is `ℤ × ℤ^k` (a basis whose first vector is the primitive vector `v₁`). Not formalised: the passage from a general lattice to these coordinates (completing a primitive vector to a basis, the change of volume by the determinant) and the identification of the body with the ball lattice of the article |
| `ThreePrimesPackingM8` (imports Mathlib only; 477 lines) | `translate_sep`, `packing_image`, `ball_le_image`, `packing_ball` (translates along a vector of least norm in `L \ L'`: `N · vol(image of the λ/2 ball in E/L) ≤ vol(F)` when `Nλ ≤ ‖z‖`; the convex body is the open unit ball of a norm), `restricted_min_lt` (`⌊R/μ⌋ μ^(n+1) ≤ V ⇒ R < μ + V/μ^n`; the bound of Henk and Thiel, Restricted successive minima, Corollary 1.3, for one sublattice), `witnessMatrix`, `witnessMatrix_det` (`= m^c/T`), `witness_core`, `nr_sharp` (`m^c/T < ⌊1/λ⌋ λ^(c+1)`), `nr_two` (`2 m^c ≤ T λ^c`), `nr_eps` (`2 ≤ T ε^c`): each of the last three gives a vector of the box with `r ∤ s` (in `nr_eps` a positive `s < T` with `r ∤ D s`) | `0 < T`, `q_i > 0`, `r` does not divide `1`, `λ` a lower bound for the nonzero lattice vectors; `nr_eps`: `1 ≤ m`, `r` coprime to `D`, `0 < ε`, `m ε < 1` and the separation hypothesis `hfar`. Not formalised: the identification of the moduli `q_i` with the retained prime squares and of `D` with the forced divisor, the omitted coordinates, hence the passage to `P_S`, to ball elements and to `N_r < D T`, and the derivation of `hfar` from the definition of `ε(T)` |
| `ThreePrimesNrM9` (imports `ThreePrimesExactM5`, `ThreePrimesPackingM8`; 334 lines) | `retNrM9` (the retained coordinates `n > a_p`, `p^(n²) < m D T`), `pn_lt_of_retained` (the other coordinates are automatic), `ball_of_box` (a box vector with `r ∤ s` gives a ball element `D s`, `0 < s < T`, `r ∤ D s`), `nr_sharp_ball`, `nr_two_ball` (with a lower bound `λ` for the gauge of the nonzero lattice vectors), `nr_eps_ball` (if `P_S(D s) ≥ ε` for all `0 < s < T`, `m ε < 1` and `2 ≤ T ε^c`, then there is `0 < s < T` with `r ∤ D s` and `D s` in the ball of radius `1/m`, i.e. `N_r < D T`), `nrcrit_ball` (the older condition `T > (c+1) r ε^(-c)/2` when `(c+1) r ≥ 4`) | every `p ∈ S` at least 2, any exponents `a`, `1 ≤ m`, `0 < T`, `r` coprime to `D` and not dividing 1. This closes the part of `ThreePrimesPackingM8` that was not formalised (moduli, omitted coordinates, ball elements). Not formalised: the volume formula for a general convex body, the comparison with Henk and Thiel, and the covering-radius proposition with successive minima |
| `ThreePrimesMonoM10` (imports `ThreePrimesExactM5`; 346 lines) | `boundM10` (`D m^(c*)`), `iterate_cstarM10` (the iteration `c_{j+1} = C(c_j)` from 0 equals `c*` for `j ≥ c*`), `single_cstarM10` (one prime with `m < p^(2a+1)`: `c* = 0`), `bound_jumpM10` (raising `a_p` by one at `m = p^(2a_p+1)` does not change `D m^(c*)`), `boundM10_antitone` (forced exponents, `m = ⌈1/δ⌉`: `D m^(c*)` is nonincreasing in `δ` on `0 < δ ≤ 1/2`), `two_pow_L_monoM10` (`⌈α η² + α η⌉`, `η = log₂ m`, is nondecreasing in `m`) | primes (the iteration and the one-prime case need only integers at least 2), `S` nonempty. The proof of `boundM10_antitone` shows in addition that the bound is unchanged at the jumps of the forced exponents. The weighted pigeonhole remark is not formalised |
| `ThreePrimesHeightM11` (imports Mathlib only; 1923 lines) | `height_M11` (for `m + 1` chains of moduli with `Q 0 = 1`, `Q n ∣ Q (n+1)`, `2 Q n ≤ Q (n+1)`, pairwise coprime between chains: if the covering input `Input Q r0 c X` holds at a height `X` which is large compared with the explicit constants `CM`, `HM`, `TM`, then every target with `\|t_i\| ≤ τ` has `k`, `\|k\| ≤ 48 X`, with `Pn < 16 r0` for `k` on the first chain and for `k − t_i` on the others), `all_targets_M11` (if the input holds at arbitrarily large heights and, for every `K`, the ratios `Q(n+1)/Q(n) < K` occur only at bounded `n`, then every target is reached), `square_isChainM11`, `square_coprimeM11`, `square_ratioM11` (the chains `p^(n²)` of distinct primes satisfy these hypotheses) | `0 < r0 ≤ 1/8`, `c > 0`, `X ≥ 1`. The covering input `Input` is a HYPOTHESIS and is not proved here (it holds trivially for `m = 0`; for `m ≥ 1` it is never instantiated). Not formalised: an explicit cut-off height for prime-square chains and a closed bound for pairs |
| `ThreePrimesNrFamilyM12` (imports `ThreePrimesExactM5`; 649 lines) | `nr23_isLeastM12` (`S = {2, 11777}`, `δ = 1/32`: the least positive ball element not divisible by 23 is exactly `32834048`), `nr23_counterM12` (there `D = 512`, `c* = 2`, and every such element exceeds `D · 32^(c*) = 524288`), `nrfamily_lowerM12` (odd prime `r ≤ 2^(2a−2)`, prime `q > 2^(2a−1)`, `δ = 2^(1−2a)`, `S = {2, q}`: every positive ball element `x` with `r ∤ x` exceeds `2^(a²) q / (2 \|q − r 2^(a²)\|)`), `cstar_leM12` (`c* ≤ c` when `c² + c + 1 > 2a`, `c ≤ a`, `q > 2^(a²)`), `BHPstatement` (definition: the theorem of Baker, Harman and Pintz on primes in short intervals; NOT proved), `nrfamily_powerM12` (assuming it: for all large `a` some prime `q ≠ r` gives `c* ≤ ⌊√(2a)⌋ + 1` and `x > (2^(a²))^1.475 / 4`), `nrfamily_not_boundedM12` (assuming it: for every natural `C`, some such pairs have `x > D m^(C c*)`) | The bounds are statements about every admissible `x`; that a ball element not divisible by `r` exists for the family is not formalised (for the example `{2, 11777}` it is included). So the least ball element avoiding `r` is not bounded by the counting height `D m^(c*)` in general; fixed pairs `S` are not covered |
| `ThreePrimesDensityM13` (imports `TwoPrimesEffective`; 908 lines; not a statement of the article ThreePrimes at present) | `rigidity_M13` (for `m + 1` prime-square chains with pairwise coprime bases: if the product of the digit products of all chains, the first evaluated at the sum of the other arguments, is at least `η`, then each other argument is within `e^(−3.6 A₀)/2` of an integer), `witness_of_density_M13` (if at a height `X ≥ exp((m+1)^(2(V+1)) A₀)`, `V = ⌊12 D² log(5·17^m·K)⌋`, at least `X^m / K` shifts `w ∈ [−2X, 2X]^m` are reached by some `\|u\| ≤ X` with errors `< r`, then every `t` with `Σ\|t_i\| ≤ e^(3 A₀)` has `k`, `\|k\| ≤ 8X`, with errors `< 4 (r + 1/D)`), `diagonal_of_sparse_M13` (if for every `D` there are a `γ` with `γ · 24 D² log(m+1) < 1` and arbitrarily large `X` carrying such shifts at radius `1/D` with `X^m ≤ (log X)^γ · #W`, then all integer targets are approximated simultaneously). The digit products, the one-chain lemmas and the one-variable positivity lemma are those of `TwoPrimesEffective`; the `m` targets are encoded as one integer | `m ≥ 1`, `D ≥ 1`, `K ≥ 1`, `A₀ ≥ 100 log p_j` and `log²(2D) ≤ 4 log p_j · A₀`. The existence of the sets of shifts is a HYPOTHESIS and is not proved here; for three primes it is open, so this does NOT prove diagonal density for three primes |
The sharp comparison `D_S(δ) 2^M ≤ 2^L` for a real `η` is proved only under `⌈Δ⌉ ≤ η α` (`B_le_A_ceilM3`; for an integer `h` unconditionally, `B_le_AM2`); in the region `Δ ≤ η α < ⌈Δ⌉` it is FALSE for a general real `η` (correction of 2026-11-22: counterexample `δ = 1/65614`, `S = {65609, 65617, 65629, 65633}`, `η = 16.03`, where `L = 273`, `M = 257`, `D = 65609`, so `D 2^M > 2^L`; see the check programs `mixed_family_scan` and `counterexample_check` in ThreePrimes-Supplement; the earlier wording "holds in all finite checks made" was wrong). For `η = log₂ m` (the choice in the tables) it is FALSE as well (second correction of 2026-11-22: `δ = 1/66922`, `S = {66919, 4864529, 52655459, 67477043, 272962260021097}`, `L = 273`, `M = 257`, `D 2^M/2^L = 1.0211`; primes above `m` of arbitrary size make `g_S` tunable; see `tg_scan` and `counterexample_check_eta_log2m` in ThreePrimes-Supplement; the earlier "no counterexample in about 6·10⁷ mixed cases" came from searches that used only primes near `m`). The unconditional statements are `B_le_A_slackM3` (`D 2^M ≤ 2^(L+1−c)`), `B_le_A_ceilM3` and the minimum `min(2^L, D 2^M)`. The lemma `y_le_slackM3` (slack form `D 2^M ≤ 2^(L+1−c)`) and `B_le_A_ceilM3` are unaffected. The hypothesis `0 < δ` is kept in `UpperM3` and `TheoremBM3` although it is no longer used (linter warning only).
The exact counting bound (Theorem 3.2 of ThreePrimes_v10 (the module docstring of `ThreePrimesExactM5` still says ThreePrimes_v8), `C(c) = #{(p,n) : n > a_p, p^(n²) ≤ m D m^c}`, `c* = min{c : C(c) ≤ c}`, `u_S(δ) ≤ D m^(c*) ≤ D 2^M`) is formalized in `ThreePrimesExactM5` with `c*` defined as an `sInf`; the iteration `c_{j+1} = C(c_j)` that converges to `c*`, the single-prime remark (`u_{p}(δ) = p^(a_p²)`), the weighted pigeonhole remark and the numerical data are not formalized.

**Axiom-check files** (supplements, imported by `LeanCheck.lean`): `ThreePrimesCritM6Axioms`, `ThreePrimesSecondM7Axioms` and `ThreePrimesPackingM8Axioms` print the axioms of the declarations of those modules; each reports `propext`, `Classical.choice`, `Quot.sound` only (single-file `lean` runs of 2026-11-25). `ThreePrimesHeightM11Axioms` and `ThreePrimesNrFamilyM12Axioms` do the same for the main declarations of those two modules; each reported axiom is among the same three (single-file `lean` runs of 2026-11-26, not a full `lake build`; no `sorry` and no `native_decide`). `ThreePrimesHeightM11Axioms` also composes from the module the statement for prime-square chains whose only unproved assumption is the covering input. `ThreePrimesDensityM13Axioms` prints the axioms of the three theorems of `ThreePrimesDensityM13` (the same three; single-file `lean` runs of 2026-11-26, not a full `lake build`; no `sorry` and no `native_decide`), states from the module the consequence for the bases 2, 3, 5 with the existence of the sets as its assumption, and checks that the condition on the set of shifts can be met trivially at a radius above 1/2. The other ThreePrimes modules have no separate axiom-check file.

## Differences from the prose and what is not formalized
The article states the theorems for `m = ⌈2/δ⌉`, `h = ⌈log₂ m⌉`, `0 < δ ≤ 1/2`; the modules assume only `m δ ≥ 2`, `m ≤ 2^h` (and `h ≥ 1` in `ThreePrimesUpper`). The retained coordinates are cut off per prime at `⌊√((L+h)/log₂ p)⌋` (respectively `⌊√((Δ+M+h)/log₂ p)⌋` with `n > a_p`) instead of `p^{n²} ≤ N m` (resp. `≤ D 2^M m`); the error is bounded through `δ/2 < δ`, as in `TVGPlus.explicit_upper`. `discQ_nonneg` proves `Q ≥ 0` (the prose has `Q > 0`). Not formalized: the numerical checks, the comparison tables and the asymptotic expansion of the leading constant. The correspondence between these statements and the article needs mathematical review.

## Diagonal density for three pairwise coprime bases, and a bound for the integer (`ThreePrimesRaysM17` to `ThreePrimesEffMainM31`)

Sections 6 and 7 of the article ThreePrimes. Numbers in the module comments are those of that article. The prefix `ThreePrimes` is omitted in the table.

| Module | Contents |
|---|---|
| `RaysM17` | the one-ray bound for three-term exponential sums and the three-ray obstruction |
| `CountsM18`, `LinesM19`, `IndepM20` | counting small triples: rays, affine lines, dyadic blocks, and the case without an integer relation |
| `RelationM21` | the case of an exact integer relation |
| `KernelsM22`, `ShiftsM23`, `SupportM24`, `WindowsM25` | windows, kernels, normalized convolution and the finite support theorem |
| `LossM26`, `StepM27` | the bound for the loss, factor by factor |
| `MainM28` | `diagonal_density` |
| `EffLocalM29`, `EffWindowM30`, `EffMainM31` | `effective_density`: the choice of scale and the bound |

**`diagonal_density`.** For integers `2 ≤ p₀ < p₁ < p₂`, pairwise coprime, all integer shifts `b_i` and every `ε > 0` there is an integer `k` such that every `(k − b_i)/p_i^(n²)` is within `ε` of an integer, **assuming** `TwoLogForms` and `TwoTermSeparation` (two consequences of Matveev's theorem) and `NotQuadratic (√(log p₀) / √(log p₁))` (a consequence of the Gelfond–Schneider theorem).

**`effective_density`.** Assuming `TwoLogForms`, `TwoTermSeparation` and `QuadForms` (a consequence of Fel'dman's theorem), there are a real `C` and a natural `κ`, depending on the bases and `ε`, such that for all shifts such a `k` exists with `|k − b₀| ≤ exp (C · log (2 + |b₁ − b₀| + |b₂ − b₀|) ^ κ)`.

**Not formalized.** The classical theorems and the derivation of the hypotheses from them; the statement that `C` and `κ` are effectively computable; any value of `C` or `κ`. Several intermediate statements differ from the written ones in form or constants.

**Checks.** No `sorry`; the axiom-check files report `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib, file by file in dependency order (not a full `lake build`).

## A further modulus and the second ball vector (`ThreePrimesNrCritM32`, `SecondM33`, `ThirdPrimeM35`, `QuadFormsM36`)

Article ThreePrimes. There is no module numbered 34. Each module has an axiom-check file `…Axioms`.

| Module | Declarations | Statement and hypotheses |
|---|---|---|
| `ThreePrimesNrCritM32` | `nrcrit_prop`, `nrcrit_cor` (and the lattice forms `lattice_crit`, `lattice_cor`) | The sufficient condition for a ball element not divisible by `r`. The proposition assumes `c+1` independent lattice vectors of norm at most `lam < 2/((c+1)r)`. The corollary has no restriction on the size of `(c+1)r` and assumes the product bound of Minkowski's second theorem for independent vectors. |
| `ThreePrimesSecondM33` | `second_bound`, `second_criterion`, `second_condition`, `second_compare`, `least_not_dvd` | In lattice coordinates, assuming Minkowski's second theorem: `T mu > m^c` gives a lattice vector of norm below `1` which is not a multiple of the first; this covers the condition `T mu (1-mu/2)^c > m^c`. The bound `T ≤ m^c/mu` and its comparison, and the criterion for the least element not divisible by `r`. |
| `ThreePrimesThirdPrimeM35` | `avoidance`, `three_bases_avoidance`, `pair_bound` | Diagonal density gives ball elements not divisible by a coprime `r`. For three pairwise coprime bases, under the hypotheses of `diagonal_density`, resp. of `effective_density`: avoidance, and for two of the bases a bound `x ≤ 1 + exp (C (log 4)^κ)` for such an element. |
| `ThreePrimesQuadFormsM36` | `quadForms_of_feldman` | Derives `QuadForms` from `TwoLogForms` and `FeldmanTwo`, a two-term lower bound with a quadratic algebraic coefficient (the case of Fel'dman's theorem used; not proved). |

**Not formalized.** Minkowski's second theorem; that the first ball vector is primitive in the lattice, the existence of the first independent ball element, and the passage from ball elements to complete vectors (`SecondM33`); the projection argument with Minkowski's first theorem beyond the core in `ThreePrimesSecondM7`; computability of constants; the classical theorems of transcendence theory.

**Checks.** No `sorry`; the axiom reports contain at most `propext`, `Classical.choice`, `Quot.sound`. Typechecked with Lean 4.35.0 and the pinned Mathlib, file by file in dependency order (not a full `lake build`).

## A prescribed remainder and the consequences for three bases (`ThreePrimesResidueM37`, `ConsequencesM38`)

Article ThreePrimes. Each module has an axiom-check file `…Axioms`.

| Module | Declarations | Statement and hypotheses |
|---|---|---|
| `ThreePrimesResidueM37` | `witness_residue_M37` (and `exists_four_res`, `no_character_M37`) | From a sparse set of shifts as in `DensityM13`, with `V = ⌊12 D² log (5·17^m·K·q)⌋`, `log q ≤ A0` and `q` coprime to the bases: for every integer `c` a witness `k ≡ c (mod q)` with the same radius. The axiom file derives the three-base form. |
| `ThreePrimesConsequencesM38` | `uniform_avoidance`, `pair_uniform`, `sup_formula`, `residues`, `split`, `forced_dvd`, `valuations_iff`, `common_divisor_iff`, `closure_eq`, `log_forced`, `three_bases_uniform` | Diagonal density (`DiagDense`) is a hypothesis: a bound for the least ball element not divisible by `r` which does not depend on `r`; prescribed residues; split targets; for prime bases the forced divisor, valuation vectors, greatest common divisor and generated subgroup of a ball; the size of the forced exponent. For three pairwise coprime bases density is supplied by `diagonal_density` and its three classical hypotheses. The radius condition is the bound at every level, which for an integer is equivalent to the bound for the supremum. |

**Not formalized.** The description of the continuous characters of the metric, and every computability statement. The pair statement assumes density for two triples with auxiliary primes.

**Checks.** No `sorry`; the axiom reports contain only `propext`, `Classical.choice`, `Quot.sound`. Typechecked with Lean 4.35.0 and the pinned Mathlib, from a fresh clone, file by file in dependency order (not a full `lake build`).

## A coprime modulus which does not divide the witness (`ThreePrimesNondivM39`)

Article ThreePrimes. `nondiv_witness_M39`: from a sparse set of shifts as in `DensityM13`, with `V = ⌊12 D² log (2·17^m·K)⌋`, `log r ≤ A0` and `r ≥ 2` coprime to the bases (which need not be coprime to each other), a witness not divisible by `r`, with the same radius. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib.

## Characters, the gcd limit and the pair bound (`ThreePrimesCharactersM40`)

Article ThreePrimes. `continuous_one_iff`: `k -> k x` is continuous for the metric of one base `b >= 2` iff `x = a / b^N`. `continuous_iff`: under diagonal density the continuous characters of the joint metric are the sums of such numbers, modulo 1. `log_gcd_tendsto`: the limit of `log (gcd) / log^2 (1/delta)`. `pair_uniform_of_triples`: the bound independent of the modulus for two primes, from the three classical hypotheses of `MainM28` for triples with a large third prime. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Computability statements are not formalized. Typechecked with Lean 4.35.0 and the pinned Mathlib.

## The energy criterion (`ThreePrimesEnergyM41`)

Article ThreePrimes. `energy_generates`, `energy_core`, `energy_gcd`: if the collision energy `E_k` is below `T / (k m)^c`, then the points of the box generate the whole witness lattice (written in the integer coordinates `(s, j)` of `(s, D s - j q)`); hence for every non-unit `r` some `s` in the box is not divisible by `r`, and an integer dividing all `D s` of the box divides `D`. The identification of the moduli with the retained prime squares, the omitted coordinates and the passage to ball elements are not formalized. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib.

## Staggered windows (`ThreePrimesStaggerM42`)

Article ThreePrimes, `m + 1` chains with pairwise coprime bases. The windows of the different chains start at different places and end together.

- `colour_lemma`: boundaries `w 0 < w 1 < ...` and at most `V` marked positions, each with one of `s` colours; there are `k <= V` and a bijection of the colours with the starts `w k, ..., w (k+s-1)` such that no colour has a position between its start and `w (k+s)`. The statement is existential: it does not say that `k` is least.
- `recurrence`: the window identity.
- `rigidity_M42`, `witness_of_density_M42`: the finite witness theorem with height `X >= exp (w (V+s)^2)`. The conditions on the constants are bundled in the structure `Good`; `c` is any common upper bound for the numbers `sqrt (log p_i)`.
- `exists_root`, `diagonal_of_sparse_M42`: diagonal density if for every `D` there are sets of shifts with `K = (log X)^gamma` and `gamma * 12 D^2 log lam < 1`, where `1 < lam` and `sum_{j<s} lam^j = lam^s`. The existence of the sets is a hypothesis; for four or more chains it is not known.

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib.

## How many witnesses (`ThreePrimesCountM43`)

Article ThreePrimes. A witness at radius `r` is an integer `k` with `Small (p i) r (k - b i)` for every chain `i`.

- `count_upper_M43`: for pairwise coprime bases and `0 < r < 1/2`, `H` consecutive integers contain at most `2 exp(1/(2r))^s (2r)^(-s) H (2r)^(B sqrt (log H))` witnesses, `B = sqrt (sum 1/log p_i)`, `s` the number of chains.
- `box_M43`: from one witness at radius `eta`, many witnesses at radius `eta + eps`.
- `count_lower_M43`: if witnesses exist at every radius (hypothesis), then for every `c > A log (1/r)`, `A = sum 1/sqrt (log p_i)`, and all large `X` there are at least `X exp (-c sqrt (log X))` witnesses in `[1, X]`.
- `count_lower_three_M43`: the same for three chains from the hypotheses of `diagonal_density` (M28).

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib.

## Statements of the binary-parent route (`ThreePrimesRouteM44`)

Article ThreePrimes, appendix on the earlier route. Only the statements listed are formalized.

- `witness_2027505`: `k = 2027505` has `Small 2 (1/5) (k - 1)`, `Small 3 (1/5) k` and `Small 5 (1/5) k`. `one_fails_M44`: `1` does not satisfy `Small 3 (1/5)`.
- `exceptional_phase_M44`: a phase increment smaller than `eta / B` occurs exactly when `B` divides `v`.
- `coarse_certificate_M44`: the lower bound for a full count by a coarse count and residual energies.
- `selector_M44`, `selector_integer_M44`: the weighted selector bound and the integrality obstruction.
- `sparse_fibres_M44`: a function supported on few points has a large prefix discrepancy.
- `second_minimum_M44`: two vectors of the resonance lattice in a small box are proportional.

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib.

## Gaps between witnesses (`ThreePrimesGapsM45`)

Article ThreePrimes.

- `no_witness_M45`: with `q = p^(m^2)`, no `k` strictly between `b + r q` and `b + (1 - r) q` satisfies `Small p r (k - b)`.
- `gap_M45`: for pairwise coprime bases, if witnesses exist at every radius (hypothesis) and `t > A log (1/r) - B log (1/(2r))`, `0 < t`, then for all large real `x` there is a witness in `(x, x exp (t sqrt (log x))]`.
- `gap_three_M45`: the same for three chains from the hypotheses of `diagonal_density` (M28).

## Coprimality is necessary; prescribed remainders (`ThreePrimesCoprimeM46`)

- `eq_of_common_M46`: if a prime divides `p` and `q`, the targets `a`, `b` can be approximated to every accuracy exactly when `a = b`.
- `separated_M46`: for non-coprime `p`, `q` and `a - b = 1`, no `k` is within `1 / max p q` of both.
- `coprime_of_dense_M46`: if all integer target tuples can be approximated, the bases are pairwise coprime (necessity only).
- `residue_of_dense_M46`: from density (hypothesis), a witness in a prescribed residue class modulo a number coprime to the bases.

## Positive witnesses (`ThreePrimesPositiveM47`)

- `positive_M47`: the box principle on the multiples of `D = prod p_i^(a_i^2)`: under the counting condition there is `v` with `H < v <= X` and `Small (p i) (1/m) v` for every chain. The bases are any integers at least 2. The level bound is written `Nat.sqrt (Nat.log (p i) (m X))`. Two hypotheses of the statement are not used by the proof (the compiler reports them). The asymptotic corollary of the article is not formalized.

## The limit of the weight method (`ThreePrimesBarrierM48`)

- `barrier_M48`: if `psi >= 0` is integrable with integral 1, `psi x >= 1/(c r)` for `|x| <= r`, and its cosine transform is non-negative at a frequency `xi != 0`, then `c >= 2 - 2 sin (2 pi xi r) / (2 pi xi r)`.
- `barrier_atom_M48`: hence `c >= 2 - 2 sin x0 / x0` for every `x0 > 0`. Which `x0` minimizes `sin x / x` is not proved here, and the construction giving the upper bound is not formalized.

Axiom files: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked file by file with Lean 4.35.0 and the pinned Mathlib by the author of the modules; not yet built independently.

## Covering and walking (`ThreePrimesCoverM49`)

Article ThreePrimes, the criterion by covering and walking: if a large set of shifts in `[-2Y, 2Y]^m` is realised with radius `eps` and witnesses of size at most `Y`, then every target `t` with `2 |t i| <= Y` is realised with radius `5 * 7^m * K * eps` and size `5 * 7^m * K * Y`. The height `Y` is an integer.

- `cover_prime_M49`: for pairwise coprime bases at least 2, with any powers `p j ^ (n j ^ 2)` satisfying `1 / p j ^ (2 n j + 1) < eps` and `4 p j ^ (n j ^ 2) <= Y`. The bounds are stated level by level.
- `cover_walk_M49`: the same for any pairwise coprime positive steps which are small for their chains.

The sufficient set of shifts is a hypothesis; the module does not show that such sets exist, and the density statement drawn from the criterion is not formalized.

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked file by file with Lean 4.35.0 and the pinned Mathlib by the author of the module; not yet built independently.

## Witnesses divisible by a given integer (`ThreePrimesMultiplesM50`)

Article ThreePrimes, the proposition on witnesses divisible by a given integer.

- `multiples_M50`: for `q > 0`, `m >= 2` and `J` with `m ^ (sum_i L i) <= J`, where `L i` is the largest `n` with `p i ^ n ^ 2 <= m * (q * J)`, there is `v` with `0 < v <= q * J`, `q ∣ v` and `Small (p i) (1 / m) v` for every chain. The bases are any integers at least 2. The bound `q ^ (1 + o(1))` of the article is not formalized.

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked file by file with Lean 4.35.0 and the pinned Mathlib by the author of the module; not yet built independently.

## The supremum form of the main statements (`ThreePrimesSupFormM51`)

The articles write the metric as `P_p (k) = sup_{n >= 1} ‖k / p ^ (n ^ 2)‖` and state the main theorems as `P_{p_i} (k - b_i) < ε`. The modules `ThreePrimesMainM28` and `ThreePrimesEffMainM31` state them term by term. This module restates both with `P_p` itself, `LeanCheck.MixedPrime.Pn (LeanCheck.MixedPrime.sqScales p) k`, the supremum over the scales `p ^ n ^ 2`, `n >= 1`.

- `Pn_sqScales_lt`: if every term `‖z / p ^ n ^ 2‖` is `< ε / 2`, then `Pn (sqScales p) z < ε`.
- `term_lt_of_Pn_lt`: conversely, `Pn (sqScales p) z < ε` gives every term with `n >= 1` `< ε`.
- `diagonal_density_P_M51`: the hypotheses of `diagonal_density` (`TwoLogForms`, `TwoTermSeparation`, `NotQuadratic`) give `k` with `Pn (sqScales (p i)) (k - b i) < ε` for `i = 0, 1, 2`.
- `effective_density_P_M51`: the hypotheses of `effective_density` (`TwoLogForms`, `TwoTermSeparation`, `QuadForms`) give `C`, `κ` and, for all shifts, `k` with the same conclusion and the bound `|k - b 0| <= exp (C * log (2 + |b 1 - b 0| + |b 2 - b 0|) ^ κ)`.

Both theorems apply the earlier ones to `ε / 2`; no new hypothesis is used.

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the module; not yet built independently.

## The two-interval multiplier and the multilevel expansion (`ThreePrimesMultiplierM52`)

Finite parts of the statement on the multiplier `C(l) = sum_{t in J*} e(l Q t / m)` of the binary child blocks of the article ThreePrimes. For naturals `B`, `a` with `2 a + 1 <= B`, `J B a` is the union of the initial segment `{0, ..., a}` and the final segment `{B - a, ..., B - 1}`.

- `card_J`, `disjoint_J`: the two segments are disjoint and `(J B a).card = 2 * a + 1`.
- `two_interval_sum`: for `z ≠ 1`, `∑ t ∈ J B a, z ^ t = (1 - z ^ (a + 1)) / (1 - z) + z ^ (B - a) * (1 - z ^ a) / (1 - z)`.
- `two_interval_norm_le`: for `‖z‖ = 1`, `z ≠ 1`, the modulus is at most `4 / ‖1 - z‖`; `two_interval_norm_le_card`: for `‖z‖ = 1` it is at most `2 a + 1`.
- `norm_one_sub_exp`, `two_interval_norm_le_sin`: `‖1 - e(x)‖ = 2 |sin (π x)|`, and for `z = e(x)` with `sin (π x) ≠ 0` the modulus is at most `2 / |sin (π x)|`.
- `telescope`: for any complex sequences `X C R` with `X j = C j * X (j - 1) + R j` for `N0 < j ≤ N`, `X N = (∏ j ∈ Ioc N0 N, C j) * X N0 + ∑ j ∈ Ioc N0 N, R j * ∏ k ∈ Ioc j N, C k`; `telescope_norm_le`: if moreover `‖C j‖ ≤ 1` there, `‖X N‖ ≤ ‖X N0‖ + ∑ j ∈ Ioc N0 N, ‖R j‖`.

The identification of the sums with the actual sets `S_N`, the form `1 / ‖l Q / m‖` of the bound, and the arithmetic of the article are not formalized. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the module; not yet built independently.

## Signed fibre identities and the dispersion identity (`ThreePrimesSignedFibresM53`)

Finite identities behind the correlation decomposition of the signed sum of fibre transforms in the article ThreePrimes. Write `e x = Complex.exp (2 π i x)`.

- `sq_norm_sum_split`: for a finite family `W`, `‖∑ W i‖ ^ 2 = ∑ ‖W i‖ ^ 2 + ∑ i, ∑ j ≠ i, (W i * conj (W j)).re`.
- `sq_norm_sum_le_of_offdiag`: if the off-diagonal sum is at most `-(1 - ε) * ∑ ‖W i‖ ^ 2` then `‖∑ W i‖ ^ 2 ≤ ε * ∑ ‖W i‖ ^ 2`.
- `gamma_identity`: if `∑ ‖W i‖ ^ 2 ≠ 0` then `‖∑ W i‖ ^ 2 = (1 + Γ) * ∑ ‖W i‖ ^ 2` and `-1 ≤ Γ` for `Γ` the off-diagonal sum divided by `∑ ‖W i‖ ^ 2`.
- `collision_free_energy`, `no_cancellation_common_phase`: if every `W i` is `0` or of modulus `1`, `∑ ‖W i‖ ^ 2` is the number of non-zero entries; if the non-zero entries all equal one unit number `w`, `‖∑ W i‖` is that number.
- `char_orthogonality`: for `Q > 0`, `(1 / Q) * ∑ k < Q, e (k (z - c) / Q) = if Q ∣ z - c then 1 else 0`.
- `dispersion_identity_one`, `dispersion_identity`: for `Q`, `M > 0` and `W : ZMod Q → ZMod M → ℂ`, `∑ k, ∑ j, ‖∑ c, ∑ y, W c y * e (k c / Q + j y / M)‖ ^ 2 = Q * M * ∑ c, ∑ y, ‖W c y‖ ^ 2` (and the one-dimensional version).

Not formalized: the Chinese remainder parametrization of the candidates, the factorization of the Fourier coefficients, the pairing and collapse identities, and the identification of the family `W` with the candidate sets. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the module; not yet built independently.

## The ball of one base: equidistribution of residues (`ThreePrimesAllBlocksM54` to `ThreePrimesSharpRangeM59`)

Notation. Fix an integer `p >= 2`, a radius `0 < r < 1/2` and a target `θ j` at every level. `ball θ r p n` is the set of integers `0 <= x < p ^ n ^ 2` with `‖x / p ^ j ^ 2 - θ j‖ < r` for `1 <= j <= n`, and `E F q` is the `ℓ¹` distance from uniform of the residues modulo `q` of a uniform element of the finite set `F`. Level `j` has `T p j = p ^ (2 j - 1)` possible digits.

- `ThreePrimesAllBlocksM54`: a bound for the character sum over one block (`dirichlet_bound`, `block_factor`); a nonzero frequency modulo `q` prime to `p` cannot be resonant on many consecutive levels (`exists_resonance_free`); `E` of the whole ball is at most an end-term error plus `ρ ^ G` times a collision term (`allBlocks`, `allBlocks_zero`, `allBlocks_targets`); `mem_ball_iff` identifies the recursively defined ball with the set above.
- `ThreePrimesAllModuliM55`: exponential decay of `E` for all `q <= p ^ (α N)` prime to `p`; `E <= C exp (-c sqrt N)` for `log_p q <= c0 N ^ (3/2)` with `c0 ^ 2 < 2 log (1/ρ) / (5 log (1/r))`; `E -> 0` if `log q_N = o(N ^ (3/2))`. Targets `0`, and arbitrary targets when `1 < 2 r p`, with constants chosen before the targets in the two decay statements.
- `ThreePrimesSegmentsM56`: the worst initial segment satisfies `D (m+1) <= (2 r T E m + 4 D m) / (2 r T - 2)` when `1 < r T`, hence the same ranges of moduli; the count of the elements of the ball in an interval which pass two further tests to coprime bases `b`, `c`; the law modulo `(q1, q2)` with `q1 ∣ p ^ m ^ 2` is close to a product.
- `ThreePrimesDepthsM57`: for `b`, `c` coprime to each other and to `p` there is `ε > 0` such that on a whole period the count with further depths up to `ε N ^ (2/3)` is asymptotic to the main term; the same for depths `o(N ^ (2/3))`.
- `ThreePrimesLimitsM58`: moduli at which the ball with targets `0` stays biased. For `q = p ^ K ^ 2 - 1` with `N >= K` and `2 K ^ 2 - N ^ 2 -> ∞` the mean of `e (h X / q)` tends to `sin (2 π h r) / (2 π h r)`; when `2 K ^ 2 + 1 = L ^ 2`, `N >= L` and `3 K ^ 2 - N ^ 2 -> ∞` it tends to a product of two such factors; consequently `E` stays away from `0` at the first moduli.
- `ThreePrimesSharpRangeM59`: the second statement of `ThreePrimesAllModuliM55` for the larger range `c0 ^ 2 < 2 log (1/ρ) / log (1/r)`; the form of the proof was proposed by ChatGPT.

These are statements about one base (with two further bases only in the counting statements named above). Nothing is claimed about the three balls at comparable depths, and nothing about novelty. No hypothesis from the literature is assumed.

Each module has an axiom file; `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the modules; not yet built independently.

## Forced digits, initial segments, neighbouring radii (`ThreePrimesDigitsM60` to `ThreePrimesElementaryM63`)

Same notation as in the previous section; `D n` is the worst `ℓ¹` distance from uniform of the residue counts of an initial segment of the ball of depth `n`, divided by the size of the whole ball, and `q` is the modulus.

- `ThreePrimesDigitsM60`: a uniform integer with `m` base-`p` digits, some fixed arbitrarily, and any disjoint intervals of free places: the residues modulo `q` prime to `p` are within the product of `2 b (q - b) / (q p ^ t)`, `b = p ^ t % q`, of uniform, hence within `q ^ (F + 1) / p ^ (m - F)` with `F` fixed places; the case of an odd `p`, `N ^ 2` digits and the modulus `2 ^ s`; the last block of the ball conditionally on the lower part, with `|H - 2 r T| <= 1` for the number `H` of admissible digits.
- `ThreePrimesPrefixM61`: `D (m + 1) <= (q + 3) (K m / K (m + 1)) D m` with `K` the size of the ball, and the forms `(q + 8) / (2 r T - 2)` and `(q + 3) / (2 r T - 1)`; `D N <= exp (-c N ^ 2)` for `q <= p ^ (α N)`, `α < 2`, `c < (1 - α / 2) ^ 2 log p`; bounds near the size of the last block; every interval costs at most `2 K D`.
- `ThreePrimesParentsM62`: a certificate `E <= sqrt W + β` for the distance `E` of the residues of the ball; the two-sided bound with the lower ball kept; at `q = p ^ (2 m + 1) + 1` the sum of `k` top digits occupies few classes and stays away from uniform; the distance between the balls of two radii; a change of the radius by `o(1/N)` does not matter in the limit (from above when the radius is not `a / p ^ k`); at `p = 3` the radius `1/3` is exceptional.
- `ThreePrimesElementaryM63`: one complete list of a ball confirms several consecutive records (`group_records_finite` needs no records beyond the group); one block alone cannot contract a frequency when `T / q` is small; an identity for three differences `K (ρ - 1/ρ)`; if every `‖d / p ^ j ^ 2‖` is small then `p ^ K ^ 2` divides `d`, so successful parameters of finitely many affine tests lie in one residue class; forcing exact zeros at the low squares and bounding the rest by size cannot certify less than `3/8` for the primes `2, 3`, or `1/2` for `2, 3, 5`.

No record computation is formalized. These are elementary statements, nearly all about one base. Nothing is claimed about the three balls at comparable depths, and nothing about novelty. Some of the statements of the last module were proposed by ChatGPT. No hypothesis from the literature is assumed.

Each module has an axiom file; `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the modules; not yet built independently.

## A larger constant for moduli up to `p ^ (c0 N ^ (3/2))` (`ThreePrimesSigmaM64`)

Same notation as above, targets `0`. Let `σ(r)` be the supremum over `u >= 1/2` of `|sin (π r u) / (π r u) * cos (π (1 - r) u)|`.

- `sigma_pos`, `sigma_lt_one`: `0 < σ(r) < 1` for `0 < r < 1/2`.
- `block_sigma`: for every `ρ > σ(r)` and all large levels `j`, the mean of the character over the digits of one block has modulus at most `ρ` at every `x` with `‖x‖ >= 1 / (2 p ^ (2 j - 1))`.
- `prod_runs`: a product bound over consecutive runs of different lengths.
- `sigma_decay`: if `c0 > 0` and `c0 ^ 2 < 4 log (1 / σ(r)) / log (1 / (2 r))`, there are `C, c > 0` with `E <= C exp (-c sqrt N)` for all `N` and all `q` prime to `p` with `log_p q <= c0 N ^ (3/2)`.
- `targets_decay`: the same for arbitrary targets with `1 < 2 r p`, with `(1 + cos (π r / 8)) / 2` in place of `σ(r)`; `decay_of_factor` is the common argument.

This enlarges the constant of `ThreePrimesAllModuliM55` and `ThreePrimesSharpRangeM59`; the exponent `3/2` is the same. No constant is claimed to be sharp, and nothing about novelty. One base only. No hypothesis from the literature is assumed.

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the module; not yet built independently.

## Hölder's inequality over groups of levels (`ThreePrimesHolderM65`)

Same notation as above: one base `p`, the ball of depth `N`, a modulus `q` prime to `p`. A group is a set of consecutive levels `a < j <= b` with `p ^ (b ^ 2 - a ^ 2) >= q`.

- `digit_inj`: inside a group the balanced mixed-radix digits of a frequency determine it modulo `q`.
- `holder_bound`: if the factor of every level is at most `ρ` away from `0`, then with `P` disjoint groups of total length `n` the sum over the frequencies of the squared products is at most `(1 + 10 ρ ^ (2 P - 2) / r ^ 2) ^ (n / P)`.
- `holder_E`, `holder_count`: the resulting bound for the distance from uniformity of the residues of the ball.
- `power_decay`, `power_decay_zero`: for `log_p q <= C N ^ (2 - δ)`, `0 < δ <= 1`, the distance is at most `C' exp (-c' N ^ δ)`.
- `log_limit`, `log_limit_sigma`: the distance tends to `0` uniformly for `log_p q <= c N ^ 2 / log N`, with `c < 2 log (1 / ρ)`; for targets `0` every `c < 2 log (1 / σ(r))`.

## Every residue class of the ball (`ThreePrimesPointwiseM66`)

The same argument with the first powers of the factors bounds each class separately. Write `Δ = max_z |q #{x in ball : x ≡ z mod q} / #ball - 1|`.

- `holder_sup`: with `2 P` groups, the sum over the frequencies of the products of the absolute values is at most `(1 + 10 ρ ^ (2 P - 2) / r ^ 2) ^ (n / (2 P))`.
- `sandwich`: the ball lies between two sets with independent top digits and radii `r - ε`, `r + ε`, where `ε = 1 / p ^ (2 m + 1)`.
- `pointwise_count`: an explicit bound for `Δ`.
- `pointwise_limit`, `pointwise_zero`: `Δ -> 0` uniformly for `log_p q <= c N ^ 2 / log N` with some `c > 0` (any `c < log (1 / ρ)` for a family of targets with block factor `ρ`).
- `pointwise_power`: for `log_p q <= C N ^ (2 - δ)`, `Δ <= C' exp (-c' N ^ δ)`.
- `pointwise_comparable`: for every `η > 0` there is `c > 0` with `Δ <= exp (η N) - 1` for all large `N` and `log_p q <= c N ^ 2`.
- `set_count`: the same relative error for any set of classes.
- `family_zero`, `family_targets`: the hypotheses hold for targets `0` with every `0 < r < 1/2`, and for arbitrary targets when `1 < 2 r p`.

One base only; no constant is claimed to be sharp, and nothing is claimed about novelty. The consequences for several bases are not stated in these modules. No hypothesis from the literature is assumed.

Axiom files: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the modules; not yet built independently.

## Every residue class on intervals (`ThreePrimesIntervalsM67`)

Same notation as for `ThreePrimesPointwiseM66`.

- `interval_classes`: suppose every residue class modulo `q` of the ball of depth `n` has relative error at most `Δ`, and an interval `[lo, hi)` contains `k >= 1` complete blocks `Q t + [0, Q)`, `Q = p ^ (n ^ 2)`, with `t` in the window of radius `r - 1 / p ^ (2 n + 1)`, where `k` counts all such blocks. Then every residue class of the ball of depth `n + 1` inside the interval has relative error at most `Δ + 8 (1 + Δ) / k`. No coprimality is used.

The constant `8` is not claimed to be sharp. The consequences for intervals of positive proportion and for several bases are not stated in this module.

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the module; not yet built independently.

## Every residue class on short intervals (`ThreePrimesShortM68`)

Same notation as for `ThreePrimesPointwiseM66`.

- `adm_convex`: the condition on one digit holds on an interval of values of the lower part.
- `convex_classes`: if every residue class modulo `q` of the balls of depths `n <= m < N` has relative error at most `Δ`, then for every order-connected set `C` and every class `z`, `|q #(ball N ∩ C ∩ z) - #(ball N ∩ C)| <= Δ #(ball N ∩ C) + (1 + Δ) 8 ^ (N - n) #(ball n)`.
- `short_classes`: the same for `log_p q <= c n ^ 2 / log n`, uniformly in `N >= n`.
- `short_power`: for every `0 < κ <= 1` there is `c > 0` such that every class gets its share, up to an error which tends to `0`, on every order-connected set which carries at least `p ^ (κ N ^ 2)` elements of the ball of depth `N`, uniformly for `q` prime to `p` with `log_p q <= c N ^ 2 / log N`.

`short_classes` and `short_power` are stated for a `Family` of targets; the instances are `family_zero` and `family_targets` of `ThreePrimesPointwiseM66`. One base only. The constant `8` is not claimed to be sharp, and nothing is claimed about novelty. The consequences for several bases are not stated.

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the module; not yet built independently.

## Sharper forms of the short-interval statements (`ThreePrimesRefineM69`)

Same notation as for `ThreePrimesShortM68`.

- `mixed_digit`, `convex_classes4`, `interval_four`: at most two top blocks have both admissible and inadmissible lower parts, and an interval cuts at most two more, so `8` becomes `4`: for every order-connected set `C` the error is at most `Δ #(ball N ∩ C) + (1 + Δ) 4 ^ (N - n) #(ball n)`, and for an interval with `k` complete blocks of an inner window the relative error is at most `Δ + 4 (1 + Δ) / k`.
- `Endpoint`, `endpoint_of`, `endpoint_family`: for a family of targets with a common block factor `ρ`, `a = log (1 / ρ)` and `0 <= α < 1`, the relative error of every class is `O ((log N) ^ (α - 1))` uniformly for `log_p q <= a N ^ 2 / (log N - α log log N)`.
- `short_of_endpoint`: for any `a` for which `Endpoint` holds (a premise), `0 < κ < 1`, the same on every order-connected set with at least `p ^ (κ N ^ 2)` elements of the ball, for `log_p q <= a κ N ^ 2 / (log N - α log log N)`.
- `short_upper`: for `0 < κ <= 1` and `η > 0` there is `c > 0` with `q #(class) <= exp (η N) #(set)` for every such set and `log_p q <= c N ^ 2`.
- `initial_ball`, `ball_card_lower`, `short_limit`: for targets `0` and `p ^ (-(2 n + 1)) < r` the ball of depth `N` meets `[0, p ^ (n ^ 2))` in exactly the ball of depth `n`; with the lower bound for its size and the biased moduli `p ^ (K ^ 2) - 1`, for `0 < κ < 1` and `δ > 0` and large `N` there are `q` prime to `p` with `log_p q <= (κ / 2 + δ) N ^ 2`, an order-connected set with at least `p ^ (κ N ^ 2)` elements, and a class (all depending on `N`) with relative error at least a positive constant.

Not in this module: the case `a = log (1 / σ(r))` of the endpoint, the equality case `p ^ (-(2 n + 1)) = r` of `initial_ball` (the identity holds there too, with the same proof), the limit with `κ / 3` (it needs the Pell numbers of `ThreePrimesLimitsM58`'s second theorem), the constant `5`, and the consequences for several bases. One base only; no constant is claimed to be sharp, and nothing is claimed about novelty.

Axiom file: `propext`, `Classical.choice`, `Quot.sound` only (13 declarations). Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the module; not yet built independently.

## Elementary steps of the lower bounds for the constant `K` (`ThreePrimesEliminationM71`, `ThreePrimesFullWindowM72`, `ThreePrimesTwoLevelExampleM73`)

For levels `q = p ^ (n ^ 2)` and `0 < r < 1 / 2` the dead zone of order `m` of a level `q` is `[(m + r) q, (m + 1 - r) q]`. These modules formalise the elementary steps used in Section 3.15 of the current article (the eventual lower bounds for the constant `K` such that every `(x, K x]` contains a witness, and the finite-depth bounds); the numerical certificates themselves (exact interval enclosures along the continued fraction of `sqrt (log p' / log p)`) are programs, not Lean.

`ThreePrimesEliminationM71`:
- `dead_zone`: if `(m + r) q <= x <= (m + 1 - r) q` then `r q <= |x - n q|` for every integer `n`.
- `zone_cover`, `no_witness_window`: if `m + r <= (1 - r) u` and `r u <= 1 - r`, every `y` with `r q <= y <= (m + 1 - r) q` lies in a dead zone of the level `q` or of the level `u q`; with `K r <= m + 1 - r` the whole window `[r q, K r q]` is covered (one good pair of levels gives `K >= (m + 1 - r) / r`).
- `candidate_identity`: for `b = m q_k + l q_{k-1}`, `a = m p_k + l p_{k-1}`, `beta (alpha q_k + q_{k-1}) = alpha p_k + p_{k-1}`, `|q_k p_{k-1} - p_k q_{k-1}| = 1` and `x = q_{k-1} / q_k`: `|b| |b beta - a| = |m + l x| |m - l alpha| / (alpha + x)`.
- `Closed`, `Recurrent`, `eventually_recurrent`, `recurrent_closed`, `pruning_periodic`, `pruning_nonempty`, `infinitely_many_good`: the graph step. A sequence in a finite set which follows the edges of a relation `E` from some index on visits eventually only vertices of every set that contains all sets in which each vertex has a predecessor and a successor (so of the pruned graph); if `E` has at most one successor inside that set, the sequence is eventually periodic. `infinitely_many_good` takes the non-periodicity of the continued fraction (Lagrange and Gelfond-Schneider) as a hypothesis, since the Gelfond-Schneider theorem is not in Mathlib.

`ThreePrimesFullWindowM72` (imports M71):
- `full_window`: if `r u <= 1 - r` and `r q <= y <= (1 - r) u q`, then `y` lies in a dead zone of `q` or in the zone of order `0` of `u q`.
- `full_window_ext`: if `i + r <= (1 - r) u`, the same holds up to `y <= (i + 1 - r) q`.
- `window_ratio`: with `K r <= (1 - r) u` the whole window `[r q, K r q]` is covered.

`ThreePrimesTwoLevelExampleM73` (imports M71):
- `example_window`: for `r = 1 / 10`, `u = 3 / 2`, every `y` with `q / 10 <= y <= 29 q / 10` lies in a dead zone of `q` or of `(3 / 2) q` (a window of ratio `29`, longer than the full window of M72, which ends at `1.9 q`).

Not in these modules: the exact certificates, the bad-block proposition, the error terms `O (|b beta - a| ^ 2)` of the candidate expansion, and the Gelfond-Schneider theorem. Axiom files: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and the pinned Mathlib with the `lean` command by the author of the modules (8 December 2026); not yet built independently.

## Chains of linked levels (`ThreePrimesChainsM74`)

For levels `q = p ^ (j ^ 2)` of the three bases and `rho = (1 - r) / r > 1`, two levels `q < q'` are linked if `q' <= rho q`. A chain is a strictly increasing finite sequence of levels, each linked to the next (Proposition 3.47 (a) of ThreePrimesIII).
- `chain_no_same_base_near`: if the first level of the chain exceeds `Q0`, where `Q0` satisfies `p ^ (2 a + 1) <= rho ^ 3 -> p ^ (a ^ 2) <= Q0` for every base `p` and `a >= 1` (the number `q_0(r)` of the article has this property by its definition; it is a hypothesis here), then two elements of the chain which are at most three steps apart have different bases.
- `chain_le_three`, `chain_distinct_bases`: such a chain has at most three elements (pigeonhole on the three bases) and its elements have pairwise different bases.
- `chain_span`: for a chain with at most three elements, `rho q_m <= rho ^ 3 q_1`, that is `(1 - r) q_m / (r q_1) <= rho ^ 3`.
- `ratio_le`, `mono_le`: the chain of links bounds `q (i + d) <= rho ^ d q i`, and a strictly increasing chain is monotone.

Not in this module: parts (b) and (c) of the proposition (the window outside all dead zones, and the effective length of the free interval by a lower bound for linear forms in logarithms) and the evaluation of `q_0(r)`. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib; Claude, 9 December 2026.

## Close integer points and the plane relation (`ThreePrimesGapM14`, `ThreePrimesPlaneM15`)

- `ThreePrimesGapM14`: let `v = (1, alpha, beta)` with `|alpha|, |beta| <= 1`; an integer point `(n, m, l)` with `n >= 1` is `delta`-close to the ray of `v` when `|m - alpha n| <= delta` and `|l - beta n| <= delta`. `cross_bounds_M14` bounds the cross product `h` of two close points (a small integer vector orthogonal to the first, so `h . v` is very small); `proportional_M14`: if `|h . v| >= phi(||h||)` for all nonzero integer `h`, with `phi` antitone and large enough at the relevant size, the two points are proportional.
- `ThreePrimesPlaneM15`: `relation_M15`: for `d = K (rho - 1/rho)`, `d' = K (sigma - 1/sigma)`, `e = K (rho sigma - 1/(rho sigma))` one has `K^2 ((e^2 - d^2 - d'^2)^2 - 4 d^2 d'^2) = d^2 d'^2 e^2`; `rational_sq_M15`: if `d, d', e` are nonzero integers, then `K^2` is rational (three points of one family in an exact plane).

## Single classes of the ball: the constant sigma(r) (`ThreePrimesSigmaClassesM70`)

For the targets `0` the factor of one block is at most `sigma(r) + o(1)` at the radius `r` (`ThreePrimesSigmaM64`). The sandwich of the ball uses the radii `r +- epsilon` with `epsilon = 1 / p^(2m+1)`; the sets of digits for these radii are nested with the one for `r`, so their uniform laws differ by `O(epsilon / r)`. `nested_mean`: for `A` contained in `B` the means differ by at most `2 (|B| - |A|) / |B|`; `J_mono`, `card_J_bounds`: the digit sets for nearby radii; `factor_near`: the factor at a radius within `epsilon` of `r`; `endpoint_sigma`: the endpoint statement for every `a < log (1 / sigma(r))`; `short_sigma`: the larger range on short sets for every such `a`. Not in this module: the endpoint `a = log (1 / sigma(r))` itself, which needs a rate in `block_sigma`. Claude, 6 December 2026; checked by nobody else.

Axiom files of M14, M15 and M70: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib on 10 December 2026 (M14 with one unused-variable warning, M15 with a deprecation warning for the import `Mathlib.Data.Real.Basic`).

## The window outside the zones of order 0 (`ThreePrimesWindowM75`)

Abstract form of part (b) of the restatement of Proposition 3.47 (chains of dead zones of order 0; Section 3.17 of ThreePrimesIII). Let `0 < r`, `rho > 1` with `r (1 + rho) = 1`, and let `q : N -> R` be a strictly increasing, positive, unbounded enumeration of the levels, whose zone of order 0 is `[r q l, (1 - r) q l]`. Assume the conclusion of part (a) in this form: from an index `N0` on, for every `i` there is `j` with `i <= j <= i + 2` and `rho q j < q (j + 1)` (a broken link; a chain beyond the cutoff has at most three levels).

- `window`: for every `K > rho ^ 3` there is `x0` such that for every real `x >= x0` there is `y` with `x < y <= K x` which lies in no zone `[r q l, (1 - r) q l]`. The proof takes the first index `i` with `(1 - r) q i >= x`, then the first broken link `j >= i` (at most two steps further, so `q j <= rho ^ 2 q i` and `(1 - r) q j <= rho ^ 3 x`), and a point just above `(1 - r) q j`.
- `ratio_run`: inside a run of linked levels `q (i + d) <= rho ^ d q i`.

Not in this module: the passage from the chains of `ThreePrimesChainsM74` to the abstract form, part (c) (the effective length of the gap by Matveev's theorem), the evaluation of `q_0(r)`. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib; Claude, 10 December 2026.

## The integer window with shifted zones (`ThreePrimesIntegerWindowM76`)

Step 3 of part (c) of the restatement of Proposition 3.47 (chains of dead zones of order 0; Section 3.17 of ThreePrimesIII). Let `0 < r`, `rho > 1` with `r (1 + rho) = 1`, let `q : N -> R` be a strictly increasing, positive, unbounded enumeration of the levels, and `t : N -> R` shifts with `0 <= t l <= 1`, so that the shifted zone of order 0 of the `l`-th level is `[r q l + t l, (1 - r) q l + t l]`. Assume the abstract conclusion of part (a) as in `ThreePrimesWindowM75` (from `N0` on, among `rho q j < q (j + 1)` with `i <= j <= i + 2` at least one holds) and the hypothesis (gap): from `N1` on, every broken link `rho q i < q (i + 1)` has `r q (i + 1) - (1 - r) q i > 2`.

- `integer_window`: for every `K > rho ^ 3` there is `k0` such that for every integer `k >= k0` there is an integer `k'` with `k < k' <= K k` which lies in no shifted zone. The proof takes the first level whose shifted zone ends at or after `k + 1`, the first broken link `j` at or after it (at most two steps further, so `(1 - r) q j <= rho ^ 3 (k + 1)`), and the least integer above `(1 - r) q j + 1`.

Not in this module: the passage from the levels `p ^ (j ^ 2)` and the chains of `ThreePrimesChainsM74` to the abstract property, the bound for the gap (a lower bound for a linear form in three logarithms, by the theorem of Matveev), and the evaluation of `q_0(r)`. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib; Claude, 11 December 2026.

## From the chains of levels to the windows (`ThreePrimesLevelsWindowM77`, `ThreePrimesIntegerLevelsM78`)

These modules join `ThreePrimesChainsM74` (chains of linked levels `p ^ (j ^ 2)` have at most three elements beyond a cutoff `Q0`), `ThreePrimesWindowM75` and `ThreePrimesIntegerWindowM76` (the windows for an abstract enumeration of the levels) for the actual levels, in the restatement of Proposition 3.47 (chains of dead zones of order 0; Section 3.17 of ThreePrimesIII).

- `ThreePrimesLevelsWindowM77.broken_link`: for a strictly increasing enumeration `lev p b j i = (p (b i)) ^ (j i ^ 2)` with `Q0 < lev i` from `N0` on, among the links `i, i + 1, i + 2` one is broken, `rho lev j' < lev (j' + 1)` (four linked levels would be a chain of four elements, against `chain_le_three`, applied to the shifted enumeration). `window_levels`: for an unbounded enumeration containing every level and `K > rho ^ 3` there is `x0` such that every window `(x, K x]`, `x >= x0`, contains a number outside the zones `[r q, (1 - r) q]` of all levels `q = p c ^ (a ^ 2)` (part (b)).
- `ThreePrimesIntegerLevelsM78.integer_window_levels`: for shifts `ts c` in `[0, 1]` (in the article `(1, 0, 0)` for the bases `(2, 3, 5)`), an enumeration in which every pair (base `c`, index `a >= 1`) occurs, and the gap hypothesis (from some index on every broken link has `r lev (i + 1) - (1 - r) lev i > 2`), for every `K > rho ^ 3` there is `k0` such that every integer `k >= k0` has an integer `k'` with `k < k' <= K k` outside all shifted zones `[r q + ts c, (1 - r) q + ts c]` (part (c)).

Not in these modules: the evaluation of the cutoff `q_0(r)` (the hypothesis of `ThreePrimesChainsM74`) and the gap hypothesis itself (a lower bound for a linear form in three logarithms, by the theorem of Matveev). Axiom files: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib; Claude, 11 December 2026.

## A witness-free stretch from two linked levels (`ThreePrimesTwoLevelsM79`)

The proposition of the working article on the window constant: two levels `q`, `q'` with shifts `t`, `t'` whose zones of order 0 overlap, `r q' + t' <= (1 - r) q + t`, leave no witness in `[r q + t, (1 - r) q' + t']`, so every constant `K` which works from `x0 <= r q + t - 1` satisfies `(1 - r) q' + t' < K (r q + t)`. Here `nrm x = |x - round x|` is the distance to the nearest integer.

- `nrm_ge`: if `r <= x <= 1 - r` then `r <= nrm x` (the dead zone of order 0).
- `not_both`: if `r q' + t' <= (1 - r) q + t`, no real `k` with `r q + t <= k <= (1 - r) q' + t'` has both `nrm ((k - t) / q) < r` and `nrm ((k - t') / q') < r`.
- `K_lower`: if every real window `(x, K x]`, `x >= x0`, contains an integer `k` for which a predicate `W` holds that implies both tests (for example "`k` is a witness"), `K > 0` and `x0 <= r q + t - 1`, then `(1 - r) q' + t' < K (r q + t)`.

Not in the module: the passage to the levels `p ^ (j ^ 2)` and to the bound `K > rho u (1 - 1 / (r q))` (arithmetic), and the lists of pairs of levels (computer-assisted). Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib; Claude, 12 December 2026.

## The lattice step of the complete list of pairs of levels (`ThreePrimesLatticeM80`)

Lemma 5.6 of the working article lists all pairs of levels `q = p ^ (a ^ 2) < q' = p' ^ (b ^ 2)` of two different bases with `q' / q <= 19` and `b >= 5`: they correspond to integer points `(a, b)` of a lattice, and the reduction below makes the enumeration finite. Here `theta` is real, `(p0, q0)`, `(p1, q1)` are two consecutive convergent vectors of `theta` (determinant `p0 q1 - p1 q0 = +-1`, `q0, q1 > 0`, `|q0 theta - p0| q1 < 1`).

- `lattice_y`: if `(a, b)` are integers with `q0 <= b < q1`, `b theta - a > 0` and `b (b theta - a) <= 5 / 2`, then `(a, b) = x (p0, q0) + y (p1, q1)` with integers `x`, `y` and `|y| <= 3` (Cramer's rule: `y = +-(b p0 - a q0) = +-(q0 delta - b delta0)`, `delta = b theta - a`, `delta0 = q0 theta - p0`).

Not in the module: the numerical hypothesis `b (b theta - a) < 2.07` for the pairs of levels with `q' / q <= 19` (inequalities for the logarithms of `2, 3, 5`) and the computer enumeration of the candidates for `b < 10 ^ 80`. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib; Claude, 12 December 2026.

## The covering step of the multiples of a convergent (`ThreePrimesCoveringM81`)

Propositions 5.8 and 5.9 of the working article (unbounded partial quotients, and partial quotients `>= 100` infinitely often, of `sqrt(ln p' / ln p)`) use the multiples `g (p_n, q_n)` of a convergent: the pair of levels `g (p_n, q_n)` has `ln (q' / q) = g^2 L`, where `L = L_0 > 0` is small when the next partial quotient is large. The squares `g^2 L` have gaps `(2 g + 1) L`, and the step below finds the multiple that lands in a prescribed interval.

- `gap`: if `0 < L < t` there is a natural number `g >= 1` with `g^2 L < t <= (g + 1)^2 L`; hence `0 < t - g^2 L <= (2 g + 1) L` (Proposition 5.8, with `t = ln rho`).
- `covering`: if `0 < t1`, `0 < L`, `36 L < t1` and `(49 / 36) t1 <= t2`, there is a natural number `g >= 7` with `t1 <= g^2 L <= t2` (Proposition 5.9, with `t1 = ln 2.75`, `t2 = ln 4`).

Not in the module: the size of `L_0` in terms of the partial quotient, the identity `q_n delta_n = 1 / M_n`, and the bound of Matveev for the overlap of the two levels (analytic inputs). Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 warnings); Claude, 14 December 2026.

## Sharpened gap and covering bounds (`ThreePrimesTightGapM82`)

The article's proofs of Propositions 5.8 and 5.9 were tightened on 17 December 2026 (ChatGPT's audit of 16 December): the looser gap `(2 g + 1) L` and the uniform ratio `(7/6)^2` for all `g >= 7` are replaced by a sharper gap and a split at `g = 7` versus `g >= 8`. This module proves the sharpened bounds directly over the reals (unlike the earlier private naturals-only draft `M82Grid`), reusing the witnesses of `ThreePrimesCoveringM81.gap` and `.covering`.

- `gap2`: for `0 < L < t`, with `g` the witness of `ThreePrimesCoveringM81.gap` (`g >= 1`, `g^2 L < t <= (g+1)^2 L`): `0 < t - g^2 L <= 2 sqrt(t L) - L` (Proposition 5.8, sharpened). Certificate: `4 t L - (d + L)^2 = w ((2 g + 1) L - d) >= 0`, `d = t - g^2 L`, `w = (2 g - 1) L + d`, both factors nonnegative since `g >= 1`.
- `covering2`: for `0 < t1`, `0 < L`, `36 L < t1`, `64 t1 <= 49 t2` and `49 L <= t2`, there is a natural number `g >= 7` with `t1 <= g^2 L <= t2` (Proposition 5.9, sharpened): `g = 7` directly (using `49 L <= t2`) if `t1 <= 49 L`, else `g >= 8` (ratio `(8/7)^2` instead of `(7/6)^2`, using `64 t1 <= 49 t2`).

Not in the module: the analytic inputs behind `L_0`, `t1`, `t2` (the size of the partial quotient, the identity `q_n delta_n = 1 / M_n`, the bound of Matveev), as for M81. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, targeted build; a full-repository rebuild was not attempted in this environment); Claude, 17 December 2026.

## The growth estimate behind an explicit wait for buffered integers (`ThreePrimesBufferedWaitM85`)

ThreePrimesIIIJournal's new Corollary "explicit wait, not asymptotic" (21 December 2026, making the earlier purely qualitative Lemma "buffered integers exist" explicit) needs the growth estimate: once a period's own logarithm exceeds `25 W^2 / (4 log 2)`, the gap to the next period of the same base exceeds `5 W`.

- `growth_exceeds`: for real `p >= 2`, `j > 0`, `W > 0`, if `j^2 log p > 25 W^2 / (4 log 2)` then `(2 j + 1) log p > 5 W`. Proved via `(2j+1) log p > 2j log p >= 2 sqrt(j^2 log p * log 2) > 5 W`, the middle step from `log p >= log 2` (since `p >= 2`) and the last from the hypothesis.

Not in the module: the combinatorial covering step (three excluded sub-intervals of length at most `W` cannot cover a search range of length `4 W`, so a surviving point exists -- an elementary pigeonhole fact, not attempted here for lack of time rather than any doubt about it), and the translation into statements about actual periods `p ^ (j ^ 2)` of the bases `2, 3, 5` and the definition of "buffered integer" itself. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only (no `Classical.choice` needed in fact, but reported alongside the standard three). Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry); Claude, 21 December 2026.

## The cyclic interleaving identity behind a sharper mass-lemma constant (`ThreePrimesCyclicIdentityM86`)

ThreePrimesIV's new Section 5.6 (21 December 2026, recording ChatGPT's Hourly1747 findings about the mass/lift machinery of a random-translation density construction, since the construction's own article, ThreePrimesIIIJournal, is closed to further edits) needs an elementary cyclic identity: for a finite cyclic index set and reals `a i`, `b i`, twice the absolute value of the sum of `b i - a i` is at most the sum of `|b i - a i| + |a (i+1) - b i|`.

- `cyclic_interleave`: for `n > 0` and `a b : ZMod n -> R`, `2 * |sum i, (b i - a i)| <= sum i, (|b i - a i| + |a (i+1) - b i|)`. Proved directly for reals (shorter than, and not dependent on, ChatGPT's own submitted integer-and-limit route) from the telescoping identity `sum i, (a (i+1) - a i) = 0` (summing over the finite cyclic group `ZMod n` via the bijection `i -> i+1`, `Equiv.sum_comp (Equiv.addRight 1)`) and the triangle inequality (derived from `abs_le`, `neg_abs_le`, `le_abs_self` directly, since `abs_add` did not resolve by that name in this Mathlib version).

Not in the module: the application to coset sums of a unimodal window (that any two of a window's cosets `L_i`, `L_j` satisfy `|L_i - L_j| <= s_*`), which needs the further fact that sub-sampling a unimodal periodic function in position order preserves unimodality -- not attempted here. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, targeted build); Claude, 21 December 2026.

## Prime-grid rational-weight rigidity (`ThreePrimesGridRigidityM87`)

ThreePrimesIV's new Section 5.9 Corollary "prime grid size with rational weights forces uniformity" (23 December 2026): a rational probability vector on a cyclic grid of prime size, cancelling even one nonzero Fourier frequency, must be uniform.

- `prime_grid_rigidity_core`: for `d` prime and `p : Polynomial ℚ` with `p.natDegree < d`, `p ≠ 0`, if `p` vanishes (`Polynomial.aeval`) at a primitive `d`-th root of unity `ζ : ℂ`, then `p = c • (∑ i ∈ Finset.range d, X ^ i)` for some `c : ℚ`. Proved via Mathlib's own cyclotomic-polynomial theory: `Polynomial.cyclotomic_eq_minpoly_rat` identifies `cyclotomic d ℚ` with the minimal polynomial of `ζ`; `minpoly.dvd` gives `cyclotomic d ℚ ∣ p`; comparing `(cyclotomic d ℚ).natDegree = d - 1` (`Nat.totient_prime`) with the hypothesis `p.natDegree < d` forces the quotient to have degree `0`, i.e. to be a constant; `Polynomial.cyclotomic_prime` identifies `cyclotomic d ℚ` with `∑ i, X^i`. The article's own from-scratch Eisenstein-criterion proof of `Φ_d`'s irreducibility is not reproved here -- Mathlib's own general cyclotomic theory is used directly, since it is already a checked part of Mathlib.

Not in the module: the passage from this polynomial fact to the article's own weight-vector language (identifying `p` with `∑ j, p_j • X^j` and connecting vanishing at `ζ` with the discrete-Fourier-transform condition `P_r = 0` of Lemma "an exact spectral criterion"), the final step `∑ j, p_j = 1 ⟹ c = 1/d`, and the converse direction (uniform weights give a translation-independent `Y`), all elementary once the core fact above is granted. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, targeted build); Claude, 23 December 2026.

## The article's own `F` is literally a cyclotomic polynomial (`ThreePrimesPowerBlockM88`)

ThreePrimesIV's Corollary "the prime-power generalisation" (§5.9) asserts in passing that its own polynomial `F(X) = ∑_{k<p} X^(k*m)` (`m = p^n` a prime power) is -- "up to this substitution" -- the `p^(n+1)`-th cyclotomic polynomial, proved there by hand via the Eisenstein criterion.

- `geomF_eq_cyclotomic`: for `p` prime, `∑ k ∈ range p, X^(k * p^n) = cyclotomic (p^(n+1)) ℚ`. Proved directly from Mathlib's own `Polynomial.cyclotomic_prime_pow_eq_geom_sum`, not re-derived from Eisenstein.

This is only the sub-identity used to identify `F` with a cyclotomic polynomial, not the corollary's own full bidirectional block-equality criterion (`B(z) = 0` for a polynomial `B` at a primitive `p^(n+1)`-th root of unity `z` iff `B`'s coefficients are periodic with period `m`): an initial attempt at that fuller criterion needed index-reindexing lemmas (`Finset.sum_mul_sum`-style reshaping of a double sum into a single sum over `range (p*m)`) that were not assembled cleanly in one pass, so the module was scoped down to this complete, honestly-bounded sub-fact rather than left with a placeholder step; the fuller criterion is left for a later module. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, targeted build); Claude, 23 December 2026.

## The order-two case of the integer-denominator floor (`ThreePrimesIntFloorM89`)

ThreePrimesIV's Lemma "a corrected integer-denominator floor, by cyclotomic order" (§5.9) gives a floor `M^(-2)` on `|P_r|^2` at order `m = 2` (where the relevant root of unity is `z = -1`, so no conjugate-pairing or resultant argument is needed at all), and a sharper `M^(-φ(m))` for `m > 2` (needing the field norm of `A(ζ)` in the cyclotomic field).

- `int_floor_order_two`: for `A : Polynomial ℤ`, if `A.eval (-1) ≠ 0` then `1 ≤ |A.eval (-1)|` (an ordinary integer fact, needing no casting).
- `rat_floor_order_two`: for any nonzero integer `a` and positive integer `M`, `1/M^2 ≤ (a/M)^2`. Stated for a general nonzero integer rather than re-mentioning the polynomial `A`, since `int_floor_order_two` already reduces the article's `A.eval (-1)` to exactly this.

Only the `m = 2` case is formalised here; the `m > 2` case (needing `Algebra.norm`-style machinery over a cyclotomic field extension, not yet assembled) is left for a later module. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, targeted build); Claude, 23 December 2026.

## No transport scheme beats the excess (`ThreePrimesRedistLowerM90`)

ThreePrimesIV's Lemma "the cheapest way to reach the exact cancellation criterion at one level" (§5.9) says redistributing a parent's children to a common target value costs at least the sum of the positive deviations from that value (the "excess"), and that this minimum is achieved.

- `excess_le_total_cost`: for a finite index type `ι`, values `c : ι → ℝ`, a target `μ : ℝ`, and non-negative transport amounts `t : ι → ι → ℝ` satisfying the flow-conservation identity `c i - ∑ j, t i j + ∑ j, t j i = μ` for every `i`, the total amount moved `∑ i, ∑ j, t i j` is at least the excess `∑ i, max 0 (c i - μ)`. Proved by restricting the flow identity to the surplus set `S = {i | μ ≤ c i}`, where the identity sums to exactly the excess, and bounding the result above by the full non-negative sum of outgoing transport over `S`, itself at most the grand total.

Only the lower-bound half is formalised here; no construction achieving the bound (the article's own "rank-one coupling" sketch) is given, and is left for a later module. This module needed several rounds of fixing: a missing import of the real numbers (which silently let `ℝ` auto-bind as an unrelated placeholder type, producing a cascade of unrelated-looking errors), a missing import of `linarith` itself (likewise reported as a baffling "unknown tactic" rather than a clear missing-import message), and one guessed lemma name (`Finset.sum_ite_eq_sum_filter`, which does not exist; replaced with the real `Finset.sum_filter`) -- recorded here as a reminder that import omissions in this environment can produce misleading downstream errors far from their true cause. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation warnings, targeted build); Claude, 23 December 2026.

## The excess is achieved (`ThreePrimesRedistUpperM91`)

Completes `ThreePrimesRedistLowerM90` with the matching achievability half of the same lemma, giving the full two-sided statement for a general finite index set: the minimum transport cost to reach a common target equals exactly the excess.

- `pointwise_identity`: `x - max 0 (x - μ) + max 0 (μ - x) = μ` for every real `x`, `μ` -- the elementary fact the rest of the module is built from.
- `sum_pos_eq_sum_neg`: the positive and negative parts of the deviations from a common mean have equal total mass, `∑ max 0 (c i - μ) = ∑ max 0 (μ - c i)`, when `∑ (c i - μ) = 0`.
- `excess_achieved`: an explicit "rank-one coupling" `t i j = max 0 (c i - μ) * max 0 (μ - c j) / E` (with `E` the total excess; the all-zero coupling when `E = 0`) is a valid non-negative transport scheme reaching the target `μ` everywhere, with total cost exactly `E` -- matching `ThreePrimesRedistLowerM90.excess_le_total_cost`'s lower bound exactly.

This module needed real iteration too, but of a different kind than M90's: the proof strategy itself was sound from the start (the construction was worked out and checked by hand before any Lean was written), and every round of fixing was a genuine Mathlib-API mismatch rather than a wrong idea -- `le_or_lt` turned out not to be the right name for a case split (replaced with a plain `by_cases` on the inequality itself), `Finset.sum_mul` and its reverse direction were easy to confuse (pulling a constant factor out of a sum is `← Finset.sum_mul`, not `Finset.sum_mul`), and `Finset.sum_div` needed its own import (`Mathlib.Algebra.BigOperators.Field`) not pulled in by the more general Finset big-operators imports already present. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style warnings, targeted build); Claude, 23 December 2026.

## The sufficiency half of the prime-power block-equality criterion (`ThreePrimesPowerBlockSuffM92`)

Continues `ThreePrimesPowerBlockM88` (which formalised only that the article's `F(X) = ∑_{k<p} X^(k*m)` equals the `p^(n+1)`-th cyclotomic polynomial) towards Corollary "the prime-power generalisation" (§5.9)'s full criterion: `B(z) = 0` for `z` a primitive `p^(n+1)`-th root of unity iff `B`'s coefficients are periodic with period `m = p^n`.

- `sum_range_mul`: a general-purpose reindexing lemma, for any `AddCommMonoid`: `∑ n ∈ range (p*m), f n = ∑ k ∈ range p, ∑ i ∈ range m, f (i + k*m)`. Proved via the explicit bijection `n ↦ (n/m, n%m)` between `range (p*m)` and `(range p) ×ˢ (range m)` (`Finset.sum_nbij'`).
- `sufficiency`: if `b (i + k*m) = b i` for every `i < m`, `k < p`, then `∑_{n<pm} b n • X^n` vanishes at any root of `F` -- in particular at a primitive `p^(n+1)`-th root of unity, via `sum_range_mul` and `Finset.sum_mul_sum` to factor the polynomial as `(∑_{i<m} b i • X^i) * F(X)`.

This module needed five rounds of fixing, all genuine API/reasoning gaps rather than a wrong approach: `omega` cannot bridge two syntactically different products of the same two numbers (`m * (n/m)` vs `(n/m) * m`) since it treats div/mod-involving nonlinear terms opaquely -- the fix was finding the exactly-right-shaped named lemma (`Nat.mod_add_div'`) rather than fighting `omega` with hints; a forgotten `zero_add` left a trivial residual goal; and a product-of-two-sums needed `Finset.sum_mul_sum` (not `Finset.sum_mul`, which is for a single sum times a scalar) followed by `Finset.sum_comm` to align the resulting nesting order with the other side of the equation, and the resulting outer/inner variable order needed checking against the actual goal state rather than assumed. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation warnings, targeted build); Claude, 23 December 2026.

## The necessity half of the block-equality criterion, completing it (`ThreePrimesPowerBlockNecM93`)

Completes `ThreePrimesPowerBlockSuffM92`'s sufficiency direction with the harder necessity direction (`B(z) = 0 ⟹` periodic coefficients), giving the full bidirectional criterion of Corollary "the prime-power generalisation" (§5.9).

- `coeff_sum_monomials`: coefficient extraction from an explicit sum of monomials, `(∑_{i<N} c i • X^i).coeff i' = c i'` for `i' < N`.
- `necessity`: if `B(z) = 0` for `z` a primitive `p^(n+1)`-th root of unity, `B`'s coefficients are periodic with period `m = p^n`. Follows the same minimal-polynomial route as `ThreePrimesGridRigidityM87`: `F = cyclotomic (p^(n+1)) ℚ = minpoly ℚ z` (`ThreePrimesPowerBlockM88.geomF_eq_cyclotomic` + `cyclotomic_eq_minpoly_rat`), so `B(z) = 0` gives `F ∣ B` (`minpoly.dvd`); comparing degrees (`F` monic of degree `(p-1)*m`, `B` of degree `< p*m` via `Polynomial.natDegree_sum_le_of_forall_le`) gives `B = F * Q` with `Q.natDegree < m`; expanding `Q` as a sum of its own coefficients (`Polynomial.as_sum_range'`) and the product via `ThreePrimesPowerBlockSuffM92.sum_range_mul` and `Finset.sum_mul_sum`, then reading off coefficients with `coeff_sum_monomials`, gives exactly the periodicity.

This module needed four further rounds of fixing on top of the previous modules' lessons, each a genuine gap: an attempted degree bound via a wrong/nonexistent API (`Polynomial.natDegree_sum_le_of_forall_le` needed its real, simpler signature, not a guessed `Finset.max'`-based route that triggered unrelated universe-constraint errors); a `by_cases`/`split_ifs` case split whose two matching `if`-conditions were not recognised as syntactically identical, needing an explicit `subst` in the positive branch and both orientations of the inequality (`hji`, `Ne.symm hji`) fed to `simp` in the negative branch; a missing intermediate fact that the unknown quotient polynomial `Q` (only known to have `Q.natDegree < m`) must first be *expressed* as a sum of its own coefficients (`Polynomial.as_sum_range'`, converted from `monomial` to `c • X^i` form via `Polynomial.smul_X_eq_monomial`) before the reindexing lemma could be applied to it; and, once that fact was added via a bare `rw`, the rewrite silently substituted into *both* occurrences of `Q` in the goal (the one being unfolded and the one still needed intact inside `Q.coeff i` on the other side), needing `conv_lhs =>` to target only the intended occurrence. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style warnings, targeted build); Claude, 23 December 2026.

## Distinct nodes, matching power sums, forces equal weights (`ThreePrimesVandermondeMomentsM94`)

Formalises the closing algebraic step of the lemma "a sparse law is identified by its own first few moments" (§5.9): "the Vandermonde matrix ... is invertible; matching `P_0,...,P_{k-1}` ... forces the two weight vectors on `S` to coincide." In general form, for a field `K`, `n` distinct nodes `v : Fin n → K`, and two weight vectors `c, c' : Fin n → K`: if the first `n` power sums `∑_i c_i·(v_i)^m` and `∑_i c'_i·(v_i)^m` agree for every `m < n`, then `c = c'`.

- `powerSum_eq_mulVec_transpose`: the power-sum map is exactly `(vandermonde v)ᵀ.mulVec c`.
- `moments_determine_weights`: distinct nodes (`Function.Injective v`) give `(vandermonde v).det ≠ 0` (`Matrix.det_vandermonde_ne_zero_iff`), hence `(vandermonde v)ᵀ.det ≠ 0` (`Matrix.det_transpose`), hence `(vandermonde v)ᵀ` is a unit (`Matrix.isUnit_iff_isUnit_det`) and its `mulVec` map is injective (`Matrix.mulVec_injective_iff_isUnit`); matching power sums gives matching `mulVec` images, so injectivity forces `c = c'`.

This module needed only one small, genuine fix: `Matrix.dotProduct` is not a real name (the definition is the bare, un-namespaced `dotProduct`), caught immediately by the first build attempt and corrected. The harder, earlier part of the lemma's own proof -- the quadratic-form argument `Σ q_x|f(ζ^x)|^2 = 0` showing the competing law `q`'s support is contained in the sparse law's own support `S` in the first place, before this Vandermonde step can even apply -- is a separate, more intricate argument not attempted here, left for a later module. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style warnings, targeted build); Claude, 23 December 2026.

## A sparse base-p digit sum determines its own digits (`ThreePrimesDigitSumInjM95`)

Formalises the combinatorial fact underlying the article's own "second, more explicit construction via a product of geometric factors" remark (§5.9, after Corollary "the minimum support needed to cancel only some orders"): for a prime-power base `p ≥ 2` and ANY finite set `S` of digit positions (not required to be an interval or sorted), two digit-assignments `c, c' : ℕ → Fin p` producing the same weighted sum `∑_{s∈S} c(s)·p^s` must agree at every position in `S` -- the fact that makes a product of simple geometric-sum factors (one per required digit position) expand with no collision between its terms.

- `sum_lt_pow`: the weighted sum of digits over any subset of positions below `a`, each bounded by `p-1`, is strictly less than `p^a` itself (a geometric-series bound via `geom_sum_mul`, applied to an arbitrary subset rather than the full interval).
- `digitSum_inj`: proved by `Finset.induction_on_max` (removing the largest position at each step); at the top position `a`, the combined contribution of every smaller position (bounded via `sum_lt_pow`) can never reach a whole extra unit, forcing the two digit-assignments to agree there, then the inductive hypothesis finishes the rest.

This module needed real iteration, mostly from the same cause each time: the file's own first build hit two missing-import errors in a row (`positivity`, then after fixing that, the unrelated-looking cascade traced to a missing `ring` import for a one-line `by ring` deep inside a `Finset.sum_congr`) -- each one producing a wall of seemingly unrelated "unsolved goals" until the real missing import was found, exactly the established lesson from earlier modules this session, confirmed again. Beyond the imports: a `rw` step meant to expand a sum-of-differences into a difference-of-sums didn't match its target pattern (fixed by distributing the multiplication per-term first, via `Finset.sum_congr` and `ring`, before applying `Finset.sum_sub_distrib`); an awkward multi-case `abs_cases` argument for pinning down an integer from a bound on its absolute value was replaced with a cleaner, more direct route (divide the product bound through by the positive common factor via `lt_of_mul_lt_mul_right`, then squeeze the resulting `0 ≤ |d| < 1` to `|d| = 0` with `omega`, treating the absolute-value term as a plain integer atom); and a final `linarith` call failed because it cannot multiply a bare scalar equality through a product term on its own, needing one extra `have` turning the scalar equality into the exact product equality first. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style warnings, targeted build); Claude, 23 December 2026.

## Distinct roots of unity give independent character rows, even with extra columns (`ThreePrimesVandermondeRowsM96`)

Formalises the linear-algebra backbone of the lemma "the real-weight analogue of uniformity: how much freedom survives" (§5.9), specifically its proof's own claim that "the corresponding complex exponentials ... for the distinct frequencies ... are linearly independent functions of `j` (distinct characters of `Z/dZ`)." In general form, for a field `K`, `s+1` distinct nodes `v : Fin (s+1) → K`, and any `d ≥ s+1`: the `s+1` functions `i ↦ (j ↦ (v i)^(j:ℕ))`, each regarded as a vector in `Fin d → K` (a Vandermonde matrix row, extended by `d-(s+1)` extra columns beyond the usual square case), are linearly independent over `K`.

- `linearIndependent_vandermonde_rows`: restricts any vanishing linear combination of the rows to its first `s+1` coordinates, where it becomes exactly a `Matrix.vecMul` equation against a genuine square Vandermonde matrix (`vandermonde v`); since the nodes are distinct, that matrix is invertible (`Matrix.det_vandermonde_ne_zero_iff`, `Matrix.vecMul_injective_iff_isUnit`, mirroring M94's own `mulVec` argument but on the other side of the matrix), forcing every coefficient of the original, wider combination to vanish too.

This module needed only one small fix, the same one as M94's: `Matrix.dotProduct` is not a real name (the definition is the bare, un-namespaced `dotProduct`) -- caught and corrected on the very next attempt once recognised as the same lesson. The remaining steps (`Fintype.linearIndependent_iff`'s exact unfolding, matching the restricted sum to a `vecMul`) went through directly. This is the linear-algebra fact alone; connecting it to the lemma's own dimension count (real and imaginary parts of conjugate-paired frequencies, the separate normalisation constraint, and the resulting affine-subspace dimension `d-1-s`) is not assembled into a single lemma-level module here, left for later. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style warnings, targeted build); Claude, 23 December 2026.

## The quadratic-form expansion behind the identifiability lemma (`ThreePrimesQuadFormExpandM97`)

Formalises the core algebraic rearrangement in the proof of "a sparse law is identified by its own first few moments" (§5.9): "$\Sigma = \sum_x q_x|f(\zeta^x)|^2$... Expanding $|f(\zeta^x)|^2=f(\zeta^x)\overline{f(\zeta^x)}=\sum_{i,i'}c_i\overline{c_{i'}}\zeta^{(i-i')x}$ and summing against $q_x$ gives $\Sigma=\sum_{i,i'}c_i\overline{c_{i'}}Q_{i-i'}$." In general form, for any finite weight function `w`, any coefficients `c`, and any complex `z` (no assumption on `z`, such as `|z|=1`, needed for this step): `∑_x w_x · (f(z^x) * conj(f(z^x)))` equals `∑_i ∑_i' c_i · conj(c_i') · (∑_x w_x · z^(i*x) · (conj z)^(i'*x))`, written throughout as products with natural-number powers rather than negative/`zpow` exponents, to sidestep any modular-arithmetic bookkeeping entirely at this stage.

- `quadform_expand`: proved by expanding the inner product-of-sums at each `x` (`Finset.sum_mul_sum`), swapping the order of the three nested sums (`Finset.sum_comm`, applied twice to bring `x` innermost), then pulling each pair of coefficients `c i`, `conj (c i')` out of the innermost sum (`map_mul`, `map_pow`, `Finset.mul_sum`).

This module needed real debugging, but of a different, more "archaeological" kind than earlier ones: the sum-swap lemma `Finset.sum_comm` repeatedly failed to resolve ("unknown constant") despite being used throughout Mathlib, because it is generated automatically (via `@[to_additive]`) from a multiplicative `Finset.prod_comm` declared in `Mathlib.Algebra.BigOperators.Group.Finset.Sigma`, a module not transitively pulled in by the file's other imports -- a plain-text search for "theorem sum_comm" accordingly found nothing, and the fix was searching for the multiplicative sibling instead and importing its own home file directly. Separately, a `Finset.mul_sum` rewrite was first attempted in the wrong direction (`←`, which looks for the already-distributed form `∑ a·f i` to collapse, not present in either side of that goal) and had to be turned around to its plain, distributing direction. The further simplification of the inner sum to a quantity depending only on `i-i'` (needing `z·conj z=1`), and the reality/moment-matching argument that follows it in the article's own proof, are separate, not attempted here. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style warnings, targeted build); Claude, 23 December 2026.

## Unit-circle exponents collapse to a single difference (`ThreePrimesUnitCircleExponentM98`)

Continues `ThreePrimesQuadFormExpandM97`: formalises the next step of the identifiability lemma's proof (§5.9), "using $\bar z=z^{-1}$ for $z$ on the unit circle", which lets `quadform_expand`'s inner sum collapse from two independent natural exponents to a single one. For `z` with `z * conj z = 1` and any `a, b : ℕ`: `z^a * (conj z)^b` equals `z^(a-b)` when `b ≤ a`, or `(conj z)^(b-a)` otherwise -- matching the article's own single integer exponent `i-i'`, read off by sign.

- `unitCircle_pow_mul_conj_pow`: proved by a case split on `b ≤ a`, in each case writing the larger exponent as the difference plus the smaller one (`omega`), then using `z * conj z = 1` to cancel a matched pair of powers.

This module needed one real fix, a repeat of a lesson from earlier today (M93): a `rw` using the decomposition `a = (a-b)+b` was first applied to the whole goal, which silently rewrote the *other* occurrence of `a` too (inside the goal's own `z^(a-b)` on the right-hand side, via `a` appearing inside the subtraction), corrupting it; the fix was `conv_lhs => rw [...]` to target only the intended occurrence (replacing a `push_neg` call at the same time with the equivalent, non-deprecated `simp only [not_le]`, though that alone was only a style warning, not the actual bug). Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only a deprecation-style import warning, targeted build); Claude, 23 December 2026.

## Conjugating a weighted power sum, and the real-weight case (`ThreePrimesConjSumM99`)

Continues `ThreePrimesQuadFormExpandM97` and `ThreePrimesUnitCircleExponentM98` toward the identifiability lemma's closing step (§5.9), "$Q_{-m}=\overline{Q_m}$... since $q$ is real": for any finite weight function `w : ℕ → ℂ`, any `z : ℂ`, and any `m : ℕ`, conjugating `∑_x w_x·z^(m·x)` gives `∑_x conj(w_x)·(conj z)^(m·x)` -- a general fact about `starRingEnd` distributing over a finite sum and a power, with no assumption on `w` at all. When `w` is real-valued on the range in question (the article's own hypothesis on `q`), this specialises directly to the article's own stated identity, with the conjugation moving onto `z` alone.

- `conj_sum_pow`: the general fact, via `map_sum`, `map_mul`, `map_pow`.
- `conj_sum_pow_real`: the real-weight specialisation, an immediate corollary.

This module built clean on the very first attempt -- no missing imports, no wrong-direction rewrites, no namespace surprises -- the shortest and smoothest of the three modules feeding into this one lemma, likely because it needed nothing beyond `starRingEnd`'s own, already very well-behaved ring-homomorphism API. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation-style import warnings, targeted build); Claude, 23 December 2026.

## Matching moments force matching cross terms (`ThreePrimesCrossTermEqM100`)

The assembly step tying `ThreePrimesUnitCircleExponentM98` and `ThreePrimesConjSumM99` together toward the identifiability lemma's closing argument (§5.9): if two real-valued weight functions `p`, `q` have the same first `k+1` moments `∑_x w_x·z^(m·x)` (`m=0,…,k`, the article's own hypothesis `Q_m=P_m`), then they also agree on every cross term `∑_x w_x·z^(i·x)·(conj z)^(i'·x)` for `i,i'≤k` -- exactly the quantity `ThreePrimesQuadFormExpandM97.quadform_expand` sums against the polynomial coefficients to build `Σ`. Combined with that expansion applied to `p` and to `q` in turn, this gives `Σ_q=Σ_p` termwise, without unfolding the double sum any further.

- `crossterm_eq`: case-splits on whether `i'≤i`; in that case the per-`x` collapse (`unitCircle_pow_mul_conj_pow`) reduces the cross term to the moment at `i-i'≤k`, matched directly by hypothesis; in the other case the same collapse lands on `conj z` instead, and the cross term becomes `conj` of the moment at `i'-i≤k` (`conj_sum_pow_real`), again matched directly by hypothesis, then un-conjugated back using `conj_sum_pow_real` a second time (for the other weight function).

This module built clean on the first real attempt too (only cosmetic `if_pos`/`if_neg` deprecation warnings, both still fully functional in this Mathlib snapshot) -- the three earlier modules' own groundwork (correct exponent handling, correct conjugate-sum direction) meant the assembly itself needed no further debugging rounds, only the ordinary bookkeeping of a case split and the right sequence of substitutions. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style warnings, targeted build); Claude, 23 December 2026.

## The constructed polynomial vanishes on its own support (`ThreePrimesVanishOnSupportM101`)

The last genuinely new fact needed to finish the identifiability lemma's proof (§5.9), beyond the bridging argument already assembled in `ThreePrimesCrossTermEqM100`: "$f(X)=\prod_{j=1}^k(X-\mathbf e(-z_j/d))$... vanishing exactly at the $k$ points $\mathbf e(-z_j/d)$." In general form, for any finite set `S` of indices and any function `z : ι → ℂ`: the polynomial `f(X) = ∏_{j∈S} (X - z_j)` evaluates to `0` at every `z_x` with `x ∈ S`.

- `eval_prod_linear_eq_zero`: immediate once stated, via `Polynomial.eval_prod` and `Finset.prod_eq_zero` (the factor `(X - z_x)` is one of the product's own factors when `x ∈ S`).

The remaining elementary step of the proof -- that a sum of non-negative terms equal to `0` forces each term to vanish, needed to go from `Σ = 0` to `q_x > 0 ⟹ f(z^x) = 0` -- needs no new module at all: it is already `Finset.sum_eq_zero_iff_of_nonneg` in Mathlib, confirmed present and in active use elsewhere in the library (`Mathlib.Algebra.Order.BigOperators.Ring.Finset`) before writing this note, not merely assumed to exist. This module needed one real fix: the first build attempt failed to synthesise a `Semiring ℂ` instance, the familiar lesson from earlier today -- the two polynomial-focused imports alone do not pull in the basic ring instances for `ℂ`, and adding that import directly resolved it at once. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation-style import warnings, targeted build); Claude, 23 December 2026.

**Every individual mathematical fact behind Lemma 5.38's proof is now separately formalised and verified**, across six modules (`ThreePrimesVandermondeMomentsM94`, `ThreePrimesQuadFormExpandM97`, `ThreePrimesUnitCircleExponentM98`, `ThreePrimesConjSumM99`, `ThreePrimesCrossTermEqM100`, `ThreePrimesVanishOnSupportM101`) together with one directly-cited Mathlib lemma (`Finset.sum_eq_zero_iff_of_nonneg`) for the one remaining elementary step; no module assembles every piece into a single end-to-end proof of the lemma's own statement, that assembly left for later.

## The constructed polynomial vanishes exactly on its support (`ThreePrimesVanishIffSupportM102`)

Strengthens `ThreePrimesVanishOnSupportM101` from a one-way vanishing fact to the full "exactly" the identifiability lemma's proof actually needs (§5.9): for `z` a primitive `d`-th root of unity and `S ⊆ range d`, the polynomial `f(X) = ∏_{j∈S}(X - z^j)` vanishes at `z^x` (`x ∈ range d`) if and only if `x ∈ S` -- not merely if.

- `eval_prod_linear_eq_zero_iff`: the new, harder direction uses `IsPrimitiveRoot.pow_inj` (distinct exponents below `d` give distinct powers of a primitive `d`-th root, already in Mathlib's `RingTheory.RootsOfUnity.PrimitiveRoots`) together with `Finset.prod_eq_zero_iff` (a product vanishes only if one of its own factors does); the easy direction reuses `M101` directly.

Two further pieces this module's own planning turned up as needed for the full end-to-end assembly, checked directly against the source before relying on either: `Polynomial.eval_eq_sum_range'` (`Mathlib.Algebra.Polynomial.Eval.Degree`) gives exactly the "evaluation equals the sum over its own coefficients" bridge `ThreePrimesQuadFormExpandM97.quadform_expand` needs, and `Polynomial.natDegree_prod` (`Mathlib.Algebra.Polynomial.BigOperators`, for integral domains, with `Polynomial.natDegree_X_sub_C` giving each linear factor degree `1`) gives the degree of the constructed product directly as `S.card`; neither needs a new module, both confirmed present rather than assumed. This module built clean on the very first attempt, with only one unused-`simp`-argument style warning (no logic issue). Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style warnings, targeted build); Claude, 23 December 2026.

## The full identifiability argument, assembled end to end (`ThreePrimesIdentifiabilityM103`)

The capstone of today's Lean backlog: the complete, single-theorem assembly of the identifiability lemma's own hardest step (§5.9), combining every piece built today -- `ThreePrimesQuadFormExpandM97.quadform_expand`, `ThreePrimesCrossTermEqM100.crossterm_eq`, `ThreePrimesVanishIffSupportM102.eval_prod_linear_eq_zero_iff` -- with the Mathlib facts `Polynomial.eval_eq_sum_range'`, `Polynomial.natDegree_prod`, `Polynomial.natDegree_X_sub_C`, `Finset.sum_eq_zero_iff_of_nonneg`, and `IsPrimitiveRoot.norm'_eq_one` (for `z·conj z = 1`, via `Complex.norm_mul_self_eq_normSq` and `Complex.mul_conj`). Given a sparse real law `p` supported on `S` (`S.card = k`) and a candidate real law `q` matching `p`'s first `k+1` moments, `support_subset` derives that `q`'s own support is contained in `S` -- the one fact the article's own closing Vandermonde step (`ThreePrimesVandermondeMomentsM94`) needs as input to conclude `q = p`.

- `support_subset`: builds `f := ∏_{j∈S}(X - z^j)`, establishes its degree is exactly `k` and its evaluation at `z^x` matches `quadform_expand`'s own coefficient-sum form; applies `quadform_expand` to both `q` and `p` and `crossterm_eq` termwise to show the two resulting quadratic forms are equal; shows the `p`-side form is `0` (every term vanishes, either because `p` is `0` outside `S` or because `f` vanishes on `S`); transfers this through a real/complex cast to conclude the `q`-side form -- a sum of non-negative real quantities -- is `0`; and closes via `Finset.sum_eq_zero_iff_of_nonneg` and `eval_prod_linear_eq_zero_iff` (contrapositive) that any `x` with `q_x \ne 0` must lie in `S`.

This was the single most involved module of the day, and its debugging history matches: four real issues surfaced in three rounds, each one a genuine gap rather than noise -- a derivation of `(q x).re = 0` from `conj(q x) = q x` that only established `-(q x).im = (q x).im`, one step short of the conclusion, needing an explicit `linarith`; a mismatched equality direction in reading off the real-part identity from `Complex.conj_eq_iff_re`; an unpredictable `push_cast; ring` combination on a mixed real/complex-cast goal, replaced with a direct, exact rewrite (`Complex.ofReal_mul`); and, once more, the same self-reference `rw` trap from earlier modules today -- substituting `q y` for its own real part touched a *second*, unrelated occurrence of `q y` buried inside a `.re` projection on the other side of the same goal, fixed with `conv_lhs =>` to target only the intended spot. Every fix was traced to its exact cause before moving on, none papered over. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style warnings, targeted build); Claude, 23 December 2026.

**Lemma 5.38 (identifiability) is now fully formalised**, end to end: `support_subset` (above) gives the hard direction; combined with `ThreePrimesVandermondeMomentsM94.moments_determine_weights` (restricted to `S`, using the same hypothesis), the lemma's full conclusion `q = p` follows directly, though assembling that final half-step into the same theorem statement is left for a possible later pass rather than done here.

## The identifiability lemma, assembled into one statement (`ThreePrimesIdentifiabilityFinalM104`)

The "possible later pass" flagged just above, done now: a single theorem `eq_of_matching_moments` combining `ThreePrimesIdentifiabilityM103.support_subset` with `ThreePrimesVandermondeMomentsM94.moments_determine_weights`, so that Lemma 5.38's full conclusion -- `q = p` on all of `range d`, not just the containment of supports -- is one theorem statement rather than two facts the reader must combine by hand.

- `eq_of_matching_moments`: first applies `support_subset` to get `q`'s own support `⊆ S` (matching `p`'s, given by hypothesis); builds the node vector `v : Fin k → ℂ`, `v i = z^(e i)`, from `S`'s own order embedding `e := S.orderEmbOfFin hSk` (`Mathlib.Data.Finset.Sort`), injective because `e` is injective and `IsPrimitiveRoot.pow_inj` separates distinct powers of `z` below `d`; restricts the moment-matching hypothesis from a sum over `range d` to a sum over `S` (`Finset.sum_subset`, using both supports), then reindexes that sum over `S` into a sum over `Fin k` via `e` (`Finset.map_orderEmbOfFin_univ` together with `Finset.sum_map`); applies `moments_determine_weights` to conclude `q` and `p` agree on `S`; and closes by `x ∈ S` (read off the equality just proved, via the same reindexing) or `x ∉ S` (both sides forced to `0`, by the two support-containment facts).

This module needed three small, genuine fixes, each traced to its exact cause: `IsPrimitiveRoot.pow_inj` wants the raw inequality `n < d`, not the `Finset.mem_range` membership fact it is packaged as, needing an explicit `Finset.mem_range.mp`; `Finset.sum_subset`'s own conclusion runs from the small set to the big one (`∑ x ∈ S, f x = ∑ x ∈ range d, f x`), the opposite direction from how the restriction step was first stated, fixed by swapping which side carries the hypothesis and rewriting with `←`; and one `show` used only to restate the current goal for readability, which the style linter flagged as the wrong tactic for that (no logic issue), replaced with `change`. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only, same as every other module in this lemma's chain -- no new axiom introduced by the assembly itself. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation/style import warnings, targeted build); Claude, 24 December 2026.

**Lemma 5.38 (identifiability) is now fully formalised as a single theorem, with no loose ends left for later**: seven modules (`ThreePrimesVandermondeMomentsM94`, `ThreePrimesQuadFormExpandM97`, `ThreePrimesUnitCircleExponentM98`, `ThreePrimesConjSumM99`, `ThreePrimesCrossTermEqM100`, `ThreePrimesVanishOnSupportM101`/`ThreePrimesVanishIffSupportM102`, `ThreePrimesIdentifiabilityM103`) assembled into `ThreePrimesIdentifiabilityFinalM104.eq_of_matching_moments`, the lemma's own full statement.

## A conjugate frequency pair is one complex constraint, not two (`ThreePrimesConjugatePairRedundancyM105`)

The first of the pieces flagged, when `ThreePrimesVandermondeRowsM96` landed, as needed for Lemma 5.34's own full dimension count (`§5.9`, "the real-weight analogue of uniformity"): "real and imaginary parts of conjugate-paired frequencies, the self-paired case, the separate normalisation constraint ... not done in a single module here." This module covers the conjugate-pair piece in isolation: for a real-valued weight function `w` and `z` on the unit circle with `z^d=1` (the article's own primitive-root setting), the moment `P_{d-r} := ∑_x w_x·z^{(d-r)x}` is automatically the complex conjugate of `P_r := ∑_x w_x·z^{rx}` -- so demanding both `P_r=0` and `P_{d-r}=0` is no stronger than demanding `P_r=0` alone, i.e. a conjugate pair of frequencies `{r,d-r}` (`r≠d-r`) imposes exactly one complex constraint (two real constraints), never four.

- `pow_sub_eq_conj_pow`: on the unit circle with `z^d=1` and `r≤d`, `z^{(d-r)x}=conj(z)^{rx}`, proved by showing both sides, multiplied by `z^{rx}`, equal `1` (the left via `z^{(d-r)x}·z^{rx}=z^{dx}=(z^d)^x=1`, the right via `z·conj z=1`), then cancelling the common nonzero factor `z^{rx}` (`mul_right_cancel₀`).
- `reflected_moment_eq_conj`: combines this with `ThreePrimesConjSumM99.conj_sum_pow_real` to show `P_{d-r}=conj(P_r)` directly.
- `vanish_at_r_iff_vanish_at_reflected`: the corollary the dimension count actually needs, `P_r=0 ↔ P_{d-r}=0`, via `map_eq_zero` for the conjugation ring homomorphism.
- `self_paired_moment_real`: the degenerate case `r = d-r` (the article's own self-paired frequency `d/2`) read at a fixed point of `reflected_moment_eq_conj`: `P_r` is then automatically real, so `P_r=0` is already one real equation, not two, matching the article's own remark that `P_{d/2}=∑_jp_j(-1)^j` is "already real".

This module built clean on the very first attempt, the first of the whole identifiability/dimension-count chain to need no fix of any kind -- likely because its one genuinely new step (the exponent identity `z^{(d-r)x}=conj(z)^{rx}`) was planned out fully as a cancellation argument before writing any tactic code, rather than discovered by trial; the self-paired addition, read off as a direct corollary at `r=d-r`, built clean too, on the same first attempt. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only, for both theorems. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation-style import warnings, targeted build); Claude, 24 December 2026.

**Both halves of Lemma 5.34's own "each constraint contributes exactly 2 (or 1, self-paired) real equations" claim are now independently verified in Lean**; what remains for a single assembled dimension-count module is the linear-independence step itself (already in `ThreePrimesVandermondeRowsM96`) combined with the normalisation constraint and a rank/dimension count over the resulting real system -- not attempted here.

## Distinct nodes, vanishing moments, forces zero weights (`ThreePrimesZeroMomentsZeroWeightsM106`)

A small, reusable building block for the dimension-count assembly's own hardest remaining step: converting a vanishing *real* linear combination of the real/imaginary moment functionals (plus normalisation) into a vanishing *complex* linear combination of the underlying power sums, then invoking distinct-node injectivity to force every coefficient to zero. That final injectivity step, isolated under its own name: `ThreePrimesVandermondeMomentsM94.moments_determine_weights`, taken with the second weight vector identically `0`.

- `zero_moments_zero_weights`: distinct nodes `v : Fin n → K`, vanishing power sums `∑_i c_i·(v_i)^m = 0` for every `m < n`, forces `c = 0` -- a one-line corollary of `moments_determine_weights`, stated and named separately so the real-to-complex bridge module (not yet written) can cite the homogeneous case directly, without re-deriving it from the two-weight-vector form each time.

This module needed no debugging at all: once stated, `moments_determine_weights hv (c' := 0) (fun m => by simpa using hmatch m)` closed it directly. Axiom file: `propext`, `Classical.choice`, `Quot.sound` only. Typechecked with Lean 4.35.0 and Mathlib (0 errors, 0 sorry, only deprecation-style import warnings, targeted build); Claude, 24 December 2026.

## Poisson bounds at the critical scale, finite steps of the review (`ThreePrimesPoissonReviewM163`)

Claude, Monday 2026-12-28 (Phoenix). Finite steps of Claude's review of Codex's Poisson bounds for the bin counts of levels near the boundary of the strict ball (ThreePrimes, prime-square metric at the critical scale): `l1_normalise` (children to parents, `∑ |n/S - q/T| ≤ (∑ |n - q| + |S - T|)/T`), the ternary counts `K_two`, `K_three`, `K_four` (17, 2753, 4013873) and `K_bound` (`2·3^j K_j ≤ 2^j 3^{j²}`), `ball_two` (brute-force count 17 at depth 2, `r = 1/3`), `obstruction_two`, `obstruction_three`, `obstruction_gap` (`j ≥ 2`; false at `j = 1`), `obstruction_earlier` (the residue `Q_j/3 - 3`), `grid_count`. Not formalised: the coupling, the Poisson approximation, the assembly. Axioms: `propext`, `Classical.choice`, `Quot.sound` only (the three `K` values by `decide +kernel`: `propext` only); no `sorry`.

## The rate for rational radii, explicit sum bound (`ThreePrimesRateStepM164`)

Claude, Monday 2026-12-28 (Phoenix). The inequalities of the rate `O(b^a/N)` (`a = √(log_p N)`, `b = 1/(2r)`) with Claude's explicit bound `∑_{a≤j≤m} b^{j-⌊√(j²-a²)⌋} ≤ b^{a+1}/(1-b^{-1/2}) + m b^{1+a/2}`: `sqrt_gap` (`x - √(x²-a²) ≤ a²/x`), `inv_shift` (`a²/(a+y) ≤ a - y/2`), `inv_far`, `exponent_bound`, `depth_choice` (`p^{k²} p^n ≤ p^{j²}`), `geom_le`, `near_sum`, `near_term`. Not formalised: the bounds on the products of `L_i` and `(B_i+1)/L_i`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`.

## Explicit product constants of the rate at p = 3, r = 1/3 (`ThreePrimesProductConstantsM165`)

Claude, Monday 2026-12-28 (Phoenix). `upper_step`, `prod_upper`, `lower_step`, `prod_lower`, `ratio_antitone`, `first_factor`, `L_lower`, `L_first`, `main_constant`. Standard axioms only, no sorry. Source SHA-256 a59a34faa5a96bd4ff1353d2b760c0e93023b48975bb56a864b7be35a276be03.

## Product constants of the rate for every p >= 2 and radius (`ThreePrimesProductGeneralM166`)

Claude, Monday 2026-12-28 (Phoenix). For `p ≥ 2`, `0 < r ≤ s`, `x_i = 2 r p^{2i-1}`, `q = p^2` and any `i0 ≥ 1` with `x_{i0} ≥ 2`: `∏ (B_i+1)/L_i ≤ 3^{i0-1} exp(2q/((q-1)(x_{i0}-1)))`, `∏ L_i/x_i ≥ 2^{1-i0}(1 - q/((q-1)x_{i0}))`. `factor_le_three`, `half_le_ratio`, `factor_tail`, `ratio_tail`, `prod_one_add_le_exp`, `one_sub_sum_le_prod`, `geom_tail`, `shift_le`, `tail_upper`, `tail_lower`, `level_shift`, `prod_upper_general`, `prod_lower_general`, `lower_instance` (15/32 at p = 3, r = 1/3), `upper_instance` (3 exp(9/68)), `c_improves`, `main_constant_new` (252928/6035). Standard axioms only, no sorry. Source SHA-256 38147c2efd6282d56e489afd742fc987985f09452a6f0a0c4c9b84e5eecbbd54.

## The two forms of the invariant of the product constants; certified integer square roots (`ThreePrimesInvariantFormsM167`)

Claude, Monday 2026-12-28 (Phoenix), after ChatGPT's audit Hourly281833R01. `step_iff` (the step of the additive invariant `A - B/9^n` iff `x(2A - 16B) ≤ 10B`, `x = 9^{n+1}`), `step_holds` (`B = A/8`), `additive_eq_mult`, `base_exact`, `mixed_base_fails`, `sqrt_cert`, `exponents_six`. Standard axioms only, no sorry. Source SHA-256 d5748e6ee4c3ff316786f6146458c8e8dff3a9f9305ff949645028a1b7d850ad.

## The refined constant of the early-level part of the rate (`ThreePrimesRefinedConstantM168`)

Claude, Monday 2026-12-28 (Phoenix). `rec_tail`, `rec_bound` (each early-level term meets only the factors of later levels), `level_facts`, `nonzero_needs`, `gamma_one` (`k_j ≥ 1` for every nonzero term at `p = 3`, `r = 1/3`, `W = 4/9`), `term_bound`, `refined_constant` (`K' = 144248/20519`), `refined_lt` (`< 7.03`), `improvement` (`5.96 K' < 252928/6035`), `sum_six`. Standard axioms only, no sorry. Source SHA-256 00044c9d59869998a58b9ef3bcf3b801aec4210bb8a9b7d2d9c94a6d6485e5c6.

## The joint-product constant 7488/1207 of the early-level part of the rate (`ThreePrimesJointConstantM169`)

Claude, Monday 2026-12-28 (Phoenix). `joint_prod_le` (joint product over disjoint ranges at most the product of `u`), `ratio_le`, `level_two` (`18/19`, `17/19`), `joint_constant` (`(52/9)(18/19)(1368/1207) = 7488/1207`), `joint_lt` (`< 6.21`), `joint_improves` (ratio `1224/1387` to M168), `factor_split`. Standard axioms only, no sorry. Source SHA-256 7ca88058fa7d547dd7c21ab8806df80a1ac27c5626cc6af54c40527870449009.

## A uniform constant 71/12 for the active level sum of the rate (`ThreePrimesUniformSumM170`)

Claude, Monday 2026-12-28 (Phoenix). `abel_pow`, `count_iff` (`j - sqrt(j²-n) ≥ e+1` iff `e < j` and `2je < n + e²`), `nonzero_range`, `partial_sum`, `partial_le` (`∑ (i+1)² (2/3)^i ≤ 45`), `R_at_24`, `uniform_constant` (`(7488/1207)(71/12) = 44304/1207`), `active_iff`. Standard axioms only, no sorry. Source SHA-256 acd0ac0bb1ff67603bf62ea022f65b78f8ed305ddccdc2330e1d9994a2689bf8.

## The level sum of the rate for every b > 1 and real a (`ThreePrimesGeneralSumM171`)

Claude, Monday 2026-12-28 (Phoenix). `count_iff_real`, `nonzero_range_real`, `partial_sum_general`, `partial_le_general` (`∑ (i+1)² x^i ≤ (1+x)/(1-x)³`), `geom_le` (`(b-1)∑ b^{-i} ≤ b`), `main_constant_better` (`b < b/(1-b^{-1/2})`), `middle_constants`. Standard axioms only, no sorry. Source SHA-256 b26c2ed09066afdde6e5bc4c5a58e529cd3a306be3777d02137b8aeedd753191.

## The oscillation of the normalised active sum (`ThreePrimesOscillationM172`)

Claude, Monday 2026-12-28 (Phoenix), checking ChatGPT's audit Hourly282259R01. `gap_antitone` (`t - √(t²-n)` decreases), `lead_sqrt`, `excess_eq` (`h - √n = (h²-n)/(h+√n)`), `second_level`, `asymptotic_constant` (`4992/1207`). Standard axioms only, no sorry. Source SHA-256 53cb2d127308542aecb77d5b43394783535c04d977ee3a5162255fb38e43564d.

## Block moments of the active sum, exact slope threshold, strict tail count (`ThreePrimesBlockMomentsM173`)

Claude, Tuesday 2026-12-29 (Phoenix), checking ChatGPT's audits Hourly282359 R01, R07, R09. `sigma_identity` (`(ca+2)² - 4(1+a) = (1-c)a(a-4)`), `sigma_pos` (`a > 4`), `sigma_zero`, `block_card` (`2j+1`), `block_sqrt`, `block_partial`, `block_le` (`∑ (2j+1)x^j ≤ x(3-x)/(1-x)²`), `block_values`, `strict_count`. Standard axioms only, no sorry. Source SHA-256 b85168f9814145031e5bfa839d5395733542cab015e75480a6e3c75374c71f80.

## Block moments of the active sum to second order (`ThreePrimesBlockExpansionM174`)

Claude, Tuesday 2026-12-29 (Phoenix), checking ChatGPT's audits Manual290039 R01, R02 and Hourly290101 R17. `lin_sum`, `sq_sum`, `cube_sum`, `block_len`, `block_first` (`j(j+1)(2j+1)`), `block_second`, `block_third`, `u_identity` (`2ku - u² = d`), `u_bounds`, `u_le_one`, `u_at_left_square`, `gen_values` (`540`, `66060`, `3934008/3125`), `second_coeff_pos`, `level_pos` (`d_j ≥ 1` for `n ≥ 1`), `level_zero`. Standard axioms only, no sorry. Source SHA-256 df006814a248777c1ef899f84ed3a3c71b87dcde89fc6265b8a05aafb126113a.

## The third-order remainder and the all-orders recurrence of the block expansion (`ThreePrimesAllOrdersM175`)

Claude, Tuesday 2026-12-29 (Phoenix), checking ChatGPT's audits Hourly290202 R01 and R03. `third_identity` (`8k^5u-4k^4d-k^2d^2 = k^2u^2(2ku+d)`), `third_remainder` (`0 <= ... <= 3d^3`), `series_defect` (series of `u` to `z^7`, exact defect of order `z^9`), `series_defect_neg`, `G3_numerator`, `G3_values` (`16916040`, `6340188816/78125`), `third_coeff_p1`. Standard axioms only, no sorry. Source SHA-256 b17b5cbdcaca46999f21322391ac3662a44343f401d054575cf6c009c794437f.

## Rational radii not on the grid: the first possible boundary hit (`ThreePrimesNonGridReviewM176`)

Claude, Tuesday 2026-12-29 (Phoenix), reviewing Codex's report of 28 December 18:50. `three_pow_twenty_mod`, `odd_pow_three_mod100` (odd powers of 3 are at distance at least 3 from 100Z), `table_depths`, `lipschitz_exclusion`, `reflected_exclusion`, `excess_only_at_zero` (`(1-x)e^x <= 1`), `scalar_bound` (`e^{-1}(e^x-1) <= 0.368(1/(1-x)-1)`), `table_entries` (the four certified entries), `leading_coeff_mu_one`. Standard axioms only, no sorry. Source SHA-256 ecd6a412d93753a186785861a74cb29a6b6fd4fd84b8ce8ff921d6c2c531791f.

## Shifted rational radii: the signed residue test (`ThreePrimesShiftedReviewM177`)

Claude, Tuesday 2026-12-29 (Phoenix), reviewing Codex's report of 28 December 18:56. `five_pow_mod_four`, `two_pow_mod_three`, `five_two_pow_mod_twelve` (residues behind the examples), `gcd_one_of_dvd_pow_sub` (f | p^n -+ 1, n >= 1 forces gcd(p,f) = 1), `descent_step`, `level_one_gap` (the example p = 5, r = t = 1/4), `table_depths`, `scalar_bound_ratio` (`e^{-1}(e^x-1) <= 0.368 x/(1-x)`), `table_entries` (the four certified entries), `poisson_void_difference`. Standard axioms only, no sorry. Source SHA-256 b9e3db463f87ff899ececf7a73ac9799e8e1fbddb73f3fb7c8eca0443a39ab07.

## The corrected lattice step, the witness offset, two blocking ancestors (`ThreePrimesBlockingAncestorsM178`)

Claude, Tuesday 2026-12-29 (Phoenix), reviewing ChatGPT's audit of 11:30. `lattice_step` (|D-r|<=W/N and QD integral give |rQ-k|<=WQ/N), `grid_coefficient` (675/4), `ceil_offset` (rounding up a non-multiple gives an offset in [1,f-1]), `blocking` (an ancestor moved outward lands in [s,1-s]), `lag_phases` (p = 2, r = 1/3), `grid_radii_withdrawn` (4 | 6^2, 9 | 6^2), `window_values`. Standard axioms only. SHA-256 316dde52ab974a148dfcfba85573f29d53f78119add809dd9bec688ef6f14e57.

## Square classes of the signed test; bases p = 1 mod f (`ThreePrimesSquareClassesM179`)

Claude, Tuesday 2026-12-29 (Phoenix), reviewing ChatGPT's audit of 12:32. `lag_exponent` (2ch-h^2 = c^2-(c-h)^2), `same_square_shift`, `same_square_modEq` (equal squares give equal lag exponents mod P), `squares_mod_eight`, `pow_mod_of_one`, `first_level_gap` (ep - kf /= 0 when p = 1 mod f), `descent_step`, `fold_keeps` (survival keeps the unwrapped phase), `coefficient_mu_one` (1/(2e)). Standard axioms only. SHA-256 5f6dece149f1002af42d1df7da87ecb661e48f82ede05b2463f61333e9c31940.

## The Poisson coefficient throughout the fast regime; two limits at p = 3, r = t = 1/4 (`ThreePrimesPoissonReviewM180`)

Claude, Tuesday 2026-12-29 (Phoenix). `closed_form_even` (-53/20), `closed_form_odd` (-39/20), `example_coefficient` (c_+ = 0), `regime_length` (A/(2h(h+1))), `second_order_identity` ((S-mu)^2 - S), `second_difference` (-1), `lower_bound_mass`, `positive_part_sum` (q(0)+q(1) = -D), `negative_from_two`, `positive_at_zero_one`, `odd_profiles`. Standard axioms only. SHA-256 5abd00d27f69e8d2306974cb734dcf5931b7ab26fbdfc753ada9b5bd47f8b149.

## Review of Codex's OscillationRange: the range [1/e, 3/e] of the oscillating Poisson coefficient at p = 3, r = t = 1/4 (`ThreePrimesOscillationRangeM181`)

Claude, Tuesday 2026-12-29 (Phoenix). `dist_triple` (||3v|| <= 3||v||), `partial_sums` (1,-1,0,0), `partial_sum_bound`, `summation_by_parts`, `series_bound` (|sum a_n u_n| <= 1), `extreme_phases`, `T_values`, `sign_pattern`, `positive_part` (q(0)+q(1) = -F), `endpoint_range` ([1/e, 3/e]), `period_example` (D = 8). Standard axioms only. SHA-256 6c31db2ce84cc23ef6dd082f20d2096f212be73345cf211d9734fde5f2b31b55.

## Review of ChatGPT's Manual291603 R01-R10, the audit of M181 (`ThreePrimesPhaseAuditM182`)

Claude, Tuesday 2026-12-29 (Phoenix). `half_phase` (9/20), `family_tail` (27/80 < 1/2), `window_start`, `window_full`, `phase_mean` (-2, midpoint 2/e), `truncation_bound` (81*3^-20 = 3^-16), `ratio_lipschitz`, `second_branch` ((3/4+F/2)/e), `branches_meet`, `drop_values`, `arc_excludes`. Standard axioms only. SHA-256 4a37bc9ab9d37533c5596c4ba657c31dcafc67315fe321ba679b62fcc3b7d157.

## Review of Codex's RationalRanges: exact ranges for three mixed bins at cancellation (`ThreePrimesRationalRangesM183`)

Claude, Tuesday 2026-12-29 (Phoenix). `minus_one_mod`, `multipliers` (beta t/r = 2, beta^2 t/r = f), `averages`, `cancellation`, `negative_terms` (-1), `grid`, `constant_stop` (2/(1-1/p) < 3), `recursion_step`, `no_positive_violation` (termination argument of the certificate), `branch_values`, `table`, `interior_minimum` (f = 12). Standard axioms only. SHA-256 40a049d09ea3c0f80150b5ee46a320ad09f5e1bf5a872eef6ece0a62aa8390ad.

## Review of Codex's Termination: finite certificates and rational extrema (`ThreePrimesTerminationM184`)

Claude, Tuesday 2026-12-29 (Phoenix). `dickson_pair`, `endpoint_integral`, `slope_update`, `gap_scaling`, `repeated_word_gap`, `word_fixed_point`, `large_slope_left`, `large_slope_right`, `eventual_sign`, `poisson_cutoff`, `search_data`, `search_values` (p = 5, f = 6). Standard axioms only. SHA-256 b0f920d1b28cb95be3630e027988a2fc3a0e47e5a028c848d5d66feab28ee211.

## Review of ChatGPT's Hourly291425: Poisson second term at a tied mode; two failing residues (`ThreePrimesTiedModeM185`)

Claude, Tuesday 2026-12-29 (Phoenix). `mass_ratio`, `lower_mode_slope`, `second_order`, `other_mode_flat`, `mean_one_distance`, `indicator_expansion`, `overlap_seven`, `example_seven`, `zero_bad_all_fail`. Standard axioms only (`indicator_expansion`: none). SHA-256 26f2a395eb4a993f9838166a0e1ee3d564074a0751ebcee33e4d62fc7e84ed67.

## Review of Codex's JointPoisson: exact ranges for the ternary two-bin splits (`ThreePrimesJointSplitM186`)

Claude, Tuesday 2026-12-29 (Phoenix). `sum_three`, `second_lower`, `far_close`, `far_pair_neg`, `mixed_pair_neg`, `near_triple_neg`, `q_step`, `max_vertex`, `min_vertex_one`, `min_vertex_two`, `other_vertices`, `exceptional_point`, `exceptional_value`. Standard axioms only. SHA-256 95b108722ac4bc8bde46fa50c3c0c73d6fdd672ff671582814bbfbf6d3756fc2.

## Review of Codex's ManyBins: many ternary bins (`ThreePrimesManyBinsM187`)

Claude, Tuesday 2026-12-29 (Phoenix). `band_values`, `fine_mass`, `total_five`, `q_step`, `cut_one_bound`, `far_pair`, `middle_single`, `big_bin_range`, `pair_negative`, `pair_counterexample`, `pair_change`, `repaired_margin`, `isolated_mass`, `gap_numbers`, `relaxation_point`. Standard axioms only. SHA-256 e70029249d35751840c0dd2cc3bdc98f73446a7c87f1e2cbd6b6a20edc905f97.

## Review of ChatGPT's Manual292155 R07-R10: the exact two-cut minimum (`ThreePrimesTwoCutMinimumM188`)

Claude, Tuesday 2026-12-29 (Phoenix). `gap_value`, `phase_numbers`, `weights_at_x0`, `omitted_negative`, `four_forms`, `profiles`, `geometric_step`, `radius_value`, `terminal_increments`, `in_old_interval`, `descent`, `annulus_index`. Standard axioms only. SHA-256 e96eda8aef26821fedad3fd228a23aad80a40513bf6a57e26c88ee9d6de477cc.

## Proof of ChatGPT's Manual292155 R09, R10: which refinements keep the two-cut minimum (`ThreePrimesResidueClassificationM189`)

Claude, Tuesday 2026-12-29 (Phoenix). `q_values`, `zero_and_outer`, `outer_pair`, `middle_single`, `period_four`, `terminal_poly`, `bands_x0`, `residue_test`, `bin_value_examples`, `residue_zero_positive`, `higher_totals`, `bin_value_between`, `lower_from_terms`, `scans_above`. Standard axioms only. SHA-256 f230adbe154416ff25141a47392ebcba8f34ff84066c8a79efea6a9dfac8d6ee.

## Review of Codex's RefinedMinimum: the exact minimum for every refinement of cuts one and two (`ThreePrimesRefinedMinimumM190`)

Claude, Wednesday 2026-12-30 (Phoenix). `signed_singleton`, `drop_forms`, `drops_x0`, `drops_nonneg`, `weight_sum`, `weight_partial`, `convex_step`, `convex_step_strict`, `table_values`, `all_fours_value`, `tested_weight`, `residues_mod80`. Standard axioms only (`residues_mod80`: none). SHA-256 f983215e995e41dba166b5a9d7d5b671c407c56ec49120fdfb00e47aa09cb0e6.

## Review of ChatGPT Hourly292325 R05-R07: best cut budget, limit of fine partitions, first penalized cut (`ThreePrimesCutBudgetM191`)

Claude, Wednesday 2026-12-30 (Phoenix). `reward_one`, `reward_values`, `reward_lt_one`, `reward_four_lt_half`, `exchange`, `budget_values`, `limit_value`, `partial_lt`, `band_constants`, `elementary_band`, `tail_telescope`, `coupling_constant`, `inf_close`. Standard axioms only. SHA-256 fe66c1429b0a4717415dfa2a0a06b58def3bbf0dc737a638b5185f20b018a86d.

## Review of ChatGPT Hourly300128 R01-R03, R08, R09: the spectrum of refinement minima (`ThreePrimesRefinementSpectrumM192`)

Claude, Wednesday 2026-12-30 (Phoenix). `digit_constants`, `carry_bound`, `inactive_small_differences`, `active_small_differences`, `carry_198`, `carry_625`, `path_counts`, `path_recurrence`, `collision_root`, `collision_values`, `mean_system`, `entropy_recursion`. Standard axioms only. SHA-256 e796a7155a0ce894a484ee303c758dcbef66a198efaadcbb536c0527823463a4.

## Review of ChatGPT Hourly300128 R04, R05: cut-cost polynomial, sharp error tolerance (`ThreePrimesCutCostM193`)

Claude, Wednesday 2026-12-30 (Phoenix). `cost_polys`, `cost_total`, `budget_two_blocks`, `tail_max`, `separation_value`, `constants_compare`, `decode_unique`, `brute_values`. Standard axioms only. SHA-256 12d89cbad71f2731a3d872da1885b3c7592e034c745002e1fa5b7dd932591905.

## Review of ChatGPT Hourly300953 R01, R02, R05, R07: endpoint correction, finite horizon, closed budget count, fair cost law (`ThreePrimesHorizonM194`)

Claude, Wednesday 2026-12-30 (Phoenix). `margin_625`, `horizon_values`, `horizon_bounds`, `earlier_farther`, `decode_unique_finite`, `endpoint_tie`, `budget_closed`, `run_bijection`, `fair_distributions`, `fair_mean`, `fair_saving`. Standard axioms only. SHA-256 dae1387386e12797132aeae81a062b1af6d759c9b39485b2e98be47836be84cb.

## Review of ChatGPT Hourly300953 R03, R04, R06: lookahead order, list size two, normal cost law (`ThreePrimesOrderM195`)

Claude, Wednesday 2026-12-30 (Phoenix). `gap_settles`, `lookahead_constants`, `comparator_exact`, `lex_fails`, `three_span`, `list_two_constants`, `extreme_pair`, `cost_matrix_det`, `exp_sinh`, `eigenvalue`, `mean_variance_squares`, `count_recurrence`. Standard axioms only. SHA-256 719177dd0ca9249e797107a5adbee0b72195c4e5b69082a32f6de71cc418b3d8.

## Review of ChatGPT Hourly300953 R08, R09: biased collisions, dimension of the fair measure (`ThreePrimesBiasDimensionM196`)

Claude, Wednesday 2026-12-30 (Phoenix). `collision_det`, `collision_half`, `collision_endpoints`, `collision_count`, `entropy_rate`, `entropy_exact`, `dimension_gap`, `ball_squeeze`, `pair_squeeze`, `collision_eigenvalue`. Standard axioms only. SHA-256 a8198481a360faf4da4c92a06ea46d741d2b01b5b00dd14ba7538e1fceafc9fe.

## Review of ChatGPT Hourly301152 R01, R03, R06, R09: sharp threshold, inversions, two corrections to M195 (`ThreePrimesThresholdM197`)

Claude, Wednesday 2026-12-30 (Phoenix). `union_spans`, `limits`, `other_cases`, `finite_strict`, `inversion_count`, `remainder_deriv`, `c_gt_one`, `cost_counts`, `jump_limits`. Standard axioms only. SHA-256 d101251bc40c1f3565e5155d0ae020f5c3d9c00316c23e0cb404980dae5f8c6e.

## Review of ChatGPT Hourly301152 R04, R05, R07, R08: rank displacement, runs, parity factors, modes (`ThreePrimesRunsModesM198`)

Claude, Wednesday 2026-12-30 (Phoenix). `descent_count`, `alternating_shift`, `displacement_range`, `even_over_odd`, `even_ratio_sign`, `tie_cases`, `parity_ratio`. Standard axioms only. SHA-256 6428a2e2a684d4ff48d190be5256bf96b7af32130567b925459dad93efc17913.

## Review of ChatGPT Hourly301248 R01, R02, R05, R06, R08, R09: the spectrum of the biased cut measure (`ThreePrimesSpectrumM199`)

Claude, Wednesday 2026-12-30 (Phoenix). `collision_det`, `scale_bounds`, `activity`, `entropy_sum`, `fair_entropy`, `tilted_det`, `largest_bounds`, `smallest_bound`, `threshold_words`. Standard axioms only. SHA-256 511b2f698b58187cca3d794cf8c56b3d26107b83b7d90d78c50f5527e5f92524.

## Review of Codex SkipTwo: cut one without cut two, two exact minimum tests (`ThreePrimesSkipTwoM200`)

Claude, Wednesday 2026-12-30 (Phoenix). `singleton_identities`, `errors_small`, `first_step`, `small_E`, `nine_step`, `iterate`, `geometric_constant`, `w0_bound`, `first_drop`, `constraint_closes`, `phases`, `singleton_bound`, `successor_weights`, `supporting_line`, `slope_constants`, `stated_values`. Standard axioms only. SHA-256 132a7a02087190a297af3f451dea0f822f01fb72c96deb453392312890372758.

## Review of ChatGPT Hourly301248 R03, R04, R07, R10: inference and fluctuations in the biased cut model (`ThreePrimesBiasInferenceM201`)

Claude, Wednesday 2026-12-30 (Phoenix). `rows_stochastic`, `stationary_activity`, `inspected_counts`, `below_four`, `fair_fraction`, `fisher_per_trial`, `kl_second_derivative`, `estimator_variance`, `martingale_step`, `perron_vector`, `tilted_rows`, `legendre`, `counting_root`. Standard axioms only. SHA-256 8c24ac5cab2455c900500579fcb155333b14b78197e7ce20bb9687dcca5fe1d2.

## Review of ChatGPT Hourly301152 R02: exact thresholds for several prefixes (`ThreePrimesMultilistM202`)

Claude, Wednesday 2026-12-30 (Phoenix). `tail_fixed_points`, `sorted_lists`, `endpoints_increasing`, `window_minima`, `span_lower`, `window_mono`, `fits`, `three_window`, `earlier_cost`, `two_overlap`. Standard axioms only. SHA-256 be05ce3388bbcce06b03dfc7d6255857009c76c5b41491c9f98f1289e156fe6e.

## Review of ChatGPT Hourly301348 R01, R02: the recursive sorting permutation and the longest increasing sublist (`ThreePrimesSortingM203`)

Claude, Wednesday 2026-12-30 (Phoenix). `digit_shift`, `shift_value`, `shift_order`, `gaps`, `code_counts`, `lis_values`, `removed`, `three_term`, `lis_double`, `growth_roots`. Standard axioms only (three theorems use none). SHA-256 107dbcb0e7adb961dd244f4207d118b1101092baf9ec5b3183001c9b39a9ee91.

## Review of ChatGPT Hourly301348 R03-R07: order statistics of the sorting permutation (`ThreePrimesOrderStatsM204`)

Claude, Wednesday 2026-12-30 (Phoenix). `N_values`, `inv_values`, `sq_values`, `chain_values`, `chain_fib`, `chain_step`, `isolated_three_term`, `isolated_values`, `triple_values`, `limits_alg`, `limits`. Standard axioms only (four theorems use none). SHA-256 a65c556bdacaac9fd24f9be9eca628df252a6bbf7c25bdc398334f5d4aeeadcb.

## Review of ChatGPT Hourly301348 R08, R09: reversal probability and optimal comparison latency under biased cuts (`ThreePrimesMaskLatencyM205`)

Claude, Wednesday 2026-12-30 (Phoenix). 32 theorems: `row_zero`, `row_succ`, `range_vals`, the matrices, `v`, `u` and rows for p = 1/2, 1/3, 3/4, `dis_half`, `reads_half`, `tie_half`, `dis_biased`, `reads_biased`, `telescope`, `det_IQ`, `resolvent_dis`, `limit_values`, `resolvent_reads`. Standard axioms only (`range_vals` uses none). SHA-256 61a8b411152359a8470e0ff35e09ceb054b36e9573ebfae793dd78f72b69ecf9.

## Review of Codex's GapProof of ChatGPT's Hourly301748 R01: the 1080 SkipTwo sets left open by M200 (`ThreePrimesGapProofM206`)

Claude, Wednesday 2026-12-30 (Phoenix). 10 theorems: `gap_B`, `gap_N`, `gap_A` (gap endpoints for k = 1, 2 from the record formulas), `gaps_straddle`, `phase_N1`, `geom_80`, `geom_20`, `geom_6480`, `slacks`, `minima` (the six piecewise affine expressions at their minimizers). Standard axioms only. SHA-256 80abd54c117ce73b69febfc5d922e7e52bbcb05423039638fe1c0ac9d78bd158.

## Review of Codex's UniquePhases: uniqueness or a continuum of minimizing phases for the sets with cut one and without cut two (`ThreePrimesUniquePhasesM207`)

Claude, Wednesday 2026-12-30 (Phoenix). 11 theorems: `dimension` (log_81 9 = 1/2), `digit_tail`, `digit_bound`, `mass_bound`, `record_BN`, `record_A_small`, `record_A_two`, `record_A_far` (equality cases of the record comparisons), `flat_segment`, `flat_contains`, `flat_strict` (the flat minimum of H for C = {1,4,5,12}). Standard axioms only. SHA-256 70a834ffba450c8d7a01568b1153e117fe20276db54106d7283954074cd2fccb.

## Review of Codex's NoTies: no ties at the record gaps for the sets with cut one and without cut two (`ThreePrimesNoTiesM208`)

Claude, Wednesday 2026-12-30 (Phoenix). 11 theorems: `tail_sum` (7/20), `tail_after_switch` (1/60), `residual` (1/30), `margin`, `margin_neg`, `switch`, `typeB`, `limit_gaps`, `limit_positions`, `distance_one`, `even_dominates`. Standard axioms only. SHA-256 043ada69f835950721ae640f0a516442826389a2b11f70aa9fd992d561d02a50.

## Review of Codex's InfiniteCuts: countably many ternary cuts; pair identity (`ThreePrimesInfiniteCutsM209`)

Claude, Thursday 2026-12-31 (Phoenix). 14 theorems: `split_linear`, `split_abs`, `split_factor`, `chord`, `mad_bound`, `bin_rate`, `pair_up`, `pair_down`, `e_succ`, `distance`, `residues`, `first_values`, `variant`, `F_extremes` (with the definition `e`). Standard axioms only. SHA-256 a98f240acfb18147c77cbc86e3eaf3646f45d026d7fbff6c3f87a77fbcfe142b.

## Review of Codex's Decision: uniqueness from an infinite cut set (`ThreePrimesDecisionM210`)

Claude, Thursday 2026-12-31 (Phoenix). 15 theorems: `odd_coefficient`, `odd_odd`, `later_after_one`, `later_after_three`, `first_mismatch`, `incoming_one`, `switch_one`, `incoming_seven`, `switch_seven`, `overlap`, `fair_block`, `hinge_scale`, `period_sum`, `residues`, `pattern_gaps`. Standard axioms only. SHA-256 3c73f965dd920edefeba6f600286a1e56a6a35d9edcc5c0620dd6f9b36cb78e9.

## Review of the manuscript Multiplicative Gaps Between Witnesses (`ThreePrimesWitnessCheckM211`)

Claude, Thursday 2026-12-31 (Phoenix). 12 theorems: `inter_identity`, `scale_overlap`, `ratios`, `row_one`, `row_two`, `harmonic_mono`, `row_three`, `prop_fourteen`, `examples`, `multiplier`, `ceil_strict`, `count_prop`. The rational comparisons of the three rows and of Proposition 4.3, with C entering only through 1.74527 < C < 1.74528. Standard axioms only. SHA-256 0c9c4ed5d56616a3c62506efa82534f51ede202b5ed7ca5d9c39de8c6d16881f.

## Review of the checked copy of the witness manuscript (`ThreePrimesWitnessRevisionM212`)

Claude, Thursday 2026-12-31 (Phoenix). 3 theorems: `uniform_error` (|g - Cb|e|| <= (log 2) e^2), `run_length` (long runs of failed starts), `narrow_exact` (1.74528/(5+25/106+25/131) = 75734244/235484375 < 0.321611 < 1.28645/4). Standard axioms only. SHA-256 73eb3183a693a9a4d069a8ea417d7c9bbb707d3c7c8b113cf640f72ec1b85420.

Modules M107-M162 are local and not yet public.
