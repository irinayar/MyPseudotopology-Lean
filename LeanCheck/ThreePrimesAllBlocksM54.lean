import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# ThreePrimesAllBlocksM54: all blocks of the ball of one base

For an integer `p`, a radius `r` and a target `θ j` at every level, `ball θ r p n` is the set of
integers `0 ≤ x < p^(n^2)` with `‖x / p^(j^2) - θ j‖ < r` for `1 ≤ j ≤ n`, where `‖.‖` is the
distance to the nearest integer.  `E F q` is the `ℓ¹` distance from uniformity of the residues
modulo `q` of a uniform element of `F`.

* `dirichlet_bound`: if `2 ≤ L`, `0 ≤ δ ≤ 1/2` and `δ ≤ L ‖x‖` then
  `‖∑_{t<L} e(t x)‖ ≤ L cos(π δ / 2)`.
* `exists_resonance_free`: a nonzero frequency modulo `q` prime to `p` cannot satisfy
  `‖h p^((l-1)^2) / q‖ < 1/(2 p^(2l-1))` for `g` consecutive levels from `j` when
  `q ≤ 2 p^(g(2j+g-2))`.
* `allBlocks`: the bound `E ≤ β + ρ^G sqrt((Π + q)/L)` from a bound `ρ` for one block.
* `allBlocks_zero`: targets `0`, with `ρ = (1 + cos(π r/4))/2`, under `1 < r p^(2m+1)`.
* `allBlocks_targets`: arbitrary targets, with `ρ = (1 + cos(π r/8))/2`, under `1 < 2 r p`
  and `2 ≤ r p^(2m+1)`.
* `mem_ball_iff`: the recursively defined `ball` is the set described above.
No `sorry`, no new axiom.
-/

namespace ThreePrimesAllBlocksM54

open Finset Real
open scoped Classical

/-! ### Distance to the nearest integer and characters -/

/-- distance to the nearest integer -/
noncomputable def nd (x : ℝ) : ℝ := |x - round x|

/-- `e x = exp (2 π i x)` -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

lemma nd_nonneg (x : ℝ) : 0 ≤ nd x := abs_nonneg _

lemma nd_le_half (x : ℝ) : nd x ≤ 1 / 2 := abs_sub_round x

lemma nd_le (x : ℝ) (n : ℤ) : nd x ≤ |x - n| := round_le x n

lemma nd_lt_iff (x r : ℝ) : nd x < r ↔ ∃ m : ℤ, |x - m| < r :=
  ⟨fun h => ⟨round x, h⟩, fun ⟨m, hm⟩ => lt_of_le_of_lt (nd_le x m) hm⟩

lemma nd_add_int (x : ℝ) (n : ℤ) : nd (x + n) = nd x := by
  unfold nd
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

lemma nd_eq_abs {y : ℝ} (hy : |y| < 1 / 2) : nd y = |y| := by
  have h := abs_lt.mp hy
  have : round y = 0 := round_eq_zero_iff.mpr ⟨le_of_lt h.1, h.2⟩
  unfold nd
  rw [this]
  simp

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have : 2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma e_zero : e 0 = 1 := by simpa using e_int 0

lemma e_as_I (x : ℝ) : e x = Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) := by
  unfold e
  congr 1
  push_cast
  ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_as_I, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma norm_e_sub_one (y : ℝ) : ‖e y - 1‖ = 2 * |sin (π * y)| := by
  rw [e_as_I, Complex.norm_exp_I_mul_ofReal_sub_one]
  have : 2 * π * y / 2 = π * y := by ring
  rw [this, Real.norm_eq_abs, abs_mul, abs_two]

/-! ### The one-block estimate -/

lemma sin_mul_le {k v : ℝ} (hk : 1 ≤ k) (hv : 0 ≤ v) (hkv : k * v ≤ π) :
    sin (k * v) ≤ k * sin v := by
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk
  have h1 : k * v ∈ Set.Icc (0 : ℝ) π := ⟨mul_nonneg hk0.le hv, hkv⟩
  have h2 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨le_rfl, pi_pos.le⟩
  have hb : (0 : ℝ) ≤ 1 - 1 / k := by
    rw [sub_nonneg, div_le_one hk0]
    exact hk
  have h := strictConcaveOn_sin_Icc.concaveOn.2 h1 h2 (show (0 : ℝ) ≤ 1 / k by positivity) hb
    (show 1 / k + (1 - 1 / k) = 1 by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero] at h
  have : 1 / k * (k * v) = v := by field_simp
  rw [this] at h
  have h' := mul_le_mul_of_nonneg_left h hk0.le
  have : k * (1 / k * sin (k * v)) = sin (k * v) := by field_simp
  rwa [this] at h'

theorem dirichlet_bound (L : ℕ) (hL : 2 ≤ L) (x δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hx : δ ≤ L * nd x) :
    ‖∑ t ∈ range L, e (t * x)‖ ≤ L * cos (π * δ / 2) := by
  set y : ℝ := x - round x with hy
  have hsum : ∑ t ∈ range L, e (t * x) = ∑ t ∈ range L, e y ^ t := by
    refine sum_congr rfl (fun t _ => ?_)
    have : (t : ℝ) * x = (t : ℝ) * y + (((t : ℤ) * round x : ℤ) : ℝ) := by
      rw [hy]
      push_cast
      ring
    rw [this, e_add, e_int, mul_one, e_nat_mul]
  have hu : nd x = |y| := rfl
  have hu2 : |y| ≤ 1 / 2 := hu ▸ nd_le_half x
  have hpd : π * δ / 2 ≤ π / 3 := by nlinarith [pi_pos]
  have hpd0 : 0 ≤ π * δ / 2 := by positivity
  have hhalf : 1 / 2 ≤ cos (π * δ / 2) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hpd0 (by linarith [pi_pos]) hpd
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  rcases (abs_nonneg y).lt_or_eq with hpos | hzero
  swap
  · have hδz : δ = 0 := by
      rw [hu, ← hzero, mul_zero] at hx
      linarith
    subst hδz
    simp only [mul_zero, zero_div, cos_zero, mul_one]
    rw [hsum]
    refine le_trans (norm_sum_le _ _) ?_
    simp [norm_pow, norm_e]
  have hsinpos : 0 < sin (π * |y|) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    nlinarith [pi_pos]
  have habs : ∀ a : ℝ, |a| ≤ 1 → |sin (π * (a * y))| = |sin (π * (a * |y|))| := by
    intro a _
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h]
      have : π * (a * -y) = -(π * (a * y)) := by ring
      rw [this, sin_neg, abs_neg]
  have habs' : ∀ a : ℝ, |sin (π * (a * y))| = |sin (π * (a * |y|))| := by
    intro a
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h]
      have : π * (a * -y) = -(π * (a * y)) := by ring
      rw [this, sin_neg, abs_neg]
  have h1 : |sin (π * y)| = sin (π * |y|) := by
    have := habs' 1
    simp only [one_mul] at this
    rw [this, abs_of_pos hsinpos]
  have hz1 : ‖e y - 1‖ = 2 * sin (π * |y|) := by rw [norm_e_sub_one, h1]
  have hzne : e y ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hz1
    linarith
  have hzL : ‖e y ^ L - 1‖ = 2 * |sin (π * (L * |y|))| := by
    rw [← e_nat_mul, norm_e_sub_one, habs' L]
  have hnorm : ‖∑ t ∈ range L, e (t * x)‖ = |sin (π * (L * |y|))| / sin (π * |y|) := by
    rw [hsum, geom_sum_eq hzne, norm_div, hzL, hz1]
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [hnorm, div_le_iff₀ hsinpos]
  have hcos0 : 0 ≤ cos (π * δ / 2) := le_trans (by norm_num) hhalf
  by_cases hbig : 1 ≤ (L : ℝ) * |y|
  · have hs : 2 * |y| ≤ sin (π * |y|) := by
      have h := mul_le_sin (x := π * |y|) (by positivity) (by nlinarith [pi_pos])
      have : 2 / π * (π * |y|) = 2 * |y| := by
        field_simp
      linarith
    refine le_trans (abs_sin_le_one _) ?_
    have h2 : (1 : ℝ) ≤ (L : ℝ) * (1 / 2) * (2 * |y|) := by nlinarith
    refine le_trans h2 ?_
    have h3 : (L : ℝ) * (1 / 2) ≤ L * cos (π * δ / 2) :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    exact mul_le_mul h3 hs (by positivity) (mul_nonneg (by positivity) hcos0)
  · push Not at hbig
    have hLu0 : 0 ≤ (L : ℝ) * |y| := by positivity
    have hsinL : 0 ≤ sin (π * (L * |y|)) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    rw [abs_of_nonneg hsinL]
    have hdouble : sin (π * (L * |y|))
        = 2 * sin ((L : ℝ) / 2 * (π * |y|)) * cos ((L : ℝ) / 2 * (π * |y|)) := by
      rw [← sin_two_mul]
      congr 1
      ring
    have hhalfang : (L : ℝ) / 2 * (π * |y|) ≤ π / 2 := by nlinarith [pi_pos]
    have hk : sin ((L : ℝ) / 2 * (π * |y|)) ≤ (L : ℝ) / 2 * sin (π * |y|) :=
      sin_mul_le (by linarith) (by positivity) (le_trans hhalfang (by linarith [pi_pos]))
    have hc0 : 0 ≤ cos ((L : ℝ) / 2 * (π * |y|)) := by
      apply cos_nonneg_of_mem_Icc
      constructor
      · have : 0 ≤ (L : ℝ) / 2 * (π * |y|) := by positivity
        linarith [pi_pos]
      · exact hhalfang
    have hc : cos ((L : ℝ) / 2 * (π * |y|)) ≤ cos (π * δ / 2) := by
      refine cos_le_cos_of_nonneg_of_le_pi hpd0 (le_trans hhalfang (by linarith [pi_pos])) ?_
      have : π * δ ≤ π * (L * |y|) := mul_le_mul_of_nonneg_left (hu ▸ hx) pi_pos.le
      nlinarith
    rw [hdouble]
    have h4 : 2 * sin ((L : ℝ) / 2 * (π * |y|)) ≤ (L : ℝ) * sin (π * |y|) := by linarith
    have h5 := mul_le_mul h4 hc hc0 (mul_nonneg (by positivity) hsinpos.le)
    calc _ ≤ (L : ℝ) * sin (π * |y|) * cos (π * δ / 2) := h5
      _ = (L : ℝ) * cos (π * δ / 2) * sin (π * |y|) := by ring

/-- the mean of the character over a finite set of integers -/
noncomputable def mean (J : Finset ℕ) (x : ℝ) : ℂ := (∑ t ∈ J, e (t * x)) / (J.card : ℂ)

lemma norm_mean_le_one (J : Finset ℕ) (x : ℝ) : ‖mean J x‖ ≤ 1 := by
  unfold mean
  rw [norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos J.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    refine le_trans (norm_sum_le _ _) ?_
    simp [norm_e]

/-- A set with a run of at least half of its elements has a small mean away from `0`. -/
theorem block_factor (J : Finset ℕ) (a L : ℕ) (hsub : Ico a (a + L) ⊆ J) (hhalf : J.card ≤ 2 * L)
    (hL : 2 ≤ L) (x δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hx : δ ≤ L * nd x) :
    ‖mean J x‖ ≤ (1 + cos (π * δ / 2)) / 2 := by
  set c := cos (π * δ / 2) with hc
  have hc1 : c ≤ 1 := cos_le_one _
  have hLJ : L ≤ J.card := by
    have := card_le_card hsub
    simpa using this
  have hJpos : (0 : ℝ) < J.card := by
    have : 0 < J.card := by omega
    exact_mod_cast this
  have hrun : ∑ t ∈ Ico a (a + L), e (t * x) = e (a * x) * ∑ t ∈ range L, e (t * x) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mul_sum]
    refine sum_congr rfl (fun t _ => ?_)
    rw [← e_add]
    congr 1
    push_cast
    ring
  have hsplit : ∑ t ∈ J, e (t * x)
      = ∑ t ∈ J \ Ico a (a + L), e (t * x) + ∑ t ∈ Ico a (a + L), e (t * x) :=
    (sum_sdiff hsub).symm
  have hrest : ‖∑ t ∈ J \ Ico a (a + L), e (t * x)‖ ≤ (J.card : ℝ) - L := by
    refine le_trans (norm_sum_le _ _) ?_
    simp only [norm_e, sum_const, nsmul_eq_mul, mul_one]
    rw [card_sdiff_of_subset hsub, Nat.card_Ico, Nat.add_sub_cancel_left, Nat.cast_sub hLJ]
  have hmain : ‖∑ t ∈ Ico a (a + L), e (t * x)‖ ≤ L * c := by
    rw [hrun, norm_mul, norm_e, one_mul]
    exact dirichlet_bound L hL x δ hδ0 hδ hx
  have htot : ‖∑ t ∈ J, e (t * x)‖ ≤ (J.card : ℝ) - L * (1 - c) := by
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    calc _ ≤ ((J.card : ℝ) - L) + L * c := add_le_add hrest hmain
      _ = _ := by ring
  unfold mean
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hJpos]
  refine le_trans htot ?_
  have h2 : (J.card : ℝ) ≤ 2 * L := by exact_mod_cast hhalf
  nlinarith

/-! ### Levels, balls and digit windows -/

def T (p j : ℕ) : ℕ := p ^ (2 * j - 1)

def Q (p j : ℕ) : ℕ := p ^ ((j - 1) ^ 2)

lemma Q_succ (p n : ℕ) : Q p (n + 1) = p ^ (n ^ 2) := by simp [Q]

lemma Q_mul_T (p n : ℕ) : Q p (n + 1) * T p (n + 1) = p ^ ((n + 1) ^ 2) := by
  rw [Q_succ, T, ← pow_add]
  congr 1
  have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [this]
  ring

lemma Q_step (p n : ℕ) : Q p (n + 2) = Q p (n + 1) * T p (n + 1) := by
  rw [Q_mul_T, Q_succ]

lemma T_pos {p j : ℕ} (hp : 0 < p) : 0 < T p j := pow_pos hp _

lemma Q_pos {p j : ℕ} (hp : 0 < p) : 0 < Q p j := pow_pos hp _

/-- admissible digits when the lower part, divided by its modulus, equals `s` -/
noncomputable def Win (N : ℕ) (r θ s : ℝ) : Finset ℕ :=
  (range N).filter (fun t => nd (((t : ℝ) + s) / N - θ) < r)

/-- the integers strictly inside the window -/
noncomputable def Ints (N : ℕ) (r θ s : ℝ) : Finset ℤ :=
  Ioo ⌊(N : ℝ) * (θ - r) - s⌋ ⌈(N : ℝ) * (θ + r) - s⌉

lemma mem_Ints {N : ℕ} {r θ s : ℝ} {k : ℤ} :
    k ∈ Ints N r θ s ↔ (N : ℝ) * (θ - r) - s < k ∧ (k : ℝ) < (N : ℝ) * (θ + r) - s := by
  unfold Ints
  rw [mem_Ioo, Int.floor_lt, Int.lt_ceil]

lemma window_iff {N : ℕ} (hN : 0 < N) (r θ s : ℝ) (k : ℤ) :
    |((k : ℝ) + s) / N - θ| < r ↔ k ∈ Ints N r θ s := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mem_Ints, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hN', div_lt_iff₀ hN']
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

lemma Win_eq_image {N : ℕ} (hN : 0 < N) (r θ s : ℝ) :
    Win N r θ s = (Ints N r θ s).image (fun k => (k % (N : ℤ)).toNat) := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have hNr : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact this.ne'
  have key : ∀ (t : ℕ) (m : ℤ),
      ((t : ℝ) + s) / N - θ - (m : ℝ) = (((t : ℤ) - m * N : ℤ) + s) / N - θ := by
    intro t m
    push_cast
    field_simp
    ring
  ext t
  simp only [Win, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨m, hm⟩ := (nd_lt_iff _ _).mp h
    rw [key t m] at hm
    refine ⟨(t : ℤ) - m * N, (window_iff hN _ _ _ _).mp hm, ?_⟩
    have : ((t : ℤ) - m * N) % (N : ℤ) = t := by
      rw [Int.sub_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)
    rw [this]
    simp
  · rintro ⟨k, hk, rfl⟩
    have h0 : 0 ≤ k % (N : ℤ) := Int.emod_nonneg _ hNz.ne'
    have h1 : k % (N : ℤ) < N := Int.emod_lt_of_pos _ hNz
    refine ⟨by omega, ?_⟩
    rw [nd_lt_iff]
    refine ⟨-(k / (N : ℤ)), ?_⟩
    rw [key]
    have hcast : (((k % (N : ℤ)).toNat : ℕ) : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg h0
    have : (((k % (N : ℤ)).toNat : ℕ) : ℤ) - -(k / (N : ℤ)) * N = k := by
      rw [hcast]
      have := Int.emod_add_ediv_mul k (N : ℤ)
      linarith
    rw [this]
    exact (window_iff hN _ _ _ _).mpr hk

lemma emod_injOn_Ints {N : ℕ} (hN : 0 < N) {r θ s : ℝ} (hr : r < 1 / 2) :
    Set.InjOn (fun k : ℤ => (k % (N : ℤ)).toNat) (Ints N r θ s) := by
  intro k hk k' hk' h
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mem_coe, mem_Ints] at hk hk'
  have hmod : k % (N : ℤ) = k' % (N : ℤ) := by
    have h0 := Int.emod_nonneg k hNz.ne'
    have h0' := Int.emod_nonneg k' hNz.ne'
    simp only at h
    omega
  have hdvd : (N : ℤ) ∣ k - k' := (Int.ModEq.dvd (a := k') (b := k) hmod.symm)
  have hlt : |k - k'| < (N : ℤ) := by
    have h1 : |(k : ℝ) - k'| < N := by
      rw [abs_lt]
      constructor <;> nlinarith [hk.1, hk.2, hk'.1, hk'.2]
    exact_mod_cast h1
  have := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega

lemma card_Win {N : ℕ} (hN : 0 < N) {r θ s : ℝ} (hr : r < 1 / 2) :
    (Win N r θ s).card = (Ints N r θ s).card := by
  rw [Win_eq_image hN]
  exact card_image_of_injOn (emod_injOn_Ints hN hr)

lemma card_Ints_bounds (N : ℕ) (r θ s : ℝ) (h : 1 < r * N) :
    2 * r * N - 1 ≤ ((Ints N r θ s).card : ℝ) ∧ ((Ints N r θ s).card : ℝ) ≤ 2 * r * N + 1 := by
  set a := (N : ℝ) * (θ - r) - s with ha
  set b := (N : ℝ) * (θ + r) - s with hb
  have hab : b - a = 2 * r * N := by rw [ha, hb]; ring
  have h1 : (b : ℝ) ≤ ⌈b⌉ := Int.le_ceil b
  have h2 : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
  have h3 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have h4 : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
  have hpos : (0 : ℤ) ≤ ⌈b⌉ - ⌊a⌋ - 1 := by
    have : (1 : ℝ) < (⌈b⌉ : ℝ) - ⌊a⌋ := by nlinarith
    have : (1 : ℤ) < ⌈b⌉ - ⌊a⌋ := by exact_mod_cast this
    omega
  have hcard : ((Ints N r θ s).card : ℤ) = ⌈b⌉ - ⌊a⌋ - 1 := by
    unfold Ints
    rw [← ha, ← hb, Int.card_Ioo, Int.toNat_of_nonneg hpos]
  have hcardr : ((Ints N r θ s).card : ℝ) = (⌈b⌉ : ℝ) - ⌊a⌋ - 1 := by exact_mod_cast hcard
  rw [hcardr]
  constructor <;> linarith

lemma card_Win_bounds {N : ℕ} (hN : 0 < N) {r θ s : ℝ} (hr : r < 1 / 2) (h : 1 < r * N) :
    2 * r * N - 1 ≤ ((Win N r θ s).card : ℝ) ∧ ((Win N r θ s).card : ℝ) ≤ 2 * r * N + 1 := by
  rw [card_Win hN hr]
  exact card_Ints_bounds N r θ s h

lemma card_Win_sdiff {N : ℕ} (hN : 0 < N) {r θ s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (Win N r θ s \ Win N r θ 0).card ≤ 1 ∧ (Win N r θ 0 \ Win N r θ s).card ≤ 1 := by
  rw [Win_eq_image hN, Win_eq_image hN]
  have himg : ∀ A B : Finset ℤ,
      (A.image (fun k : ℤ => (k % (N : ℤ)).toNat) \ B.image (fun k : ℤ => (k % (N : ℤ)).toNat)).card
        ≤ (A \ B).card := by
    intro A B
    refine le_trans (card_le_card ?_) (card_image_le (f := fun k : ℤ => (k % (N : ℤ)).toNat))
    intro t ht
    rw [mem_sdiff, mem_image] at ht
    obtain ⟨⟨k, hk, rfl⟩, hnot⟩ := ht
    refine mem_image_of_mem _ (mem_sdiff.mpr ⟨hk, fun hB => hnot (mem_image_of_mem _ hB)⟩)
  constructor
  · refine le_trans (himg _ _) ?_
    refine card_le_one.mpr (fun k hk k' hk' => ?_)
    have key : ∀ k ∈ Ints N r θ s \ Ints N r θ 0,
        (N : ℝ) * (θ - r) - s < k ∧ (k : ℝ) ≤ (N : ℝ) * (θ - r) := by
      intro k hk
      rw [mem_sdiff, mem_Ints, mem_Ints, sub_zero, sub_zero] at hk
      refine ⟨hk.1.1, ?_⟩
      by_contra hc
      push Not at hc
      exact hk.2 ⟨hc, by linarith [hk.1.2]⟩
    have a := key k hk
    have b := key k' hk'
    have h1 : (k : ℝ) - k' < 1 := by linarith
    have h2 : (k' : ℝ) - k < 1 := by linarith
    have h1' : k - k' < 1 := by exact_mod_cast h1
    have h2' : k' - k < 1 := by exact_mod_cast h2
    omega
  · refine le_trans (himg _ _) ?_
    refine card_le_one.mpr (fun k hk k' hk' => ?_)
    have key : ∀ k ∈ Ints N r θ 0 \ Ints N r θ s,
        (N : ℝ) * (θ + r) - s ≤ k ∧ (k : ℝ) < (N : ℝ) * (θ + r) := by
      intro k hk
      rw [mem_sdiff, mem_Ints, mem_Ints, sub_zero, sub_zero] at hk
      refine ⟨?_, hk.1.2⟩
      by_contra hc
      push Not at hc
      exact hk.2 ⟨by linarith [hk.1.1], hc⟩
    have a := key k hk
    have b := key k' hk'
    have h1 : (k : ℝ) - k' < 1 := by linarith
    have h2 : (k' : ℝ) - k < 1 := by linarith
    have h1' : k - k' < 1 := by exact_mod_cast h1
    have h2' : k' - k < 1 := by exact_mod_cast h2
    omega

/-- A window of residues contains a run of consecutive integers with at least half of its elements. -/
lemma exists_run {N : ℕ} (hN : 0 < N) {r θ s : ℝ} (hr : r < 1 / 2) :
    ∃ a L : ℕ, Ico a (a + L) ⊆ Win N r θ s ∧ (Win N r θ s).card ≤ 2 * L := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  set n := (Win N r θ s).card with hn
  have hnI : n = (Ints N r θ s).card := card_Win hN hr
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact ⟨0, 0, by simp, by omega⟩
  set k0 : ℤ := ⌊(N : ℝ) * (θ - r) - s⌋ + 1 with hk0
  set b : ℤ := ⌈(N : ℝ) * (θ + r) - s⌉ with hb
  have hIco : Ints N r θ s = Ico k0 b := by
    ext k
    rw [Ints, mem_Ioo, mem_Ico, hk0, ← hb]
    omega
  have hnb : (n : ℤ) = b - k0 := by
    have h1 : n = (b - k0).toNat := by rw [hnI, hIco, Int.card_Ico]
    omega
  have hnN : n ≤ N := by
    have : (Win N r θ s).card ≤ (range N).card := card_le_card (filter_subset _ _)
    simpa [← hn] using this
  set a : ℕ := (k0 % (N : ℤ)).toNat with ha
  have haz : (a : ℤ) = k0 % (N : ℤ) := by
    rw [ha]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hNz.ne')
  have haN : a < N := by
    have := Int.emod_lt_of_pos k0 hNz
    omega
  have hmem : ∀ (i t : ℕ), i < n → t < N → (N : ℤ) ∣ ((a : ℤ) + i - t) → t ∈ Win N r θ s := by
    intro i t hi ht hdvd
    rw [Win_eq_image hN, mem_image]
    refine ⟨k0 + i, ?_, ?_⟩
    · rw [hIco, mem_Ico]
      constructor <;> omega
    · have h1 : (k0 + (i : ℤ)) % (N : ℤ) = (t : ℤ) % (N : ℤ) := by
        have h2 : (N : ℤ) ∣ (k0 + (i : ℤ)) - t := by
          have h3 : (N : ℤ) ∣ k0 - a := by
            rw [haz]
            exact Int.dvd_self_sub_emod
          have h4 := dvd_add h3 hdvd
          have : k0 - (a : ℤ) + ((a : ℤ) + i - t) = k0 + i - t := by ring
          rwa [this] at h4
        exact (Int.ModEq.eq (Int.modEq_iff_dvd.mpr h2).symm)
      rw [h1, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)]
      simp
  by_cases hwrap : a + n ≤ N
  · refine ⟨a, n, fun t ht => ?_, by omega⟩
    rw [mem_Ico] at ht
    refine hmem (t - a) t (by omega) (by omega) ?_
    have : (a : ℤ) + ((t - a : ℕ) : ℤ) - t = 0 := by omega
    rw [this]
    exact dvd_zero _
  push Not at hwrap
  by_cases hlong : n ≤ 2 * (N - a)
  · refine ⟨a, N - a, fun t ht => ?_, by omega⟩
    rw [mem_Ico] at ht
    refine hmem (t - a) t (by omega) (by omega) ?_
    have : (a : ℤ) + ((t - a : ℕ) : ℤ) - t = 0 := by omega
    rw [this]
    exact dvd_zero _
  · refine ⟨0, a + n - N, fun t ht => ?_, by omega⟩
    rw [mem_Ico] at ht
    refine hmem (N - a + t) t (by omega) (by omega) ?_
    have : (a : ℤ) + ((N - a + t : ℕ) : ℤ) - t = N := by omega
    rw [this]

/-- digits of level `j` for the target alone -/
noncomputable def J (θ : ℕ → ℝ) (r : ℝ) (p j : ℕ) : Finset ℕ := Win (T p j) r (θ j) 0

/-- digits of level `j` above the lower part `y` -/
noncomputable def H (θ : ℕ → ℝ) (r : ℝ) (p j y : ℕ) : Finset ℕ :=
  Win (T p j) r (θ j) ((y : ℝ) / Q p j)

/-- the ball of depth `n` -/
noncomputable def ball (θ : ℕ → ℝ) (r : ℝ) (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => ((ball θ r p n ×ˢ range (T p (n + 1))).filter
        (fun yt => yt.2 ∈ H θ r p (n + 1) yt.1)).image (fun yt => yt.1 + Q p (n + 1) * yt.2)

/-- `i` further levels above level `m`, with the digits taken from `J` -/
noncomputable def ext (θ : ℕ → ℝ) (r : ℝ) (p : ℕ) (base : Finset ℕ) (m : ℕ) : ℕ → Finset ℕ
  | 0 => base
  | i + 1 => (ext θ r p base m i ×ˢ J θ r p (m + i + 1)).image
        (fun yt => yt.1 + Q p (m + i + 1) * yt.2)

lemma injOn_digit {Qn : ℕ} (hQ : 0 < Qn) (F G : Finset ℕ) (hF : ∀ y ∈ F, y < Qn) :
    Set.InjOn (fun yt : ℕ × ℕ => yt.1 + Qn * yt.2) (F ×ˢ G : Finset (ℕ × ℕ)) := by
  rintro ⟨y, t⟩ h ⟨y', t'⟩ h' heq
  rw [mem_coe, mem_product] at h h'
  have hy := hF y h.1
  have hy' := hF y' h'.1
  simp only at heq
  have h1 : y = y' := by
    have := congrArg (fun n => n % Qn) heq
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy'] using this
  have h2 : t = t' := by
    rw [h1] at heq
    exact Nat.eq_of_mul_eq_mul_left hQ (by omega)
  rw [h1, h2]

lemma digit_lt {Qn Tn y t : ℕ} (hy : y < Qn) (ht : t < Tn) : y + Qn * t < Qn * Tn := by
  calc y + Qn * t < Qn + Qn * t := by omega
    _ = Qn * (t + 1) := by ring
    _ ≤ Qn * Tn := Nat.mul_le_mul_left _ ht

lemma J_lt {θ : ℕ → ℝ} {r : ℝ} {p j t : ℕ} (h : t ∈ J θ r p j) : t < T p j :=
  mem_range.mp (mem_filter.mp h).1

lemma ball_lt {θ : ℕ → ℝ} {r : ℝ} {p : ℕ} (_hp : 0 < p) (n : ℕ) :
    ∀ x ∈ ball θ r p n, x < Q p (n + 1) := by
  induction n with
  | zero => simp [ball, Q]
  | succ n ih =>
    intro x hx
    rw [ball, mem_image] at hx
    obtain ⟨⟨y, t⟩, hyt, rfl⟩ := hx
    rw [mem_filter, mem_product, mem_range] at hyt
    rw [Q_step]
    exact digit_lt (ih y hyt.1.1) hyt.1.2

lemma ext_lt {θ : ℕ → ℝ} {r : ℝ} {p m : ℕ} {base : Finset ℕ} (hb : ∀ x ∈ base, x < Q p (m + 1))
    (i : ℕ) : ∀ x ∈ ext θ r p base m i, x < Q p (m + i + 1) := by
  induction i with
  | zero => simpa [ext] using hb
  | succ i ih =>
    intro x hx
    rw [ext, mem_image] at hx
    obtain ⟨⟨y, t⟩, hyt, rfl⟩ := hx
    rw [mem_product] at hyt
    have : Q p (m + (i + 1) + 1) = Q p (m + i + 1) * T p (m + i + 1) := Q_step p (m + i)
    rw [this]
    exact digit_lt (ih y hyt.1) (J_lt hyt.2)

/-! ### Distances between uniform distributions -/

noncomputable def prob (F : Finset ℕ) (x : ℕ) : ℝ := if x ∈ F then 1 / (F.card : ℝ) else 0

noncomputable def dist (F G : Finset ℕ) : ℝ := ∑ x ∈ F ∪ G, |prob F x - prob G x|

lemma dist_eq_sum (F G U : Finset ℕ) (h : F ∪ G ⊆ U) :
    dist F G = ∑ x ∈ U, |prob F x - prob G x| := by
  refine sum_subset h (fun x _ hx => ?_)
  rw [mem_union, not_or] at hx
  simp [prob, hx.1, hx.2]

lemma dist_comm (F G : Finset ℕ) : dist F G = dist G F := by
  unfold dist
  rw [union_comm]
  exact sum_congr rfl (fun x _ => abs_sub_comm _ _)

lemma dist_triangle (F G H' : Finset ℕ) : dist F H' ≤ dist F G + dist G H' := by
  set U := F ∪ G ∪ H'
  have h1 : F ∪ H' ⊆ U := by
    intro x hx
    simp only [U, mem_union] at hx ⊢
    tauto
  have h2 : F ∪ G ⊆ U := subset_union_left
  have h3 : G ∪ H' ⊆ U := by
    intro x hx
    simp only [U, mem_union] at hx ⊢
    tauto
  rw [dist_eq_sum F H' U h1, dist_eq_sum F G U h2, dist_eq_sum G H' U h3, ← sum_add_distrib]
  exact sum_le_sum (fun x _ => abs_sub_le _ _ _)

lemma dist_le_of_card_le {F G : Finset ℕ} (hG : G.Nonempty) (h : G.card ≤ F.card) :
    dist F G ≤ 2 * ((F \ G).card : ℝ) / F.card := by
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  have hfg : (G.card : ℝ) ≤ F.card := by exact_mod_cast h
  have hf : (0 : ℝ) < F.card := lt_of_lt_of_le hg hfg
  have hF : ((F \ G).card : ℝ) + (F ∩ G).card = F.card := by
    exact_mod_cast card_sdiff_add_card_inter F G
  have hG' : ((G \ F).card : ℝ) + (F ∩ G).card = G.card := by
    have := card_sdiff_add_card_inter G F
    rw [inter_comm] at this
    exact_mod_cast this
  have hsplit : F ∪ G = (F \ G) ∪ (F ∩ G) ∪ (G \ F) := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have d1 : Disjoint (F \ G) (F ∩ G) := by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hx').2
  have d2 : Disjoint ((F \ G) ∪ (F ∩ G)) (G \ F) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_union, mem_sdiff, mem_inter] at hx
    rw [mem_sdiff] at hx'
    rcases hx with hx | hx
    · exact hx.2 hx'.1
    · exact hx'.2 hx.1
  have e1 : ∑ x ∈ F \ G, |prob F x - prob G x| = (F \ G).card * (1 / (F.card : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun x hx => ?_)
    rw [mem_sdiff] at hx
    simp [prob, hx.1, hx.2]
  have e2 : ∑ x ∈ F ∩ G, |prob F x - prob G x|
      = (F ∩ G).card * (1 / (G.card : ℝ) - 1 / F.card) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun x hx => ?_)
    rw [mem_inter] at hx
    simp only [prob, ite_eq_left hx.1, ite_eq_left hx.2]
    rw [abs_sub_comm, abs_of_nonneg]
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hg hfg
  have e3 : ∑ x ∈ G \ F, |prob F x - prob G x| = (G \ F).card * (1 / (G.card : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun x hx => ?_)
    rw [mem_sdiff] at hx
    simp [prob, hx.1, hx.2]
  unfold dist
  rw [hsplit, sum_union d2, sum_union d1, e1, e2, e3]
  have hval : ((F \ G).card : ℝ) * (1 / F.card) + (F ∩ G).card * (1 / G.card - 1 / F.card)
      + (G \ F).card * (1 / G.card) = 2 * (F \ G).card / F.card := by
    have h1 : ((G \ F).card : ℝ) = G.card - (F ∩ G).card := by linarith
    have h2 : ((F ∩ G).card : ℝ) = F.card - (F \ G).card := by linarith
    rw [h1, h2]
    field_simp
    ring
  exact hval.le

lemma dist_le_sdiff {F G : Finset ℕ} (hF : F.Nonempty) (hG : G.Nonempty) (m : ℝ) (hm : 0 < m)
    (hFm : m ≤ F.card) (hGm : m ≤ G.card) (d : ℝ) (h1 : ((F \ G).card : ℝ) ≤ d)
    (h2 : ((G \ F).card : ℝ) ≤ d) : dist F G ≤ 2 * d / m := by
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg _) h1
  rcases le_total G.card F.card with h | h
  · refine le_trans (dist_le_of_card_le hG h) ?_
    exact div_le_div₀ (by linarith) (by linarith) hm hFm
  · rw [dist_comm]
    refine le_trans (dist_le_of_card_le hF h) ?_
    exact div_le_div₀ (by linarith) (by linarith) hm hGm

lemma card_image_digit {Qn : ℕ} (hQ : 0 < Qn) (F G : Finset ℕ) (hF : ∀ y ∈ F, y < Qn) :
    ((F ×ˢ G).image (fun yt => yt.1 + Qn * yt.2)).card = F.card * G.card := by
  rw [card_image_of_injOn (injOn_digit hQ F G hF), card_product]

lemma prob_image_digit {Qn : ℕ} (hQ : 0 < Qn) (F G U : Finset ℕ) (hF : ∀ y ∈ F, y < Qn)
    (hFU : F ⊆ U) (hU : ∀ y ∈ U, y < Qn) {y t : ℕ} (hy : y ∈ U) (ht : t ∈ G) :
    prob ((F ×ˢ G).image (fun yt => yt.1 + Qn * yt.2)) (y + Qn * t) = prob F y / G.card := by
  have hiff : y + Qn * t ∈ (F ×ˢ G).image (fun yt => yt.1 + Qn * yt.2) ↔ y ∈ F := by
    constructor
    · intro h
      rw [mem_image] at h
      obtain ⟨⟨y', t'⟩, h', heq⟩ := h
      rw [mem_product] at h'
      have hy' := hU y' (hFU h'.1)
      have := congrArg (fun n => n % Qn) heq
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy', Nat.mod_eq_of_lt (hU y hy)] at this
      exact this ▸ h'.1
    · intro h
      exact mem_image.mpr ⟨(y, t), mem_product.mpr ⟨h, ht⟩, rfl⟩
  unfold prob
  by_cases h : y ∈ F
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, card_image_digit hQ F G hF]
    push_cast
    rw [div_div]
  · rw [ite_eq_right (fun c => h (hiff.mp c)), ite_eq_right h, zero_div]

lemma dist_image_digit {Qn : ℕ} (hQ : 0 < Qn) (F F' G : Finset ℕ) (hF : ∀ y ∈ F, y < Qn)
    (hF' : ∀ y ∈ F', y < Qn) (hG : G.Nonempty) :
    dist ((F ×ˢ G).image (fun yt => yt.1 + Qn * yt.2))
        ((F' ×ˢ G).image (fun yt => yt.1 + Qn * yt.2)) = dist F F' := by
  set U := F ∪ F' with hUdef
  have hU : ∀ y ∈ U, y < Qn := fun y hy => by
    rcases mem_union.mp hy with h | h
    · exact hF y h
    · exact hF' y h
  have hsub : (F ×ˢ G).image (fun yt => yt.1 + Qn * yt.2)
      ∪ (F' ×ˢ G).image (fun yt => yt.1 + Qn * yt.2)
      ⊆ (U ×ˢ G).image (fun yt => yt.1 + Qn * yt.2) :=
    union_subset (image_subset_image (product_subset_product_left subset_union_left))
      (image_subset_image (product_subset_product_left subset_union_right))
  rw [dist_eq_sum _ _ _ hsub, sum_image (injOn_digit hQ U G hU), sum_product]
  unfold dist
  rw [← hUdef]
  refine sum_congr rfl (fun y hy => ?_)
  have hcard : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  have : ∀ t ∈ G, |prob ((F ×ˢ G).image (fun yt => yt.1 + Qn * yt.2)) (y + Qn * t)
      - prob ((F' ×ˢ G).image (fun yt => yt.1 + Qn * yt.2)) (y + Qn * t)|
      = |prob F y - prob F' y| / G.card := by
    intro t ht
    rw [prob_image_digit hQ F G U hF subset_union_left hU hy ht,
      prob_image_digit hQ F' G U hF' subset_union_right hU hy ht, ← sub_div, abs_div,
      abs_of_pos hcard]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  field_simp

/-! ### Residues and Fourier coefficients -/

noncomputable def prR (F : Finset ℕ) (q : ℕ) (a : ZMod q) : ℝ :=
  ((F.filter (fun x : ℕ => (x : ZMod q) = a)).card : ℝ) / F.card

noncomputable def E (F : Finset ℕ) (q : ℕ) [NeZero q] : ℝ := ∑ a : ZMod q, |prR F q a - 1 / q|

noncomputable def hat (F : Finset ℕ) (q h : ℕ) : ℂ := mean F ((h : ℝ) / q)

lemma prR_eq_sum (F U : Finset ℕ) (h : F ⊆ U) (q : ℕ) (a : ZMod q) :
    prR F q a = ∑ x ∈ U.filter (fun x : ℕ => (x : ZMod q) = a), prob F x := by
  unfold prR prob
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one_div]
  congr 3
  ext x
  simp only [mem_filter, mem_inter]
  constructor
  · rintro ⟨hx, ha⟩
    exact ⟨⟨h hx, ha⟩, hx⟩
  · rintro ⟨⟨_, ha⟩, hx⟩
    exact ⟨hx, ha⟩

lemma E_le_E_add_dist (F G : Finset ℕ) (q : ℕ) [NeZero q] : E F q ≤ E G q + dist F G := by
  set U := F ∪ G
  have key : ∀ a : ZMod q, |prR F q a - 1 / q|
      ≤ |prR G q a - 1 / q| + ∑ x ∈ U.filter (fun x : ℕ => (x : ZMod q) = a), |prob F x - prob G x| := by
    intro a
    have h1 : |prR F q a - prR G q a|
        ≤ ∑ x ∈ U.filter (fun x : ℕ => (x : ZMod q) = a), |prob F x - prob G x| := by
      rw [prR_eq_sum F U subset_union_left, prR_eq_sum G U subset_union_right,
        ← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    have h2 := abs_sub_le (prR F q a) (prR G q a) (1 / (q : ℝ))
    linarith
  unfold E
  refine le_trans (sum_le_sum (fun a _ => key a)) ?_
  rw [sum_add_distrib]
  refine add_le_add le_rfl (le_of_eq ?_)
  exact sum_fiberwise U (fun x => (x : ZMod q)) (fun x => |prob F x - prob G x|)

lemma sum_e_div (q : ℕ) (hq : 0 < q) (d : ℤ) (hd : |d| < (q : ℤ)) :
    ∑ h ∈ range q, e ((h : ℝ) * ((d : ℝ) / q)) = if d = 0 then (q : ℂ) else 0 := by
  have hq' : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact this.ne'
  split_ifs with h0
  · subst h0
    simp [e_zero]
  · have hsum : ∑ h ∈ range q, e ((h : ℝ) * ((d : ℝ) / q))
        = ∑ h ∈ range q, e ((d : ℝ) / q) ^ h :=
      sum_congr rfl (fun h _ => e_nat_mul _ _)
    have hne : e ((d : ℝ) / q) ≠ 1 := by
      intro h
      unfold e at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
      have h2 : (((d : ℝ) / q : ℝ) : ℂ) = (n : ℂ) := by
        have : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        apply mul_left_cancel₀ this
        rw [hn]
        ring
      have h3 : (d : ℝ) / q = (n : ℝ) := by exact_mod_cast h2
      rw [div_eq_iff hq'] at h3
      have h4 : d = n * (q : ℤ) := by exact_mod_cast h3
      have h5 : (q : ℤ) ∣ d := ⟨n, by rw [h4, mul_comm]⟩
      exact h0 (Int.eq_zero_of_abs_lt_dvd h5 hd)
    have hpow : e ((d : ℝ) / q) ^ q = 1 := by
      rw [← e_nat_mul]
      have : (q : ℝ) * ((d : ℝ) / q) = (d : ℝ) := by field_simp
      rw [this, e_int]
    rw [hsum, geom_sum_eq hne, hpow, sub_self, zero_div]

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

/-- Parseval on `ZMod q` for real weights. -/
lemma parseval (q : ℕ) [NeZero q] (v : ZMod q → ℝ) :
    ∑ h ∈ range q, ‖∑ a : ZMod q, (v a : ℂ) * e ((h : ℝ) * ((a.val : ℝ) / q))‖ ^ 2
      = q * ∑ a : ZMod q, v a ^ 2 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hC : ∑ h ∈ range q,
      (∑ a : ZMod q, (v a : ℂ) * e ((h : ℝ) * ((a.val : ℝ) / q)))
        * (starRingEnd ℂ) (∑ b : ZMod q, (v b : ℂ) * e ((h : ℝ) * ((b.val : ℝ) / q)))
      = ((q * ∑ a : ZMod q, v a ^ 2 : ℝ) : ℂ) := by
    have step : ∀ h : ℕ,
        (∑ a : ZMod q, (v a : ℂ) * e ((h : ℝ) * ((a.val : ℝ) / q)))
          * (starRingEnd ℂ) (∑ b : ZMod q, (v b : ℂ) * e ((h : ℝ) * ((b.val : ℝ) / q)))
        = ∑ a : ZMod q, ∑ b : ZMod q, (v a : ℂ) * (v b : ℂ)
            * e ((h : ℝ) * ((((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) / q)) := by
      intro h
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
      rw [map_mul, Complex.conj_ofReal, conj_e]
      have : (h : ℝ) * ((((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) / q)
          = (h : ℝ) * ((a.val : ℝ) / q) + -((h : ℝ) * ((b.val : ℝ) / q)) := by
        push_cast
        ring
      rw [this, e_add]
      ring
    rw [sum_congr rfl (fun h _ => step h), sum_comm]
    have inner : ∀ a : ZMod q, (∑ h ∈ range q, ∑ b : ZMod q, (v a : ℂ) * (v b : ℂ)
        * e ((h : ℝ) * ((((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) / q))) = (v a : ℂ) * (v a : ℂ) * q := by
      intro a
      rw [sum_comm]
      have each : ∀ b : ZMod q, (∑ h ∈ range q, (v a : ℂ) * (v b : ℂ)
          * e ((h : ℝ) * ((((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) / q)))
          = if a = b then (v a : ℂ) * (v b : ℂ) * q else 0 := by
        intro b
        have hlt : |(a.val : ℤ) - (b.val : ℤ)| < (q : ℤ) := by
          have h1 := ZMod.val_lt a
          have h2 := ZMod.val_lt b
          rw [abs_lt]
          omega
        rw [← mul_sum, sum_e_div q hq _ hlt]
        have hiff : ((a.val : ℤ) - (b.val : ℤ) = 0) ↔ a = b := by
          constructor
          · intro h
            exact ZMod.val_injective q (by omega)
          · rintro rfl
            simp
        simp only [hiff]
        split_ifs <;> simp
      rw [sum_congr rfl (fun b _ => each b), sum_ite_eq]
      simp
    rw [sum_congr rfl (fun a _ => inner a)]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl (fun a _ => by ring)
  have hsq : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  rw [sum_congr rfl (fun h _ => hsq _)] at hC
  exact_mod_cast hC

/-- the character sum over residues equals the mean over the set -/
lemma sum_prR_e (F : Finset ℕ) (q h : ℕ) [NeZero q] :
    ∑ a : ZMod q, (prR F q a : ℂ) * e ((h : ℝ) * ((a.val : ℝ) / q)) = hat F q h := by
  have hq : (q : ℝ) ≠ 0 := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have : (0 : ℝ) < q := by exact_mod_cast this
    exact this.ne'
  have hx : ∀ x : ℕ, e ((x : ℝ) * ((h : ℝ) / q))
      = e ((h : ℝ) * ((((x : ZMod q)).val : ℝ) / q)) := by
    intro x
    rw [ZMod.val_natCast]
    have hdm : (x : ℝ) = ((x % q : ℕ) : ℝ) + (q : ℝ) * ((x / q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div x q).symm
    have : (x : ℝ) * ((h : ℝ) / q)
        = (h : ℝ) * (((x % q : ℕ) : ℝ) / q) + (((h * (x / q) : ℕ) : ℤ) : ℝ) := by
      conv_lhs => rw [hdm]
      generalize x % q = u
      generalize x / q = w
      push_cast
      field_simp
    rw [this, e_add, e_int, mul_one]
  have key : ∑ x ∈ F, e ((x : ℝ) * ((h : ℝ) / q))
      = ∑ a : ZMod q, ((F.filter (fun x : ℕ => (x : ZMod q) = a)).card : ℂ)
          * e ((h : ℝ) * ((a.val : ℝ) / q)) := by
    rw [← sum_fiberwise F (fun x => (x : ZMod q)) (fun x => e ((x : ℝ) * ((h : ℝ) / q)))]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun x hx' => ?_)
    rw [hx x, (mem_filter.mp hx').2]
  unfold hat mean prR
  rw [key, sum_div]
  refine sum_congr rfl (fun a _ => ?_)
  push_cast
  ring

lemma E_sq_le (F : Finset ℕ) (hF : F.Nonempty) (q : ℕ) [NeZero q] :
    E F q ^ 2 ≤ ∑ h ∈ Ioo 0 q, ‖hat F q h‖ ^ 2 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqr : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact this.ne'
  have hFr : (F.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
    exact this.ne'
  set v : ZMod q → ℝ := fun a => prR F q a - 1 / q with hv
  have hsum_pr : ∑ a : ZMod q, prR F q a = 1 := by
    unfold prR
    rw [← sum_div, div_eq_one_iff_eq hFr]
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod q))
      (s := F) (t := univ) (fun _ _ => mem_univ _)).symm
  have hsum_v : ∑ a : ZMod q, v a = 0 := by
    simp only [hv, sum_sub_distrib, hsum_pr, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have hV : ∀ h ∈ range q, ‖∑ a : ZMod q, (v a : ℂ) * e ((h : ℝ) * ((a.val : ℝ) / q))‖ ^ 2
      = if h = 0 then 0 else ‖hat F q h‖ ^ 2 := by
    intro h hh
    split_ifs with h0
    · subst h0
      simp only [Nat.cast_zero, zero_mul, e_zero, mul_one]
      rw [← Complex.ofReal_sum, hsum_v]
      simp
    · have huni : ∑ a : ZMod q, e ((h : ℝ) * ((a.val : ℝ) / q)) = 0 := by
        have hbij : ∑ a : ZMod q, e ((h : ℝ) * ((a.val : ℝ) / q))
            = ∑ t ∈ range q, e ((t : ℝ) * ((h : ℝ) / q)) := by
          refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr (ZMod.val_lt a))
            (fun a _ b _ hab => ZMod.val_injective q hab) (fun t ht => ?_) (fun a _ => ?_)
          · exact ⟨(t : ZMod q), mem_univ _, ZMod.val_cast_of_lt (mem_range.mp ht)⟩
          · congr 1
            ring
        have hlt : |(h : ℤ)| < (q : ℤ) := by
          rw [Nat.abs_cast]
          exact_mod_cast mem_range.mp hh
        have := sum_e_div q hq (h : ℤ) hlt
        rw [ite_eq_right (by exact_mod_cast h0)] at this
        rw [hbij]
        simpa using this
      have : ∑ a : ZMod q, (v a : ℂ) * e ((h : ℝ) * ((a.val : ℝ) / q)) = hat F q h := by
        have hsplit : ∀ a : ZMod q, (v a : ℂ) * e ((h : ℝ) * ((a.val : ℝ) / q))
            = (prR F q a : ℂ) * e ((h : ℝ) * ((a.val : ℝ) / q))
              - (1 / (q : ℂ)) * e ((h : ℝ) * ((a.val : ℝ) / q)) := by
          intro a
          simp only [hv]
          push_cast
          ring
        rw [sum_congr rfl (fun a _ => hsplit a), sum_sub_distrib, ← mul_sum, huni, mul_zero,
          sub_zero, sum_prR_e]
      rw [this]
  have hP := parseval q v
  rw [sum_congr rfl hV] at hP
  have hrange : ∑ h ∈ range q, (if h = 0 then (0 : ℝ) else ‖hat F q h‖ ^ 2)
      = ∑ h ∈ Ioo 0 q, ‖hat F q h‖ ^ 2 := by
    have hsub : Ioo 0 q ⊆ range q := fun x hx => mem_range.mpr (mem_Ioo.mp hx).2
    rw [← sum_subset hsub (fun x hx hnot => by
      rw [mem_range] at hx
      rw [mem_Ioo] at hnot
      rw [ite_eq_left (by omega)])]
    exact sum_congr rfl (fun x hx => by rw [ite_eq_right (by have := (mem_Ioo.mp hx).1; omega)])
  rw [hrange] at hP
  rw [hP]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod q))) (f := fun a => |v a|)
  rw [card_univ, ZMod.card] at hcs
  simp only [sq_abs] at hcs
  exact hcs

/-! ### Products of blocks -/

lemma hat_image_digit {Qn : ℕ} (hQ : 0 < Qn) (F G : Finset ℕ) (hF : ∀ y ∈ F, y < Qn) (q h : ℕ) :
    hat ((F ×ˢ G).image (fun yt => yt.1 + Qn * yt.2)) q h
      = hat F q h * mean G (((h * Qn : ℕ) : ℝ) / q) := by
  unfold hat mean
  rw [sum_image (injOn_digit hQ F G hF), card_image_digit hQ F G hF, sum_product]
  have : ∀ y t : ℕ, e (((y + Qn * t : ℕ) : ℝ) * ((h : ℝ) / q))
      = e ((y : ℝ) * ((h : ℝ) / q)) * e ((t : ℝ) * (((h * Qn : ℕ) : ℝ) / q)) := by
    intro y t
    rw [← e_add]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl (fun y _ => sum_congr rfl (fun t _ => this y t))]
  rw [← sum_mul_sum, div_mul_div_comm]
  push_cast
  ring

/-- the factor of level `j` at the frequency `h` -/
noncomputable def fac (θ : ℕ → ℝ) (r : ℝ) (p q h j : ℕ) : ℂ :=
  mean (J θ r p j) (((h * Q p j : ℕ) : ℝ) / q)

lemma hat_ext {θ : ℕ → ℝ} {r : ℝ} {p m : ℕ} (hp : 0 < p) {base : Finset ℕ}
    (hb : ∀ x ∈ base, x < Q p (m + 1)) (q h i : ℕ) :
    hat (ext θ r p base m i) q h = hat base q h * ∏ j ∈ Ioc m (m + i), fac θ r p q h j := by
  induction i with
  | zero => simp [ext]
  | succ i ih =>
    rw [ext, hat_image_digit (Q_pos hp) _ _ (ext_lt hb i), ih]
    have : m + (i + 1) = (m + i) + 1 := by omega
    rw [this, prod_Ioc_succ_top (by omega : m ≤ m + i), mul_assoc]
    rfl

lemma card_ext {θ : ℕ → ℝ} {r : ℝ} {p m : ℕ} (hp : 0 < p) {base : Finset ℕ}
    (hb : ∀ x ∈ base, x < Q p (m + 1)) (i : ℕ) :
    (ext θ r p base m i).card = base.card * ∏ j ∈ Ioc m (m + i), (J θ r p j).card := by
  induction i with
  | zero => simp [ext]
  | succ i ih =>
    rw [ext, card_image_digit (Q_pos hp) _ _ (ext_lt hb i), ih]
    have : m + (i + 1) = (m + i) + 1 := by omega
    rw [this, prod_Ioc_succ_top (by omega : m ≤ m + i), mul_assoc]

lemma ext_nonempty {θ : ℕ → ℝ} {r : ℝ} {p m : ℕ} {base : Finset ℕ} (hb : base.Nonempty) (i : ℕ)
    (hJ : ∀ j ∈ Ioc m (m + i), (J θ r p j).Nonempty) : (ext θ r p base m i).Nonempty := by
  induction i with
  | zero => simpa [ext] using hb
  | succ i ih =>
    rw [ext]
    refine Nonempty.image (Nonempty.product (ih (fun j hj => hJ j ?_)) (hJ _ ?_)) _
    · rw [mem_Ioc] at hj ⊢
      omega
    · rw [mem_Ioc]
      omega

/-! ### Resonances cannot persist -/

lemma nd_ge_inv {q n : ℕ} (hq : 0 < q) (h : ¬ q ∣ n) : 1 / (q : ℝ) ≤ nd ((n : ℝ) / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set k := round ((n : ℝ) / q) with hk
  have hne : (n : ℤ) - k * q ≠ 0 := by
    intro hc
    have : (q : ℤ) ∣ (n : ℤ) := ⟨k, by rw [mul_comm]; omega⟩
    exact h (Int.natCast_dvd_natCast.mp this)
  have h1 : (1 : ℤ) ≤ |(n : ℤ) - k * q| := Int.one_le_abs hne
  have h2 : (1 : ℝ) ≤ |(n : ℝ) - k * q| := by exact_mod_cast h1
  unfold nd
  rw [← hk]
  have : (n : ℝ) / q - k = ((n : ℝ) - k * q) / q := by field_simp
  rw [this, abs_div, abs_of_pos hqr]
  exact div_le_div_of_nonneg_right h2 hqr.le

theorem exists_resonance_free (p q h j g : ℕ) (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hh : ¬ q ∣ h) (hj : 1 ≤ j) (hg : 1 ≤ g) (hsize : q ≤ 2 * p ^ (g * (2 * j + g - 2))) :
    ∃ l ∈ Ico j (j + g), 1 / (2 * (T p l : ℝ)) ≤ nd (((h * Q p l : ℕ) : ℝ) / q) := by
  by_contra hc
  push Not at hc
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set x : ℕ → ℝ := fun l => ((h * Q p l : ℕ) : ℝ) / q with hx
  have hstep : ∀ l, 1 ≤ l → x (l + 1) = (T p l : ℝ) * x l := by
    intro l hl
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    simp only [hx]
    rw [Q_step]
    push_cast
    ring
  have hgrow : ∀ i, i < g → nd (x (j + i)) * (Q p j : ℝ) = (Q p (j + i) : ℝ) * nd (x j) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [add_zero, mul_comm]
    | succ i ih =>
      intro hi
      have hi' : i < g := by omega
      have hl : j + i ∈ Ico j (j + g) := by
        rw [mem_Ico]
        omega
      have hsmall := hc _ hl
      have hTpos : (0 : ℝ) < T p (j + i) := by exact_mod_cast T_pos hp
      set y := x (j + i) - round (x (j + i)) with hy
      have hyabs : |y| < 1 / (2 * (T p (j + i) : ℝ)) := hsmall
      have hTy : |(T p (j + i) : ℝ) * y| < 1 / 2 := by
        rw [abs_mul, abs_of_pos hTpos]
        have := mul_lt_mul_of_pos_left hyabs hTpos
        have e2 : (T p (j + i) : ℝ) * (1 / (2 * (T p (j + i) : ℝ))) = 1 / 2 := by field_simp
        linarith
      have hnext : nd (x (j + i + 1)) = (T p (j + i) : ℝ) * nd (x (j + i)) := by
        have h1 : x (j + i + 1) = (T p (j + i) : ℝ) * y
            + (((T p (j + i) : ℤ) * round (x (j + i)) : ℤ) : ℝ) := by
          rw [hstep (j + i) (by omega), hy]
          push_cast
          ring
        rw [h1, nd_add_int, nd_eq_abs hTy, abs_mul, abs_of_pos hTpos]
        rfl
      have hQ : (Q p (j + i + 1) : ℝ) = (Q p (j + i) : ℝ) * (T p (j + i) : ℝ) := by
        obtain ⟨n, hn⟩ : ∃ n, j + i = n + 1 := ⟨j + i - 1, by omega⟩
        rw [hn, show n + 1 + 1 = n + 2 from rfl, Q_step]
        push_cast
        ring
      rw [← add_assoc, hnext, hQ, mul_assoc, ih hi']
      ring
  have hndj : 1 / (q : ℝ) ≤ nd (x j) := by
    apply nd_ge_inv hq
    intro hdvd
    have hco : Nat.Coprime q (Q p j) := Nat.Coprime.pow_right _ hcop.symm
    exact hh (hco.dvd_of_dvd_mul_right hdvd)
  have hlast : j + (g - 1) ∈ Ico j (j + g) := by
    rw [mem_Ico]
    omega
  have hsmall := hc _ hlast
  have hg1 := hgrow (g - 1) (by omega)
  set l := j + (g - 1) with hl
  have hQj : (0 : ℝ) < Q p j := by exact_mod_cast Q_pos hp
  have hQl : (0 : ℝ) < Q p l := by exact_mod_cast Q_pos hp
  have hTl : (0 : ℝ) < T p l := by exact_mod_cast T_pos hp
  have h1 : (Q p l : ℝ) * (1 / q) < 1 / (2 * (T p l : ℝ)) * Q p j := by
    calc (Q p l : ℝ) * (1 / q) ≤ (Q p l : ℝ) * nd (x j) := mul_le_mul_of_nonneg_left hndj hQl.le
      _ = nd (x l) * (Q p j : ℝ) := hg1.symm
      _ < 1 / (2 * (T p l : ℝ)) * Q p j := mul_lt_mul_of_pos_right hsmall hQj
  have h2 : 2 * ((Q p l : ℝ) * T p l) < q * Q p j := by
    have h3 := mul_lt_mul_of_pos_right h1 (mul_pos hqr (mul_pos two_pos hTl))
    have e1 : (Q p l : ℝ) * (1 / q) * ((q : ℝ) * (2 * T p l)) = 2 * ((Q p l : ℝ) * T p l) := by
      field_simp
    have e2 : 1 / (2 * (T p l : ℝ)) * Q p j * ((q : ℝ) * (2 * T p l)) = q * Q p j := by
      field_simp
    rwa [e1, e2] at h3
  have h4 : 2 * (Q p l * T p l) < q * Q p j := by exact_mod_cast h2
  have hQT : Q p l * T p l = Q p j * p ^ (g * (2 * j + g - 2)) := by
    obtain ⟨a, ha⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, g = b + 1 := ⟨g - 1, by omega⟩
    have hln : l = (a + b) + 1 := by omega
    rw [hln, Q_mul_T, ha, Q_succ, ← pow_add]
    congr 1
    have : 2 * (a + 1) + g - 2 = 2 * a + b + 1 := by omega
    rw [this, hb]
    ring
  rw [hQT] at h4
  have h5 : Q p j * (2 * p ^ (g * (2 * j + g - 2))) < Q p j * q := by
    calc Q p j * (2 * p ^ (g * (2 * j + g - 2)))
        = 2 * (Q p j * p ^ (g * (2 * j + g - 2))) := by ring
      _ < q * Q p j := h4
      _ = Q p j * q := by ring
  have h6 := Nat.lt_of_mul_lt_mul_left h5
  omega

/-! ### The product approximation of the ball -/

lemma mem_H_lt {θ : ℕ → ℝ} {r : ℝ} {p j y t : ℕ} (h : t ∈ H θ r p j y) : t < T p j :=
  mem_range.mp (mem_filter.mp h).1

lemma dist_ball_step (θ : ℕ → ℝ) (r : ℝ) (p n : ℕ) (hp : 0 < p) (hr : r < 1 / 2)
    (hne : (ball θ r p n).Nonempty) (hT : 1 < r * (T p (n + 1) : ℝ)) :
    dist (ball θ r p (n + 1))
        ((ball θ r p n ×ˢ J θ r p (n + 1)).image (fun yt => yt.1 + Q p (n + 1) * yt.2))
      ≤ 4 / (2 * r * (T p (n + 1) : ℝ) - 2)
    ∧ (ball θ r p (n + 1)).Nonempty ∧ (J θ r p (n + 1)).Nonempty := by
  set A := ball θ r p n with hA
  set Tn := T p (n + 1) with hTn
  set Qn := Q p (n + 1) with hQn
  have hTpos : 0 < Tn := T_pos hp
  have hQpos : 0 < Qn := Q_pos hp
  set S := (A ×ˢ range Tn).filter (fun yt => yt.2 ∈ H θ r p (n + 1) yt.1) with hS
  set S' := A ×ˢ J θ r p (n + 1) with hS'
  have hAlt : ∀ y ∈ A, y < Qn := ball_lt hp n
  have hinj : Set.InjOn (fun yt : ℕ × ℕ => yt.1 + Qn * yt.2) (A ×ˢ range Tn : Finset (ℕ × ℕ)) :=
    injOn_digit hQpos _ _ hAlt
  have hSsub : S ⊆ A ×ˢ range Tn := filter_subset _ _
  have hS'sub : S' ⊆ A ×ˢ range Tn :=
    product_subset_product_right (filter_subset _ _)
  have hball : ball θ r p (n + 1) = S.image (fun yt => yt.1 + Qn * yt.2) := rfl
  have hlow : ∀ s : ℝ, 2 * r * (Tn : ℝ) - 1 ≤ ((Win Tn r (θ (n + 1)) s).card : ℝ) :=
    fun s => (card_Win_bounds hTpos hr hT).1
  have hm : (0 : ℝ) < 2 * r * (Tn : ℝ) - 1 := by nlinarith
  have hAcard : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hJne : (J θ r p (n + 1)).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < ((J θ r p (n + 1)).card : ℝ) := lt_of_lt_of_le hm (hlow 0)
    exact_mod_cast this
  have hfib : ∀ y ∈ A, (S.filter (fun yt => yt.1 = y)) = ({y} ×ˢ H θ r p (n + 1) y) := by
    intro y hy
    ext ⟨a, t⟩
    simp only [hS, mem_filter, mem_product, mem_singleton, mem_range]
    constructor
    · rintro ⟨⟨_, ht⟩, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨⟨⟨hy, mem_H_lt ht⟩, ht⟩, rfl⟩
  have hScard : S.card = ∑ y ∈ A, (H θ r p (n + 1) y).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
      (fun yt hyt => (mem_product.mp (hSsub hyt)).1)]
    refine sum_congr rfl (fun y hy => ?_)
    rw [hfib y hy, card_product, card_singleton, one_mul]
  have hSlow : (A.card : ℝ) * (2 * r * (Tn : ℝ) - 1) ≤ (S.card : ℝ) := by
    rw [hScard]
    push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun y _ => hlow _)
  have hS'low : (A.card : ℝ) * (2 * r * (Tn : ℝ) - 1) ≤ (S'.card : ℝ) := by
    rw [hS', card_product]
    push_cast
    exact mul_le_mul_of_nonneg_left (hlow 0) hAcard.le
  have hshift : ∀ y ∈ A, 0 ≤ (y : ℝ) / Qn ∧ (y : ℝ) / Qn < 1 := by
    intro y hy
    have hQr : (0 : ℝ) < Qn := by exact_mod_cast hQpos
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hQr]
    exact_mod_cast hAlt y hy
  have hd1 : (S \ S').card ≤ A.card := by
    have : (S \ S').card ≤ ∑ y ∈ A, 1 := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
        (fun yt hyt => (mem_product.mp (hSsub (mem_sdiff.mp hyt).1)).1)]
      refine sum_le_sum (fun y hy => ?_)
      have hsub : (S \ S').filter (fun yt => yt.1 = y)
          ⊆ {y} ×ˢ (H θ r p (n + 1) y \ J θ r p (n + 1)) := by
        rintro ⟨a, t⟩ h
        rw [mem_filter, mem_sdiff] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        simp only at h3
        subst h3
        rw [hS, mem_filter, mem_product] at h1
        rw [mem_product, mem_singleton, mem_sdiff]
        refine ⟨rfl, h1.2, fun hJ => h2 ?_⟩
        rw [hS', mem_product]
        exact ⟨h1.1.1, hJ⟩
      refine le_trans (card_le_card hsub) ?_
      rw [card_product, card_singleton, one_mul]
      exact (card_Win_sdiff hTpos (hshift y hy).1 (hshift y hy).2).1
    simpa using this
  have hd2 : (S' \ S).card ≤ A.card := by
    have : (S' \ S).card ≤ ∑ y ∈ A, 1 := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
        (fun yt hyt => (mem_product.mp (hS'sub (mem_sdiff.mp hyt).1)).1)]
      refine sum_le_sum (fun y hy => ?_)
      have hsub : (S' \ S).filter (fun yt => yt.1 = y)
          ⊆ {y} ×ˢ (J θ r p (n + 1) \ H θ r p (n + 1) y) := by
        rintro ⟨a, t⟩ h
        rw [mem_filter, mem_sdiff] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        simp only at h3
        subst h3
        rw [hS', mem_product] at h1
        rw [mem_product, mem_singleton, mem_sdiff]
        refine ⟨rfl, h1.2, fun hH => h2 ?_⟩
        rw [hS, mem_filter, mem_product, mem_range]
        exact ⟨⟨h1.1, J_lt h1.2⟩, hH⟩
      refine le_trans (card_le_card hsub) ?_
      rw [card_product, card_singleton, one_mul]
      exact (card_Win_sdiff hTpos (hshift y hy).1 (hshift y hy).2).2
    simpa using this
  have hmA : (0 : ℝ) < (A.card : ℝ) * (2 * r * (Tn : ℝ) - 1) := mul_pos hAcard hm
  have hSne : S.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le hmA hSlow
    exact_mod_cast this
  have hS'ne : S'.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < (S'.card : ℝ) := lt_of_lt_of_le hmA hS'low
    exact_mod_cast this
  refine ⟨?_, hball ▸ hSne.image _, hJne⟩
  have hinjS : Set.InjOn (fun yt : ℕ × ℕ => yt.1 + Qn * yt.2) (S : Set (ℕ × ℕ)) :=
    hinj.mono (coe_subset.mpr hSsub)
  have hinjS' : Set.InjOn (fun yt : ℕ × ℕ => yt.1 + Qn * yt.2) (S' : Set (ℕ × ℕ)) :=
    hinj.mono (coe_subset.mpr hS'sub)
  have himg : ∀ B C : Finset (ℕ × ℕ), (B.image (fun yt => yt.1 + Qn * yt.2)
      \ C.image (fun yt => yt.1 + Qn * yt.2)).card ≤ (B \ C).card := by
    intro B C
    refine le_trans (card_le_card ?_) (card_image_le (f := fun yt : ℕ × ℕ => yt.1 + Qn * yt.2))
    intro x hx
    rw [mem_sdiff, mem_image] at hx
    obtain ⟨⟨a, ha, rfl⟩, hnot⟩ := hx
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨ha, fun hC => hnot (mem_image_of_mem _ hC)⟩)
  have hmain := dist_le_sdiff (hSne.image (fun yt => yt.1 + Qn * yt.2))
    (hS'ne.image (fun yt => yt.1 + Qn * yt.2))
    ((A.card : ℝ) * (2 * r * (Tn : ℝ) - 1)) hmA
    (by rw [card_image_of_injOn hinjS]; exact hSlow)
    (by rw [card_image_of_injOn hinjS']; exact hS'low)
    (A.card : ℝ) (by exact_mod_cast le_trans (himg _ _) hd1)
    (by exact_mod_cast le_trans (himg _ _) hd2)
  rw [hball]
  refine le_trans hmain ?_
  have h1 : 2 * (A.card : ℝ) / ((A.card : ℝ) * (2 * r * (Tn : ℝ) - 1))
      = 2 / (2 * r * (Tn : ℝ) - 1) := by
    field_simp
  rw [h1]
  have h2 : (0 : ℝ) < 2 * r * (Tn : ℝ) - 2 := by nlinarith
  exact div_le_div₀ (by norm_num) (by norm_num) h2 (by linarith)

lemma dist_ball_ext (θ : ℕ → ℝ) (r : ℝ) (p m : ℕ) (hp : 0 < p) (hr : r < 1 / 2)
    (hne : (ball θ r p m).Nonempty) (i : ℕ)
    (hT : ∀ j ∈ Ioc m (m + i), 1 < r * (T p j : ℝ)) :
    dist (ball θ r p (m + i)) (ext θ r p (ball θ r p m) m i)
        ≤ ∑ j ∈ Ioc m (m + i), 4 / (2 * r * (T p j : ℝ) - 2)
      ∧ (ball θ r p (m + i)).Nonempty ∧ ∀ j ∈ Ioc m (m + i), (J θ r p j).Nonempty := by
  induction i with
  | zero =>
    refine ⟨?_, by simpa using hne, by simp⟩
    simp [ext, dist]
  | succ i ih =>
    have hsub : ∀ j ∈ Ioc m (m + i), 1 < r * (T p j : ℝ) := fun j hj => hT j (by
      rw [mem_Ioc] at hj ⊢
      omega)
    obtain ⟨hd, hbne, hJ⟩ := ih hsub
    have hTn : 1 < r * (T p (m + i + 1) : ℝ) := hT _ (by
      rw [mem_Ioc]
      omega)
    obtain ⟨hstep, hbne', hJne⟩ := dist_ball_step θ r p (m + i) hp hr hbne hTn
    have e1 : m + (i + 1) = (m + i) + 1 := by omega
    refine ⟨?_, e1 ▸ hbne', ?_⟩
    · rw [e1, sum_Ioc_succ_top (by omega : m ≤ m + i)]
      refine le_trans (dist_triangle _
        ((ball θ r p (m + i) ×ˢ J θ r p (m + i + 1)).image
          (fun yt => yt.1 + Q p (m + i + 1) * yt.2)) _) ?_
      rw [ext, dist_image_digit (Q_pos hp) _ _ _ (ball_lt hp (m + i))
        (ext_lt (ball_lt hp m) i) hJne]
      rw [add_comm]
      exact add_le_add hd hstep
    · intro j hj
      rw [mem_Ioc] at hj
      rcases eq_or_lt_of_le hj.2 with h | h
      · rw [h, e1]
        exact hJne
      · exact hJ j (by
          rw [mem_Ioc]
          omega)

/-! ### The top blocks -/

lemma count_class (q M c : ℕ) (_hq : 0 < q) :
    ((range M).filter (fun w => w % q = c)).card ≤ M / q + 1 := by
  have hmap : ∀ w ∈ (range M).filter (fun w => w % q = c), w / q ∈ range (M / q + 1) := by
    intro w hw
    rw [mem_filter, mem_range] at hw
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hw.1.le)
  have hinj : Set.InjOn (fun w => w / q) ((range M).filter (fun w => w % q = c) : Set ℕ) := by
    intro a ha b hb hab
    rw [coe_filter] at ha hb
    simp only at hab
    have h1 := Nat.mod_add_div a q
    have h2 := Nat.mod_add_div b q
    rw [ha.2, hab] at h1
    rw [hb.2] at h2
    omega
  have := card_le_card_of_injOn (fun w => w / q) hmap hinj
  simpa using this

lemma ext_zero_multiple (θ : ℕ → ℝ) (r : ℝ) (p n : ℕ) (_hp : 0 < p) (i : ℕ) :
    ∀ x ∈ ext θ r p {0} n i, Q p (n + 1) ∣ x := by
  induction i with
  | zero => simp [ext]
  | succ i ih =>
    intro x hx
    rw [ext, mem_image] at hx
    obtain ⟨⟨y, t⟩, hyt, rfl⟩ := hx
    rw [mem_product] at hyt
    have h1 : Q p (n + 1) ∣ Q p (n + i + 1) := by
      rw [Q_succ, Q_succ]
      exact pow_dvd_pow p (Nat.pow_le_pow_left (by omega) 2)
    exact dvd_add (ih y hyt.1) (h1.mul_right t)

lemma sum_hat_top (θ : ℕ → ℝ) (r : ℝ) (p n k q : ℕ) [NeZero q] (hp : 0 < p)
    (hcop : Nat.Coprime p q) (hne : (ext θ r p {0} n k).Nonempty) :
    ∑ h ∈ range q, ‖hat (ext θ r p {0} n k) q h‖ ^ 2
      ≤ ((∏ j ∈ Ioc n (n + k), (T p j : ℝ)) + q) / (ext θ r p {0} n k).card := by
  set S := ext θ r p {0} n k with hS
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hScard : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  set M := ∏ j ∈ Ioc n (n + k), T p j with hM
  have hQM : Q p (n + k + 1) = Q p (n + 1) * M := by
    have : ∀ i, Q p (n + i + 1) = Q p (n + 1) * ∏ j ∈ Ioc n (n + i), T p j := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have e1 : n + (i + 1) = (n + i) + 1 := by omega
        rw [e1, prod_Ioc_succ_top (by omega : n ≤ n + i), ← mul_assoc, ← ih]
        exact Q_step p (n + i)
    exact this k
  have hb0 : ∀ x ∈ ({0} : Finset ℕ), x < Q p (n + 1) := by
    intro x hx
    rw [mem_singleton] at hx
    rw [hx]
    exact Q_pos hp
  have hSlt : ∀ x ∈ S, x < Q p (n + k + 1) := ext_lt hb0 k
  have hdvd : ∀ x ∈ S, Q p (n + 1) ∣ x := ext_zero_multiple θ r p n hp k
  have hcount : ∀ a : ZMod q, (S.filter (fun x : ℕ => (x : ZMod q) = a)).card ≤ M / q + 1 := by
    intro a
    rcases (S.filter (fun x : ℕ => (x : ZMod q) = a)).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · rw [h]
      simp
    rw [mem_filter] at hx0
    set Qn := Q p (n + 1) with hQn
    have hQpos : 0 < Qn := Q_pos hp
    have hco : Nat.Coprime q Qn := Nat.Coprime.pow_right _ hcop.symm
    have hmap : ∀ x ∈ S.filter (fun x : ℕ => (x : ZMod q) = a),
        x / Qn ∈ (range M).filter (fun w => w % q = (x0 / Qn) % q) := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_filter, mem_range]
      constructor
      · rw [Nat.div_lt_iff_lt_mul hQpos, mul_comm]
        rw [← hQM]
        exact hSlt x hx.1
      · have h1 : x ≡ x0 [MOD q] := by
          rw [← ZMod.natCast_eq_natCast_iff, hx.2, hx0.2]
        have h2 : Qn * (x / Qn) ≡ Qn * (x0 / Qn) [MOD q] := by
          rw [Nat.mul_div_cancel' (hdvd x hx.1), Nat.mul_div_cancel' (hdvd x0 hx0.1)]
          exact h1
        exact Nat.ModEq.cancel_left_of_coprime hco h2
    have hinj : Set.InjOn (fun x => x / Qn) (S.filter (fun x : ℕ => (x : ZMod q) = a) : Set ℕ) := by
      intro x hx y hy hxy
      rw [coe_filter] at hx hy
      simp only at hxy
      rw [← Nat.mul_div_cancel' (hdvd x hx.1), ← Nat.mul_div_cancel' (hdvd y hy.1), hxy]
    exact le_trans (card_le_card_of_injOn (fun x => x / Qn) hmap hinj) (count_class q M _ hq)
  have hP := parseval q (fun a => prR S q a)
  rw [sum_congr rfl (fun h _ => by rw [sum_prR_e S q h])] at hP
  rw [hP]
  have hsum_pr : ∑ a : ZMod q, prR S q a = 1 := by
    unfold prR
    rw [← sum_div, div_eq_one_iff_eq hScard.ne']
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod q))
      (s := S) (t := univ) (fun _ _ => mem_univ _)).symm
  set B : ℝ := ((M / q + 1 : ℕ) : ℝ) / S.card with hB
  have hle : ∀ a : ZMod q, prR S q a ^ 2 ≤ B * prR S q a := by
    intro a
    have h0 : 0 ≤ prR S q a := by
      unfold prR
      positivity
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ h0
    unfold prR
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount a) hScard.le
  have h1 : ∑ a : ZMod q, prR S q a ^ 2 ≤ B := by
    refine le_trans (sum_le_sum (fun a _ => hle a)) ?_
    rw [← mul_sum, hsum_pr, mul_one]
  have h2 : (q : ℝ) * B ≤ ((∏ j ∈ Ioc n (n + k), (T p j : ℝ)) + q) / S.card := by
    rw [hB, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hScard.le
    have h3 : q * (M / q + 1) ≤ M + q := by
      have := Nat.mul_div_le M q
      rw [mul_add, mul_one]
      omega
    have h4 : (q : ℝ) * ((M / q + 1 : ℕ) : ℝ) ≤ (M : ℝ) + q := by exact_mod_cast h3
    have h5 : (M : ℝ) = ∏ j ∈ Ioc n (n + k), (T p j : ℝ) := by
      rw [hM]
      push_cast
      rfl
    rwa [h5] at h4
  exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)) h2

/-! ### The theorem -/

lemma prod_blocks_le (f : ℕ → ℝ) (ρ : ℝ) (m g G : ℕ) (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1)
    (hρ : 0 ≤ ρ) (hg : ∀ i < G, ∃ l ∈ Ico (m + i * g + 1) (m + i * g + 1 + g), f l ≤ ρ) :
    ∏ j ∈ Ioc m (m + G * g), f j ≤ ρ ^ G := by
  induction G with
  | zero => simp
  | succ G ih =>
    have h1 := ih (fun i hi => hg i (by omega))
    have e1 : m + (G + 1) * g = m + G * g + g := by ring
    rw [e1, ← prod_Ioc_consecutive f (by omega : m ≤ m + G * g) (by omega : m + G * g ≤ m + G * g + g),
      pow_succ]
    refine mul_le_mul h1 ?_ (prod_nonneg (fun j _ => hf0 j)) (pow_nonneg hρ _)
    obtain ⟨l, hl, hlρ⟩ := hg G (by omega)
    have hlmem : l ∈ Ioc (m + G * g) (m + G * g + g) := by
      rw [mem_Ico] at hl
      rw [mem_Ioc]
      omega
    rw [← mul_prod_erase _ f hlmem]
    have : ∏ j ∈ (Ioc (m + G * g) (m + G * g + g)).erase l, f j ≤ 1 :=
      prod_le_one₀ (fun j _ => hf0 j) (fun j _ => hf1 j)
    calc f l * ∏ j ∈ (Ioc (m + G * g) (m + G * g + g)).erase l, f j ≤ ρ * 1 :=
          mul_le_mul hlρ this (prod_nonneg (fun j _ => hf0 j)) hρ
      _ = ρ := mul_one _

/-- **All blocks at once.**  If one block has factor at most `ρ` away from resonance, then the
residues of the ball are within `β + ρ^G sqrt((Π+q)/L)` of uniform. -/
theorem allBlocks (θ : ℕ → ℝ) (r : ℝ) (p q m k g N : ℕ) [NeZero q] (hp : 0 < p) (hr : r < 1 / 2)
    (hcop : Nat.Coprime p q) (hg : 1 ≤ g) (hN : m + k ≤ N)
    (hbase : (ball θ r p m).Nonempty)
    (hT : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ))
    (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ j ∈ Ioc m N, ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x → ‖mean (J θ r p j) x‖ ≤ ρ)
    (hsize : q ≤ 2 * p ^ (g * (2 * m + g))) :
    E (ball θ r p N) q ≤ (∑ j ∈ Ioc m N, 4 / (2 * r * (T p j : ℝ) - 2))
      + ρ ^ ((N - k - m) / g)
        * Real.sqrt (((∏ j ∈ Ioc (N - k) N, (T p j : ℝ)) + q)
            / ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ)) := by
  set G := (N - k - m) / g with hG
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmi : m + (N - m) = N := by omega
  obtain ⟨hd, hballne, hJ⟩ := dist_ball_ext θ r p m hp hr hbase (N - m) (by rwa [hmi])
  rw [hmi] at hd hballne hJ
  set X := ext θ r p (ball θ r p m) m (N - m) with hX
  have hXne : X.Nonempty := ext_nonempty hbase _ (by rwa [hmi])
  have hJtop : ∀ j ∈ Ioc (N - k) (N - k + k), (J θ r p j).Nonempty := by
    intro j hj
    rw [mem_Ioc] at hj
    exact hJ j (by
      rw [mem_Ioc]
      omega)
  set S := ext θ r p {0} (N - k) k with hS
  have hSne : S.Nonempty := ext_nonempty (singleton_nonempty 0) _ hJtop
  have hkk : N - k + k = N := by omega
  have hb0 : ∀ x ∈ ({0} : Finset ℕ), x < Q p (N - k + 1) := by
    intro x hx
    rw [mem_singleton] at hx
    rw [hx]
    exact Q_pos hp
  have hhatS : ∀ h, hat S q h = ∏ j ∈ Ioc (N - k) N, fac θ r p q h j := by
    intro h
    rw [hS, hat_ext hp hb0, hkk]
    have : hat ({0} : Finset ℕ) q h = 1 := by
      simp [hat, mean, e_zero]
    rw [this, one_mul]
  have hScard : (S.card : ℝ) = ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ) := by
    rw [hS, card_ext hp hb0, hkk, card_singleton, one_mul]
    push_cast
    rfl
  have hfreq : ∀ h ∈ Ioo 0 q, ‖hat X q h‖ ≤ ρ ^ G * ‖hat S q h‖ := by
    intro h hh
    rw [mem_Ioo] at hh
    have hqh : ¬ q ∣ h := fun hd' => by
      have := Nat.le_of_dvd hh.1 hd'
      omega
    have hXhat : hat X q h = hat (ball θ r p m) q h * ∏ j ∈ Ioc m N, fac θ r p q h j := by
      rw [hX, hat_ext hp (ball_lt hp m), hmi]
    have hsplit : ∏ j ∈ Ioc m N, fac θ r p q h j
        = (∏ j ∈ Ioc m (N - k), fac θ r p q h j) * ∏ j ∈ Ioc (N - k) N, fac θ r p q h j :=
      (prod_Ioc_consecutive _ (by omega) (by omega)).symm
    rw [hXhat, hsplit, norm_mul, norm_mul, ← hhatS]
    have hmid : ‖∏ j ∈ Ioc m (N - k), fac θ r p q h j‖ ≤ ρ ^ G := by
      rw [norm_prod]
      have hGg : m + G * g ≤ N - k := by
        have := Nat.div_mul_le_self (N - k - m) g
        rw [← hG] at this
        omega
      rw [← prod_Ioc_consecutive _ (by omega : m ≤ m + G * g) hGg]
      have h1 : ∏ j ∈ Ioc m (m + G * g), ‖fac θ r p q h j‖ ≤ ρ ^ G := by
        refine prod_blocks_le _ ρ m g G (fun j => norm_nonneg _)
          (fun j => norm_mean_le_one _ _) hρ0 (fun i hi => ?_)
        have hsize' : q ≤ 2 * p ^ (g * (2 * (m + i * g + 1) + g - 2)) := by
          refine le_trans hsize (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp
            (Nat.mul_le_mul_left g ?_)))
          omega
        obtain ⟨l, hl, hnd⟩ := exists_resonance_free p q h (m + i * g + 1) g hp hq hcop hqh
          (by omega) hg hsize'
        refine ⟨l, hl, ?_⟩
        have hlmem : l ∈ Ioc m N := by
          rw [mem_Ico] at hl
          rw [mem_Ioc]
          have h2 : i * g + g ≤ G * g := by
            have := Nat.mul_le_mul_right g (Nat.succ_le_of_lt hi)
            rwa [Nat.succ_mul] at this
          omega
        exact hρ l hlmem _ hnd
      have h2 : ∏ j ∈ Ioc (m + G * g) (N - k), ‖fac θ r p q h j‖ ≤ 1 :=
        prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => norm_mean_le_one _ _)
      calc _ ≤ ρ ^ G * 1 := mul_le_mul h1 h2 (prod_nonneg (fun j _ => norm_nonneg _))
            (pow_nonneg hρ0 _)
        _ = ρ ^ G := mul_one _
    have hbase1 : ‖hat (ball θ r p m) q h‖ ≤ 1 := norm_mean_le_one _ _
    calc ‖hat (ball θ r p m) q h‖ * (‖∏ j ∈ Ioc m (N - k), fac θ r p q h j‖ * ‖hat S q h‖)
        ≤ 1 * (ρ ^ G * ‖hat S q h‖) :=
          mul_le_mul hbase1 (mul_le_mul_of_nonneg_right hmid (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = ρ ^ G * ‖hat S q h‖ := one_mul _
  set V : ℝ := ((∏ j ∈ Ioc (N - k) N, (T p j : ℝ)) + q)
    / ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ) with hV
  have hsumS : ∑ h ∈ range q, ‖hat S q h‖ ^ 2 ≤ V := by
    have := sum_hat_top θ r p (N - k) k q hp hcop hSne
    rw [hkk, ← hS, hScard] at this
    exact this
  have hV0 : 0 ≤ V := le_trans (sum_nonneg (fun h _ => sq_nonneg _)) hsumS
  have hEsq : E X q ^ 2 ≤ (ρ ^ G) ^ 2 * V := by
    refine le_trans (E_sq_le X hXne q) ?_
    have h1 : ∑ h ∈ Ioo 0 q, ‖hat X q h‖ ^ 2 ≤ ∑ h ∈ Ioo 0 q, (ρ ^ G) ^ 2 * ‖hat S q h‖ ^ 2 := by
      refine sum_le_sum (fun h hh => ?_)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfreq h hh) 2
    refine le_trans h1 ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsumS) (sq_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (mem_Ioo.mp hx).2)
      (fun _ _ _ => sq_nonneg _)
  have hEX : E X q ≤ ρ ^ G * Real.sqrt V := by
    have h0 : 0 ≤ E X q := sum_nonneg (fun _ _ => abs_nonneg _)
    have h1 : E X q = Real.sqrt (E X q ^ 2) := (Real.sqrt_sq h0).symm
    rw [h1]
    refine le_trans (Real.sqrt_le_sqrt hEsq) ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hρ0 _)]
  calc E (ball θ r p N) q ≤ E X q + dist (ball θ r p N) X := E_le_E_add_dist _ _ q
    _ ≤ ρ ^ G * Real.sqrt V + ∑ j ∈ Ioc m N, 4 / (2 * r * (T p j : ℝ) - 2) := add_le_add hEX hd
    _ = _ := add_comm _ _

/-! ### The two choices of targets -/

/-- targets all equal to `0`: `0` lies in every ball -/
lemma zero_mem_ball (r : ℝ) (p : ℕ) (hp : 0 < p) (hr : 0 < r) (n : ℕ) :
    0 ∈ ball (fun _ => 0) r p n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball, mem_image]
    refine ⟨(0, 0), ?_, by simp⟩
    rw [mem_filter, mem_product, mem_range]
    refine ⟨⟨ih, T_pos hp⟩, ?_⟩
    rw [H, Win, mem_filter, mem_range]
    refine ⟨T_pos hp, ?_⟩
    have : nd (0 : ℝ) = 0 := by simp [nd]
    simpa [this] using hr

lemma factor_zero (r : ℝ) (p j : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hT : 1 < r * (T p j : ℝ)) (x : ℝ) (hx : 1 / (2 * (T p j : ℝ)) ≤ nd x) :
    ‖mean (J (fun _ => 0) r p j) x‖ ≤ (1 + cos (π * r / 4)) / 2 := by
  set Tj := T p j with hTj
  have hTpos : 0 < Tj := T_pos hp
  have hTr : (0 : ℝ) < Tj := by exact_mod_cast hTpos
  set L := ⌈r * (Tj : ℝ)⌉₊ with hL
  have hLge : r * (Tj : ℝ) ≤ L := Nat.le_ceil _
  have hL2 : 2 ≤ L := by
    have : (1 : ℝ) < L := lt_of_lt_of_le hT hLge
    have : 1 < L := by exact_mod_cast this
    omega
  have hsub : Ico 0 (0 + L) ⊆ J (fun _ => 0) r p j := by
    intro t ht
    rw [mem_Ico, zero_add] at ht
    have htr : (t : ℝ) < r * Tj := Nat.lt_ceil.mp ht.2
    have htT : t < Tj := by
      have : (t : ℝ) < Tj := lt_of_lt_of_le htr (by nlinarith)
      exact_mod_cast this
    rw [J, ← hTj, Win, mem_filter, mem_range]
    refine ⟨htT, ?_⟩
    refine lt_of_le_of_lt (nd_le _ 0) ?_
    simp only [add_zero, sub_zero, Int.cast_zero]
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ hTr]
    exact htr
  have hcard : (J (fun _ => 0) r p j).card ≤ 2 * L := by
    rw [J, ← hTj, card_Win hTpos hr]
    have hsubI : Ints Tj r 0 0 ⊆ Ioo (-(L : ℤ)) (L : ℤ) := by
      intro k hk
      rw [mem_Ints] at hk
      simp only [zero_sub, zero_add, sub_zero] at hk
      rw [mem_Ioo]
      have h1 : -(L : ℝ) < k := by nlinarith [hk.1]
      have h2 : (k : ℝ) < L := by nlinarith [hk.2]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    refine le_trans (card_le_card hsubI) ?_
    rw [Int.card_Ioo]
    omega
  have hLx : r / 2 ≤ (L : ℝ) * nd x := by
    have h1 : r * Tj * (1 / (2 * (Tj : ℝ))) = r / 2 := by field_simp
    rw [← h1]
    exact mul_le_mul hLge hx (by positivity) (Nat.cast_nonneg _)
  have := block_factor _ 0 L hsub hcard hL2 x (r / 2) (by positivity) (by linarith) hLx
  have e1 : π * (r / 2) / 2 = π * r / 4 := by ring
  rwa [e1] at this

lemma factor_targets (θ : ℕ → ℝ) (r : ℝ) (p j : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hT : 2 ≤ r * (T p j : ℝ)) (x : ℝ) (hx : 1 / (2 * (T p j : ℝ)) ≤ nd x) :
    ‖mean (J θ r p j) x‖ ≤ (1 + cos (π * r / 8)) / 2 := by
  set Tj := T p j with hTj
  have hTpos : 0 < Tj := T_pos hp
  have hTr : (0 : ℝ) < Tj := by exact_mod_cast hTpos
  obtain ⟨a, L, hsub, hcard⟩ := exists_run (r := r) (θ := θ j) (s := 0) hTpos hr
  have hlow := (card_Win_bounds (θ := θ j) (s := 0) hTpos hr (by linarith)).1
  have h2L : ((Win Tj r (θ j) 0).card : ℝ) ≤ 2 * L := by exact_mod_cast hcard
  have hLr : 2 * r * (Tj : ℝ) - 1 ≤ 2 * L := le_trans hlow h2L
  have hL2 : 2 ≤ L := by
    have : (3 : ℝ) ≤ 2 * L := by nlinarith
    have : 3 ≤ 2 * L := by exact_mod_cast this
    omega
  have hLx : r / 4 ≤ (L : ℝ) * nd x := by
    have hL' : 3 / 4 * (r * Tj) ≤ (L : ℝ) := by nlinarith
    have h1 : r / 4 ≤ 3 / 4 * (r * Tj) * (1 / (2 * (Tj : ℝ))) := by
      have : 3 / 4 * (r * Tj) * (1 / (2 * (Tj : ℝ))) = 3 * r / 8 := by
        field_simp
        ring
      rw [this]
      linarith
    exact le_trans h1 (mul_le_mul hL' hx (by positivity) (Nat.cast_nonneg _))
  have := block_factor _ a L hsub hcard hL2 x (r / 4) (by positivity) (by linarith) hLx
  have e1 : π * (r / 4) / 2 = π * r / 8 := by ring
  rw [e1] at this
  simpa [J, ← hTj] using this

lemma T_mono {p i j : ℕ} (hp : 0 < p) (h : i ≤ j) : T p i ≤ T p j :=
  Nat.pow_le_pow_right hp (by omega)

lemma mul_T_mono {r : ℝ} {p i j : ℕ} (hr : 0 ≤ r) (hp : 0 < p) (h : i ≤ j) :
    r * (T p i : ℝ) ≤ r * (T p j : ℝ) :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast T_mono hp h) hr

/-- With `1 < 2 r p` the ball is nonempty at every depth, whatever the targets. -/
theorem ball_nonempty (θ : ℕ → ℝ) (r : ℝ) (p : ℕ) (hp : 0 < p) (hr : r < 1 / 2)
    (h : 1 < 2 * r * p) (n : ℕ) : (ball θ r p n).Nonempty := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hr0 : 0 < r := by
    by_contra hc
    push Not at hc
    have : 2 * r * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hpr.le
    linarith
  induction n with
  | zero => exact singleton_nonempty 0
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    have hTpos : 0 < T p (n + 1) := T_pos hp
    have hpT : (p : ℝ) ≤ T p (n + 1) := by
      have : p ≤ T p (n + 1) := Nat.le_self_pow (by omega) p
      exact_mod_cast this
    have hlen : (1 : ℝ) < 2 * r * T p (n + 1) :=
      lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hpT (by linarith))
    have hH : (H θ r p (n + 1) y).Nonempty := by
      rw [H, ← card_pos, card_Win hTpos hr, card_pos]
      set s := (y : ℝ) / Q p (n + 1)
      refine ⟨⌊(T p (n + 1) : ℝ) * (θ (n + 1) - r) - s⌋ + 1, mem_Ints.mpr ⟨?_, ?_⟩⟩
      · push_cast
        exact Int.lt_floor_add_one _
      · push_cast
        have := Int.floor_le ((T p (n + 1) : ℝ) * (θ (n + 1) - r) - s)
        nlinarith
    obtain ⟨t, ht⟩ := hH
    refine ⟨y + Q p (n + 1) * t, ?_⟩
    rw [ball, mem_image]
    exact ⟨(y, t), mem_filter.mpr ⟨mem_product.mpr ⟨hy, mem_range.mpr (mem_H_lt ht)⟩, ht⟩, rfl⟩

/-- **Targets `0`** (the ball of one base), with `ρ = (1 + cos(π r / 4)) / 2`. -/
theorem allBlocks_zero (r : ℝ) (p q m k g N : ℕ) [NeZero q] (hp : 0 < p) (hr0 : 0 < r)
    (hr : r < 1 / 2) (hcop : Nat.Coprime p q) (hg : 1 ≤ g) (hN : m + k ≤ N)
    (hT : 1 < r * (T p (m + 1) : ℝ)) (hsize : q ≤ 2 * p ^ (g * (2 * m + g))) :
    E (ball (fun _ => 0) r p N) q ≤ (∑ j ∈ Ioc m N, 4 / (2 * r * (T p j : ℝ) - 2))
      + ((1 + cos (π * r / 4)) / 2) ^ ((N - k - m) / g)
        * Real.sqrt (((∏ j ∈ Ioc (N - k) N, (T p j : ℝ)) + q)
            / ∏ j ∈ Ioc (N - k) N, ((J (fun _ => 0) r p j).card : ℝ)) := by
  have hρ0 : (0 : ℝ) ≤ (1 + cos (π * r / 4)) / 2 := by
    have := neg_one_le_cos (π * r / 4)
    linarith
  have hT' : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ) := fun j hj =>
    lt_of_lt_of_le hT (mul_T_mono hr0.le hp (by rw [mem_Ioc] at hj; omega))
  exact allBlocks (fun _ => 0) r p q m k g N hp hr hcop hg hN
    ⟨0, zero_mem_ball r p hp hr0 m⟩ hT' _ hρ0
    (fun j hj x hx => factor_zero r p j hp hr0 hr (hT' j hj) x hx) hsize

/-- **Arbitrary targets**, `1 < 2 r p`, with `ρ = (1 + cos(π r / 8)) / 2`. -/
theorem allBlocks_targets (θ : ℕ → ℝ) (r : ℝ) (p q m k g N : ℕ) [NeZero q] (hp : 0 < p)
    (hr : r < 1 / 2) (hrp : 1 < 2 * r * p) (hcop : Nat.Coprime p q) (hg : 1 ≤ g) (hN : m + k ≤ N)
    (hT : 2 ≤ r * (T p (m + 1) : ℝ)) (hsize : q ≤ 2 * p ^ (g * (2 * m + g))) :
    E (ball θ r p N) q ≤ (∑ j ∈ Ioc m N, 4 / (2 * r * (T p j : ℝ) - 2))
      + ((1 + cos (π * r / 8)) / 2) ^ ((N - k - m) / g)
        * Real.sqrt (((∏ j ∈ Ioc (N - k) N, (T p j : ℝ)) + q)
            / ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ)) := by
  have hρ0 : (0 : ℝ) ≤ (1 + cos (π * r / 8)) / 2 := by
    have := neg_one_le_cos (π * r / 8)
    linarith
  have hr0 : 0 < r := by
    by_contra hc
    push Not at hc
    have : 2 * r * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg p)
    linarith
  have hT' : ∀ j ∈ Ioc m N, 2 ≤ r * (T p j : ℝ) := fun j hj =>
    le_trans hT (mul_T_mono hr0.le hp (by rw [mem_Ioc] at hj; omega))
  exact allBlocks θ r p q m k g N hp hr hcop hg hN (ball_nonempty θ r p hp hr hrp m)
    (fun j hj => lt_of_lt_of_le one_lt_two (hT' j hj)) _ hρ0
    (fun j hj x hx => factor_targets θ r p j hp hr0 hr (hT' j hj) x hx) hsize

/-- The ball is the set of the integers which satisfy all the conditions. -/
theorem mem_ball_iff (θ : ℕ → ℝ) (r : ℝ) (p : ℕ) (hp : 0 < p) (n x : ℕ) :
    x ∈ ball θ r p n ↔ x < p ^ (n ^ 2) ∧ ∀ j ∈ Icc 1 n, nd ((x : ℝ) / (p : ℝ) ^ (j ^ 2) - θ j) < r := by
  have hdigit : ∀ n y t : ℕ, nd ((((y + Q p (n + 1) * t : ℕ)) : ℝ) / (p : ℝ) ^ ((n + 1) ^ 2) - θ (n + 1))
      = nd (((t : ℝ) + (y : ℝ) / Q p (n + 1)) / (T p (n + 1)) - θ (n + 1)) := by
    intro n y t
    have hQ : (Q p (n + 1) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < Q p (n + 1) := by exact_mod_cast Q_pos hp
      exact this.ne'
    have hT : (T p (n + 1) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < T p (n + 1) := by exact_mod_cast T_pos hp
      exact this.ne'
    have hQT : (p : ℝ) ^ ((n + 1) ^ 2) = (Q p (n + 1) : ℝ) * (T p (n + 1)) := by
      exact_mod_cast (Q_mul_T p n).symm
    rw [hQT]
    congr 2
    push_cast
    field_simp
    ring
  have hlow : ∀ (n y t j : ℕ), j ∈ Icc 1 n →
      nd ((((y + Q p (n + 1) * t : ℕ)) : ℝ) / (p : ℝ) ^ (j ^ 2) - θ j)
        = nd ((y : ℝ) / (p : ℝ) ^ (j ^ 2) - θ j) := by
    intro n y t j hj
    rw [mem_Icc] at hj
    have hpj : (p : ℝ) ^ (j ^ 2) ≠ 0 := pow_ne_zero _ (by
      have : (0 : ℝ) < p := by exact_mod_cast hp
      exact this.ne')
    have hdvd : Q p (n + 1) = p ^ (j ^ 2) * p ^ (n ^ 2 - j ^ 2) := by
      rw [Q_succ, ← pow_add]
      congr 1
      have := Nat.pow_le_pow_left hj.2 2
      omega
    have : (((y + Q p (n + 1) * t : ℕ)) : ℝ) / (p : ℝ) ^ (j ^ 2) - θ j
        = ((y : ℝ) / (p : ℝ) ^ (j ^ 2) - θ j) + (((p ^ (n ^ 2 - j ^ 2) * t : ℕ) : ℤ) : ℝ) := by
      rw [hdvd]
      push_cast
      field_simp
      ring
    rw [this, nd_add_int]
  induction n generalizing x with
  | zero =>
    simp [ball]
  | succ n ih =>
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · have := ball_lt (θ := θ) (r := r) hp (n + 1) x hx
        rwa [Q_succ] at this
      rw [ball, mem_image] at hx
      obtain ⟨⟨y, t⟩, hyt, rfl⟩ := hx
      rw [mem_filter, mem_product, mem_range] at hyt
      obtain ⟨⟨hy, ht⟩, hH⟩ := hyt
      intro j hj
      rw [mem_Icc] at hj
      rcases eq_or_lt_of_le hj.2 with h | h
      · rw [h, hdigit]
        exact (mem_filter.mp hH).2
      · have hj' : j ∈ Icc 1 n := mem_Icc.mpr ⟨hj.1, by omega⟩
        rw [hlow n y t j hj']
        exact ((ih y).mp hy).2 j hj'
    · rintro ⟨hlt, hall⟩
      set y := x % Q p (n + 1) with hy
      set t := x / Q p (n + 1) with ht
      have hxyt : x = y + Q p (n + 1) * t := (Nat.mod_add_div x (Q p (n + 1))).symm
      have hylt : y < p ^ (n ^ 2) := by
        rw [← Q_succ]
        exact Nat.mod_lt _ (Q_pos hp)
      have htlt : t < T p (n + 1) := by
        rw [ht, Nat.div_lt_iff_lt_mul (Q_pos hp), mul_comm, Q_mul_T]
        exact hlt
      have hymem : y ∈ ball θ r p n := by
        refine (ih y).mpr ⟨hylt, fun j hj => ?_⟩
        have hj' : j ∈ Icc 1 (n + 1) := by
          rw [mem_Icc] at hj ⊢
          omega
        have := hall j hj'
        rw [hxyt, hlow n y t j hj] at this
        exact this
      rw [ball, mem_image]
      refine ⟨(y, t), ?_, hxyt.symm⟩
      rw [mem_filter, mem_product, mem_range]
      refine ⟨⟨hymem, htlt⟩, ?_⟩
      rw [H, Win, mem_filter, mem_range]
      refine ⟨htlt, ?_⟩
      have := hall (n + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [hxyt, hdigit] at this
      exact this

end ThreePrimesAllBlocksM54
