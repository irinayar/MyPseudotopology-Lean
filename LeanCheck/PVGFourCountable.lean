import Mathlib
import LeanCheck.PVGKronecker
import LeanCheck.PVGFourReflexive

/-!
# Characters that are small near zero, for finitely many coefficients (Lean check)

Let `b₀, …, b_d` be real numbers that are linearly independent over `ℚ` and `s n > 0` a monotone sequence with
`s n / s (n+1) → 0`. Every homomorphism `g : ℝ → ℝ/ℤ` that is at most `1/8` on

  `Ω(η) = {y : |y| ≤ η and ‖bᵢ y sₙ‖ ≤ η for all i, n}`

is `y ↦ t y + Σᵢ Σⱼ σᵢⱼ · lim_{Wᵢⱼ} (bᵢ y sₙ)` modulo `1`, with ultrafilters `Wᵢⱼ` and with `t` and the integers `σᵢⱼ`
bounded in terms of `η`, `b` and `s` only.

* `kronecker_bounded`: Kronecker's theorem with a bounded time, derived from `PVG.Beta.kronecker_density`;
* `approximation`: every target sequence is approximated from some index on by `bᵢ y sₙ`, with `y` small;
* `small_character`: a homomorphism `ℝ → ℝ/ℤ` that is at most `1/4` near `0` is `y ↦ t y`;
* `characters`: the statement above.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires mathematical review.
-/

namespace PVGFour
namespace Countable

open Filter Topology
open PVGFour.Reflexive

variable {d : ℕ}

/-! ## Kronecker's theorem with a bounded time -/

lemma kronecker_one (b : Fin (d + 1) → ℝ) (hb : LinearIndependent ℚ b)
    (v : Fin (d + 1) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, ∀ i, ‖((b i * u - v i : ℝ) : T)‖ < ε := by
  have h0 : b 0 ≠ 0 := hb.ne_zero 0
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℝ, β = fun j => b j.succ / b 0 := ⟨_, rfl⟩
  have hcons : (Fin.cons (1 : ℝ) β : Fin (d + 1) → ℝ) = fun i => (b 0)⁻¹ * b i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h0]
    · simp only [Fin.cons_succ, hβ]
      rw [div_eq_inv_mul]
  have hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) β : Fin (d + 1) → ℝ) := by
    rw [hcons]
    have := hb.map' (LinearMap.mulLeft ℚ ((b 0)⁻¹)) (by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      exact mul_left_cancel₀ (inv_ne_zero h0) (by simpa using hxy))
    exact this
  obtain ⟨k, hk⟩ := PVG.Beta.kronecker_density d β hli (fun j => v j.succ - β j * v 0) ε hε
  refine ⟨(v 0 + k) / b 0, fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · have : b 0 * ((v 0 + k) / b 0) - v 0 = ((k : ℤ) : ℝ) := by
      field_simp
      ring
    rw [this, coe_int, norm_zero]
    exact hε
  · have : b j.succ * ((v 0 + k) / b 0) - v j.succ
        = (k : ℝ) * β j - (v j.succ - β j * v 0) := by
      rw [hβ]
      field_simp
      ring
    rw [this]
    exact hk j

lemma kronecker_bounded (b : Fin (d + 1) → ℝ) (hb : LinearIndependent ℚ b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v : Fin (d + 1) → T, ∃ u : ℝ, |u| ≤ L ∧
      ∀ i, ‖((b i * u : ℝ) : T) - v i‖ < ε := by
  let U : ℝ → Set (Fin (d + 1) → T) := fun u => {v | ∀ i, ‖((b i * u : ℝ) : T) - v i‖ < ε}
  have hopen : ∀ u, IsOpen (U u) := by
    intro u
    have : U u = ⋂ i, {v : Fin (d + 1) → T | ‖((b i * u : ℝ) : T) - v i‖ < ε} := by
      ext v
      simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (by fun_prop) continuous_const
  have hcover : (Set.univ : Set (Fin (d + 1) → T)) ⊆ ⋃ u, U u := by
    intro v _
    choose w hw using fun i => (exists_rep (v i))
    obtain ⟨u, hu⟩ := kronecker_one b hb w ε hε
    refine Set.mem_iUnion.2 ⟨u, fun i => ?_⟩
    have := hu i
    rwa [AddCircle.coe_sub, (hw i).2] at this
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨∑ u ∈ F, |u|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v => ?_⟩
  obtain ⟨u, huF, hu⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ v))
  exact ⟨u, Finset.single_le_sum (f := fun u : ℝ => |u|) (fun _ _ => abs_nonneg _) huF, hu⟩

/-! ## The sequence -/

section Sequence

variable {s : ℕ → ℝ}

lemma recip_le (hpos : ∀ n, 0 < s n) {N : ℕ} (h : ∀ n, N ≤ n → s n / s (n + 1) ≤ 1 / 2)
    (a k : ℕ) (ha : N ≤ a) : 1 / s (a + k) ≤ (1 / 2) ^ k * (1 / s a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := h (a + k) (by omega)
    rw [div_le_iff₀ (hpos _)] at h1
    have h2 : 1 / s (a + k + 1) ≤ (1 / 2) * (1 / s (a + k)) := by
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (hpos _) (mul_pos two_pos (hpos _))]
      linarith
    calc 1 / s (a + (k + 1)) = 1 / s (a + k + 1) := by rw [Nat.add_assoc]
      _ ≤ (1 / 2) * (1 / s (a + k)) := h2
      _ ≤ (1 / 2) * ((1 / 2) ^ k * (1 / s a)) := by
          exact mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2) ^ (k + 1) * (1 / s a) := by rw [pow_succ]; ring

/-- A series whose terms are at most `L / s (a+k)` converges and is at most `2 L / s a`. -/
lemma series_bound (hpos : ∀ n, 0 < s n) {N : ℕ} (h : ∀ n, N ≤ n → s n / s (n + 1) ≤ 1 / 2)
    (a : ℕ) (ha : N ≤ a) (L : ℝ) (hL : 0 ≤ L) (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ L / s (a + k)) :
    Summable f ∧ |∑' k, f k| ≤ 2 * L / s a := by
  have hg : Summable (fun k : ℕ => (L / s a) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  have hle : ∀ k, ‖f k‖ ≤ (L / s a) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [Real.norm_eq_abs]
    refine (hf k).trans ?_
    have := mul_le_mul_of_nonneg_left (recip_le hpos h a k ha) hL
    calc L / s (a + k) = L * (1 / s (a + k)) := by ring
      _ ≤ L * ((1 / 2) ^ k * (1 / s a)) := this
      _ = (L / s a) * (1 / 2 : ℝ) ^ k := by ring
  have hsum : Summable f := Summable.of_norm_bounded hg hle
  refine ⟨hsum, ?_⟩
  have h1 := tsum_of_norm_bounded hg.hasSum hle
  rw [tsum_mul_left, tsum_geometric_two] at h1
  rw [← Real.norm_eq_abs]
  calc ‖∑' k, f k‖ ≤ (L / s a) * 2 := h1
    _ = 2 * L / s a := by ring

/-- Approximation: from some index `N` on, every target sequence is approximated by
`bᵢ y sₙ`, with `y` small and `bᵢ y sₙ` small for `n < N`. -/
lemma approximation (b : Fin (d + 1) → ℝ) (hb : LinearIndependent ℚ b)
    (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ v : Fin (d + 1) → ℕ → T, ∃ y : ℝ, |y| ≤ ε ∧
      (∀ i n, n < N → ‖((b i * y * s n : ℝ) : T)‖ ≤ ε) ∧
      (∀ i n, N ≤ n → ‖((b i * y * s n : ℝ) : T) - v i n‖ ≤ ε) := by
  obtain ⟨L, hL, hK⟩ := kronecker_bounded b hb (ε / 2) (by linarith)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ i, |b i| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBi : ∀ i, |b i| ≤ B := fun i => by
    rw [hBdef]
    exact Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hden : 0 < 4 * B * L + 1 := by
    have : 0 ≤ B * L := mul_nonneg hB0 hL
    linarith
  obtain ⟨n0, hn0⟩ := eventually_atTop.1
    (hq.eventually_le_const (lt_min (by norm_num : (0:ℝ) < 1 / 2) (div_pos hε hden)))
  have hhalf : ∀ n, n0 ≤ n → s n / s (n + 1) ≤ 1 / 2 := fun n hn => (hn0 n hn).trans (min_le_left _ _)
  -- the sequence tends to infinity
  have hsinf : ∀ R : ℝ, ∃ m, ∀ n, m ≤ n → R ≤ s n := by
    intro R
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / s n0) (by norm_num : (1:ℝ) < 2)
    refine ⟨n0 + k, fun n hn => ?_⟩
    have h1 := recip_le hpos hhalf n0 k le_rfl
    have h2 : (2:ℝ) ^ k * s n0 ≤ s (n0 + k) := by
      rw [div_pow, one_pow, div_mul_div_comm, one_mul,
        div_le_div_iff₀ (hpos _) (mul_pos (pow_pos two_pos _) (hpos _))] at h1
      linarith
    have h3 : R < 2 ^ k * s n0 := by
      rwa [div_lt_iff₀ (hpos _)] at hk
    exact h3.le.trans (h2.trans (hmono hn))
  obtain ⟨m, hm⟩ := hsinf (2 * L / ε)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max (n0 + 1) m := ⟨_, rfl⟩
  have hN1 : n0 + 1 ≤ N := by rw [hNdef]; exact le_max_left _ _
  have hNm : m ≤ N := by rw [hNdef]; exact le_max_right _ _
  have hq4 : ∀ n, n0 ≤ n → 2 * B * L * (s n / s (n + 1)) ≤ ε / 2 := by
    intro n hn
    have h1 := (hn0 n hn).trans (min_le_right _ _)
    have h2 : (4 * B * L + 1) * (s n / s (n + 1)) ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hden).1 h1
    have h3 : 0 ≤ s n / s (n + 1) := (div_pos (hpos _) (hpos _)).le
    nlinarith
  have hsmallN : 2 * L / s N ≤ ε := by
    have h1 := hm N hNm
    rw [div_le_iff₀ (hpos _)]
    rw [div_le_iff₀ hε] at h1
    linarith
  refine ⟨N, fun v => ?_⟩
  choose pick hpick1 hpick2 using hK
  -- partial sums
  let P : ℕ → ℝ := fun n => Nat.rec (motive := fun _ => ℝ) 0
    (fun m Pm => Pm + if N ≤ m then
      pick (fun i => v i m - ((b i * Pm * s m : ℝ) : T)) / s m else 0) n
  let t : ℕ → ℝ := fun m => if N ≤ m then
      pick (fun i => v i m - ((b i * P m * s m : ℝ) : T)) / s m else 0
  have hPs : ∀ m, P (m + 1) = P m + t m := fun m => rfl
  have hPsum : ∀ n, P n = ∑ m ∈ Finset.range n, t m := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih, hPs]
  have htlow : ∀ m, m < N → t m = 0 := fun m hm => by
    simp only [t]
    rw [if_neg (by omega)]
  have htb : ∀ m, |t m| ≤ L / s m := by
    intro m
    simp only [t]
    split_ifs
    · rw [abs_div, abs_of_pos (hpos m)]
      exact (div_le_div_iff_of_pos_right (hpos m)).2 (hpick1 _)
    · rw [abs_zero]
      exact div_nonneg hL (hpos m).le
  have hhalfN : ∀ n, n0 ≤ n → s n / s (n + 1) ≤ 1 / 2 := hhalf
  have htail : ∀ a, n0 ≤ a → Summable (fun k => t (a + k)) ∧ |∑' k, t (a + k)| ≤ 2 * L / s a :=
    fun a ha => series_bound hpos hhalfN a ha L hL _ (fun k => htb (a + k))
  have hsum : Summable t := by
    have := (htail n0 le_rfl).1
    have h2 : Summable (fun k => t (k + n0)) := by simpa [Nat.add_comm] using this
    exact (summable_nat_add_iff n0).1 h2
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ∑' m, t m := ⟨_, rfl⟩
  have hsplit : ∀ n, y = P n + ∑' k, t (n + k) := by
    intro n
    have h := hsum.sum_add_tsum_nat_add n
    rw [← hPsum n] at h
    rw [hy, ← h]
    congr 1
    exact tsum_congr fun k => by rw [Nat.add_comm]
  have hPN : P N = 0 := by
    rw [hPsum]
    exact Finset.sum_eq_zero fun m hm => htlow m (Finset.mem_range.1 hm)
  have hyN : |y| ≤ 2 * L / s N := by
    rw [hsplit N, hPN, zero_add]
    exact (htail N (by omega)).2
  have hscale : ∀ (i : Fin (d + 1)) (n a : ℕ), n0 ≤ a →
      |b i * (∑' k, t (a + k)) * s n| ≤ B * (2 * L / s a) * s n := by
    intro i n a ha
    rw [abs_mul, abs_mul, abs_of_pos (hpos n)]
    refine mul_le_mul_of_nonneg_right ?_ (hpos n).le
    exact mul_le_mul (hBi i) (htail a ha).2 (abs_nonneg _) hB0
  refine ⟨y, hyN.trans hsmallN, fun i n hn => ?_, fun i n hn => ?_⟩
  · refine (norm_coe_le _).trans ?_
    have h1 : y = ∑' k, t (N + k) := by rw [hsplit N, hPN, zero_add]
    rw [h1]
    refine (hscale i n N (by omega)).trans ?_
    obtain ⟨N', hN'⟩ : ∃ N' : ℕ, N = N' + 1 := ⟨N - 1, by omega⟩
    have h2 : s n ≤ s N' := hmono (by omega)
    have h3 := hq4 N' (by omega)
    rw [← hN'] at h3
    have h4 : B * (2 * L / s N) * s n ≤ B * (2 * L / s N) * s N' := by
      refine mul_le_mul_of_nonneg_left h2 (mul_nonneg hB0 ?_)
      exact div_nonneg (by linarith) (hpos _).le
    have h5 : B * (2 * L / s N) * s N' = 2 * B * L * (s N' / s N) := by ring
    linarith
  · have hn0n : n0 ≤ n := by omega
    have hyn : y = P n + t n + ∑' k, t (n + 1 + k) := by
      rw [← hPs]
      exact hsplit (n + 1)
    have htn : t n = pick (fun i => v i n - ((b i * P n * s n : ℝ) : T)) / s n := by
      simp only [t]
      rw [if_pos hn]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = pick (fun i => v i n - ((b i * P n * s n : ℝ) : T)) := ⟨_, rfl⟩
    have hmain : b i * y * s n
        = b i * P n * s n + b i * u + b i * (∑' k, t (n + 1 + k)) * s n := by
      have : s n ≠ 0 := (hpos n).ne'
      rw [hyn, htn, ← hu]
      field_simp
    have hK2 := hpick2 (fun i => v i n - ((b i * P n * s n : ℝ) : T)) i
    rw [← hu] at hK2
    have hrest : ‖((b i * (∑' k, t (n + 1 + k)) * s n : ℝ) : T)‖ ≤ ε / 2 := by
      refine (norm_coe_le _).trans ((hscale i n (n + 1) (by omega)).trans ?_)
      have h5 : B * (2 * L / s (n + 1)) * s n = 2 * B * L * (s n / s (n + 1)) := by ring
      rw [h5]
      exact hq4 n hn0n
    have hdecomp : ((b i * y * s n : ℝ) : T) - v i n
        = (((b i * u : ℝ) : T) - (v i n - ((b i * P n * s n : ℝ) : T)))
          + ((b i * (∑' k, t (n + 1 + k)) * s n : ℝ) : T) := by
      rw [hmain, AddCircle.coe_add, AddCircle.coe_add]
      abel
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    linarith

end Sequence

/-! ## Characters of the line that are small near zero -/

lemma small_character (g : ℝ →+ T) (δ : ℝ) (hδ : 0 < δ) (h : ∀ y, |y| ≤ δ → ‖g y‖ ≤ 1 / 4) :
    ∃ t : ℝ, |t| ≤ 1 / (4 * δ) ∧ ∀ y, g y = ((t * y : ℝ) : T) := by
  have hmult : ∀ N : ℕ, 1 ≤ N → ∀ y, |y| ≤ δ / N → ‖g y‖ ≤ 1 / (4 * N) := by
    intro N hN y hy
    refine norm_le_of_multiples _ N hN fun j hj hjN => ?_
    rw [← map_nsmul]
    refine h _ ?_
    rw [nsmul_eq_mul, abs_mul, Nat.abs_cast]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
    calc (j : ℝ) * |y| ≤ N * (δ / N) := mul_le_mul hjN' hy (abs_nonneg _) hNpos.le
      _ = δ := by field_simp
  obtain ⟨c, hc, hcg⟩ := exists_rep (g δ)
  have hc4 : |c| ≤ 1 / 4 := by
    rw [← norm_rep hc, hcg]
    exact h δ (by rw [abs_of_pos hδ])
  refine ⟨c / δ, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hδ, div_le_div_iff₀ hδ (by linarith)]
    nlinarith
  have hcont : Continuous g := by
    refine continuous_of_continuousAt_zero g ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro e he
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    have hpos : (0 : ℝ) < δ / ((n + 1 : ℕ) : ℝ) := div_pos hδ (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with y hy
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hy
    have h1 := hmult (n + 1) (by omega) y hy.le
    have h2 : (1 : ℝ) / (4 * ((n + 1 : ℕ) : ℝ)) ≤ 1 / ((n : ℝ) + 1) := by
      push_cast
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
    linarith
  have hdiv : ∀ N : ℕ, 1 ≤ N → g (δ / N) = ((c / δ * (δ / N) : ℝ) : T) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨e, he, heg⟩ := exists_rep (g (δ / N))
    have heN : |e| ≤ 1 / (4 * N) := by
      rw [← norm_rep he, heg]
      exact hmult N hN _ (by rw [abs_of_pos (div_pos hδ hNpos)])
    have hNe : (((N : ℝ) * e - c : ℝ) : T) = 0 := by
      rw [AddCircle.coe_sub, hcg, ← nsmul_eq_mul, AddCircle.coe_nsmul, heg, ← map_nsmul,
        nsmul_eq_mul]
      have : (N : ℝ) * (δ / N) = δ := by field_simp
      rw [this, sub_self]
    have habs : |(N : ℝ) * e - c| < 1 := by
      have h1 : |(N : ℝ) * e| ≤ 1 / 4 := by
        rw [abs_mul, Nat.abs_cast]
        calc (N : ℝ) * |e| ≤ N * (1 / (4 * N)) := mul_le_mul_of_nonneg_left heN hNpos.le
          _ = 1 / 4 := by field_simp
      refine lt_of_le_of_lt (abs_sub _ _) ?_
      linarith
    have h0 := eq_zero_of_coe hNe habs
    have : c / δ * (δ / N) = e := by
      field_simp
      linarith
    rw [this, heg]
  have hgrid : ∀ (N : ℕ), 1 ≤ N → ∀ m : ℤ,
      g ((m : ℝ) * (δ / N)) = ((c / δ * ((m : ℝ) * (δ / N)) : ℝ) : T) := by
    intro N hN m
    rw [← zsmul_eq_mul, map_zsmul, hdiv N hN, ← AddCircle.coe_zsmul]
    congr 1
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring
  intro y
  have hclosed : IsClosed {z : ℝ | g z = ((c / δ * z : ℝ) : T)} :=
    isClosed_eq hcont ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_id))
  have happ : Tendsto (fun N : ℕ => (⌊y * ((N + 1 : ℕ) : ℝ) / δ⌋ : ℝ) * (δ / ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun N : ℕ => δ * (1 / ((N : ℝ) + 1)))
      (fun N => ?_) ?_
    · have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h1 := Int.floor_le (y * ((N + 1 : ℕ) : ℝ) / δ)
      have h2 := Int.lt_floor_add_one (y * ((N + 1 : ℕ) : ℝ) / δ)
      have hstep : (0 : ℝ) < δ / ((N + 1 : ℕ) : ℝ) := div_pos hδ hNpos
      have hy : y * ((N + 1 : ℕ) : ℝ) / δ * (δ / ((N + 1 : ℕ) : ℝ)) = y := by field_simp
      have h3 := mul_le_mul_of_nonneg_right h1 hstep.le
      have h4 := mul_lt_mul_of_pos_right h2 hstep
      rw [hy] at h3 h4
      rw [add_mul, one_mul] at h4
      rw [Real.norm_eq_abs, abs_le]
      have h5 : δ * (1 / ((N : ℝ) + 1)) = δ / ((N + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h5]
      constructor <;> linarith
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  exact hclosed.mem_of_tendsto happ (Eventually.of_forall fun N => hgrid (N + 1) (by omega) _)

/-! ## The characters -/

theorem characters (b : Fin (d + 1) → ℝ) (hb : LinearIndependent ℚ b) (s : ℕ → ℝ)
    (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ M : ℝ, ∀ g : ℝ →+ T,
      (∀ y : ℝ, |y| ≤ η → (∀ i n, ‖((b i * y * s n : ℝ) : T)‖ ≤ η) → ‖g y‖ ≤ 1 / 8) →
      ∃ (t : ℝ) (J : Fin (d + 1) → ℕ) (W : (i : Fin (d + 1)) → Fin (J i) → Ultrafilter ℕ)
        (σ : (i : Fin (d + 1)) → Fin (J i) → ℤ),
        |t| ≤ M ∧ (∑ i, ∑ j, |(σ i j : ℝ)|) ≤ M ∧
        ∀ y : ℝ, g y = ((t * y : ℝ) : T)
          + ∑ i, ∑ j, σ i j • limUnder (W i j : Filter ℕ)
              (fun n => ((b i * y * s n : ℝ) : T)) := by
  obtain ⟨ε, hε3⟩ : ∃ ε : ℝ, ε = η / 3 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε3]; positivity
  obtain ⟨N, happrox⟩ := approximation b hb hpos hmono hq ε hε
  choose Y hY1 hY2 hY3 using happrox
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ i, |b i| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBi : ∀ i, |b i| ≤ B := fun i => by
    rw [hBdef]
    exact Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (1 + B * s N) := ⟨_, rfl⟩
  have hden : 0 < 1 + B * s N := by
    have : 0 ≤ B * s N := mul_nonneg hB0 (hpos N).le
    linarith
  have hδ : 0 < δ := by rw [hδdef]; exact div_pos hε hden
  have hδε : δ ≤ ε := by
    rw [hδdef, div_le_iff₀ hden]
    have : 0 ≤ ε * (B * s N) := mul_nonneg hε.le (mul_nonneg hB0 (hpos N).le)
    nlinarith
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / (2 * ε))
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℕ, K1 = K + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K1 := by omega
  have hK1ρ : 1 / (K1 : ℝ) ≤ 2 * ε := by
    have hKpos : (0 : ℝ) < K1 := by exact_mod_cast hK1
    rw [div_le_iff₀ hKpos]
    have h1 : 1 / (2 * ε) ≤ (K1 : ℝ) := hK.trans (by rw [hK1def]; push_cast; linarith)
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  refine ⟨max (1 / (4 * δ)) (((d + 1 : ℕ) : ℝ) * (2 * (K1 : ℝ))), fun g hg => ?_⟩
  -- the defect of the choice of points
  obtain ⟨z, hz⟩ : ∃ z : (Fin (d + 1) → ℕ → T) → (Fin (d + 1) → ℕ → T) → ℝ,
      z = fun a c => Y (a + c) - Y a - Y c := ⟨_, rfl⟩
  have hzsmall : ∀ a c, ‖g (z a c)‖ ≤ 1 / 8 := by
    intro a c
    have hz' : z a c = Y (a + c) - Y a - Y c := by rw [hz]
    have habs : |z a c| ≤ η := by
      rw [hz']
      have h1 := hY1 (a + c)
      have h2 := hY1 a
      have h3 := hY1 c
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
      linarith
    refine hg _ habs fun i n => ?_
    have hsplit : ((b i * z a c * s n : ℝ) : T)
        = ((b i * Y (a + c) * s n : ℝ) : T) - ((b i * Y a * s n : ℝ) : T)
          - ((b i * Y c * s n : ℝ) : T) := by
      rw [hz', ← AddCircle.coe_sub, ← AddCircle.coe_sub]
      congr 1
      ring
    rcases lt_or_ge n N with hn | hn
    · rw [hsplit]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
      have h1 := hY2 (a + c) i n hn
      have h2 := hY2 a i n hn
      have h3 := hY2 c i n hn
      linarith
    · have h4 : ((b i * z a c * s n : ℝ) : T)
          = (((b i * Y (a + c) * s n : ℝ) : T) - (a + c) i n)
            - (((b i * Y a * s n : ℝ) : T) - a i n)
            - (((b i * Y c * s n : ℝ) : T) - c i n) := by
        rw [hsplit]
        simp only [Pi.add_apply]
        abel
      rw [h4]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
      have h1 := hY3 (a + c) i n hn
      have h2 := hY3 a i n hn
      have h3 := hY3 c i n hn
      linarith
  choose rep hrep1 hrep2 using exists_rep
  obtain ⟨C, hC⟩ : ∃ C : (Fin (d + 1) → ℕ → T) → (Fin (d + 1) → ℕ → T) → ℝ,
      C = fun a c => rep (g (z a c)) := ⟨_, rfl⟩
  have hCg : ∀ a c, ((C a c : ℝ) : T) = g (z a c) := fun a c => by rw [hC]; exact hrep2 _
  have hCb : ∀ a c, |C a c| ≤ 1 / 8 := fun a c => by
    have h1 : |C a c| = ‖g (z a c)‖ := by
      rw [← hCg, norm_rep]
      rw [hC]
      exact hrep1 _
    rw [h1]
    exact hzsmall a c
  -- the doubling identity
  have hdouble : ∀ a c, 2 * C a c
      = C (2 • a) (2 • c) + C a a + C c c - C (a + c) (a + c) := by
    intro a c
    have hzid : z a c + z a c
        = z (2 • a) (2 • c) + z a a + z c c - z (a + c) (a + c) := by
      have h1 : 2 • a + 2 • c = (a + c) + (a + c) := by rw [two_nsmul, two_nsmul]; abel
      have h2 : 2 • a = a + a := two_nsmul a
      have h3 : 2 • c = c + c := two_nsmul c
      rw [hz]
      simp only []
      rw [h1, h2, h3]
      ring
    have hmod : ((2 * C a c - (C (2 • a) (2 • c) + C a a + C c c - C (a + c) (a + c)) : ℝ) : T)
        = 0 := by
      have h2C : ((2 * C a c : ℝ) : T) = g (z a c + z a c) := by
        rw [two_mul, AddCircle.coe_add, hCg, map_add]
      rw [AddCircle.coe_sub, h2C, AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_add,
        hCg, hCg, hCg, hCg, hzid, map_sub, map_add, map_add, sub_self]
    have habs : |2 * C a c - (C (2 • a) (2 • c) + C a a + C c c - C (a + c) (a + c))| < 1 := by
      have h1 := abs_le.1 (hCb a c)
      have h2 := abs_le.1 (hCb (2 • a) (2 • c))
      have h3 := abs_le.1 (hCb a a)
      have h4 := abs_le.1 (hCb c c)
      have h5 := abs_le.1 (hCb (a + c) (a + c))
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
    have := eq_zero_of_coe hmod habs
    linarith
  -- the correcting function
  obtain ⟨term, hterm⟩ : ∃ term : (Fin (d + 1) → ℕ → T) → ℕ → ℝ,
      term = fun a n => (1 / 2) ^ n * (1 / 2) * C (2 ^ n • a) (2 ^ n • a) := ⟨_, rfl⟩
  have hterm_le : ∀ a n, ‖term a n‖ ≤ (1 / 16) * (1 / 2 : ℝ) ^ n := by
    intro a n
    rw [hterm, Real.norm_eq_abs]
    have hp : (0 : ℝ) ≤ (1 / 2) ^ n * (1 / 2) := by positivity
    rw [abs_mul, abs_of_nonneg hp]
    have := mul_le_mul_of_nonneg_left (hCb (2 ^ n • a) (2 ^ n • a)) hp
    refine this.trans (le_of_eq ?_)
    ring
  have hgeo : Summable (fun n : ℕ => (1 / 16) * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left _
  have hsum : ∀ a, Summable (term a) := fun a => Summable.of_norm_bounded hgeo (hterm_le a)
  obtain ⟨H, hH⟩ : ∃ H : (Fin (d + 1) → ℕ → T) → ℝ, H = fun a => ∑' n, term a n := ⟨_, rfl⟩
  have hHb : ∀ a, |H a| ≤ 1 / 8 := by
    intro a
    have h1 := tsum_of_norm_bounded hgeo.hasSum (hterm_le a)
    rw [tsum_mul_left, tsum_geometric_two] at h1
    rw [hH]
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (by norm_num)
  have hCH : ∀ a c, C a c = H a + H c - H (a + c) := by
    intro a c
    have hiter : ∀ n : ℕ, C a c = (1 / 2) ^ n * C (2 ^ n • a) (2 ^ n • c)
        + ∑ m ∈ Finset.range n, (term a m + term c m - term (a + c) m) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hdouble (2 ^ n • a) (2 ^ n • c)
        have e1 : 2 • (2 ^ n • a) = 2 ^ (n + 1) • a := by rw [← mul_nsmul', pow_succ']
        have e2 : 2 • (2 ^ n • c) = 2 ^ (n + 1) • c := by rw [← mul_nsmul', pow_succ']
        have e3 : 2 ^ n • a + 2 ^ n • c = 2 ^ n • (a + c) := (nsmul_add a c _).symm
        rw [e1, e2, e3] at h1
        rw [Finset.sum_range_succ]
        have h2 : C (2 ^ n • a) (2 ^ n • c)
            = (1 / 2) * C (2 ^ (n + 1) • a) (2 ^ (n + 1) • c)
              + (1 / 2) * C (2 ^ n • a) (2 ^ n • a) + (1 / 2) * C (2 ^ n • c) (2 ^ n • c)
              - (1 / 2) * C (2 ^ n • (a + c)) (2 ^ n • (a + c)) := by linarith
        rw [h2] at ih
        simp only [hterm] at ih ⊢
        rw [ih, pow_succ]
        ring
    have hlim1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * C (2 ^ n • a) (2 ^ n • c)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 8)) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^n)]
        exact mul_le_mul_of_nonneg_left (hCb _ _) (by positivity)
      · have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (1/2 : ℝ) < 1)).mul_const (1 / 8 : ℝ)
        rw [zero_mul] at h0
        exact h0
    have hlim2 : Tendsto (fun n => ∑ m ∈ Finset.range n, (term a m + term c m - term (a + c) m))
        atTop (𝓝 (H a + H c - H (a + c))) := by
      have h1 := ((hsum a).hasSum.add (hsum c).hasSum).sub (hsum (a + c)).hasSum
      rw [hH]
      exact h1.tendsto_sum_nat
    have hlim := hlim1.add hlim2
    rw [zero_add] at hlim
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hiter) hlim
  -- the homomorphism on the sequences
  obtain ⟨θf, hθf⟩ : ∃ θf : (Fin (d + 1) → ℕ → T) → T,
      θf = fun a => g (Y a) + ((H a : ℝ) : T) := ⟨_, rfl⟩
  have hθadd : ∀ a c, θf (a + c) = θf a + θf c := by
    intro a c
    have h1 : g (z a c) = ((H a : ℝ) : T) + ((H c : ℝ) : T) - ((H (a + c) : ℝ) : T) := by
      rw [← hCg, hCH, AddCircle.coe_sub, AddCircle.coe_add]
    have h2 : g (z a c) = g (Y (a + c)) - g (Y a) - g (Y c) := by
      rw [hz]
      simp only [map_sub]
    have h3 : g (Y (a + c)) = g (z a c) + g (Y a) + g (Y c) := by
      rw [h2]
      abel
    simp only [hθf]
    rw [h3, h1]
    abel
  obtain ⟨θ, hθ⟩ : ∃ θ : (Fin (d + 1) → ℕ → T) →+ T, ∀ a, θ a = θf a :=
    ⟨AddMonoidHom.mk' θf hθadd, fun _ => rfl⟩
  have hθsmall : ∀ a : Fin (d + 1) → ℕ → T, (∀ i n, ‖a i n‖ ≤ 2 * ε) → ‖θ a‖ ≤ 1 / 4 := by
    intro a ha
    have h1 : ‖g (Y a)‖ ≤ 1 / 8 := by
      refine hg _ ((hY1 a).trans (by linarith)) fun i n => ?_
      rcases lt_or_ge n N with hn | hn
      · exact (hY2 a i n hn).trans (by linarith)
      · have h2 := hY3 a i n hn
        have h3 : ((b i * Y a * s n : ℝ) : T) = (((b i * Y a * s n : ℝ) : T) - a i n) + a i n := by
          abel
        rw [h3]
        refine (norm_add_le _ _).trans ?_
        have h4 := ha i n
        linarith
    have h5 : ‖((H a : ℝ) : T)‖ ≤ 1 / 8 := (norm_coe_le _).trans (hHb a)
    rw [hθ]
    simp only [hθf]
    exact (norm_add_le _ _).trans (by linarith)
  -- decomposition of each coordinate into ultrafilter limits
  have hone : ∀ i : Fin (d + 1), ∃ (J : ℕ) (W : Fin J → Ultrafilter ℕ) (σ : Fin J → ℤ),
      (∑ j, |σ j|) ≤ 2 * (K1 : ℤ) ∧
      ∀ x : ℕ → ℝ, Bdd x → θ (Pi.single i (fun n => ((x n : ℝ) : T)))
        = ∑ j, σ j • ((ulim (W j) x : ℝ) : T) := by
    intro i
    obtain ⟨V, hV⟩ : ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop := ⟨Ultrafilter.of atTop,
      Ultrafilter.of_le _⟩
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (ℕ → ℝ) → T, Ψ = fun x =>
        θ (Pi.single i (fun n => ((ulim V (fun k => x (Nat.pair n k)) : ℝ) : T))) := ⟨_, rfl⟩
    have hbdd : ∀ (x : ℕ → ℝ), Bdd x → ∀ n, Bdd (fun k => x (Nat.pair n k)) := by
      intro x ⟨c, hc⟩ n
      exact ⟨c, fun k => hc _⟩
    have hadd : ∀ x x', Bdd x → Bdd x' → Ψ (fun n => x n + x' n) = Ψ x + Ψ x' := by
      intro x x' hx hx'
      simp only [hΨ]
      rw [← map_add, ← Pi.single_add]
      congr 1
      congr 1
      funext n
      rw [ulim_add V (hbdd x hx n) (hbdd x' hx' n), AddCircle.coe_add]
      rfl
    have hint : ∀ p : ℕ → ℤ, Bdd (fun n => (p n : ℝ)) → Ψ (fun n => (p n : ℝ)) = 0 := by
      intro p hp
      simp only [hΨ]
      have h1 : (fun n => ((ulim V (fun k => (p (Nat.pair n k) : ℝ)) : ℝ) : T))
          = (0 : ℕ → T) := by
        funext n
        have hb' := hbdd (fun n => (p n : ℝ)) hp n
        obtain ⟨c, hc⟩ := hb'
        have h2 := tendsto_ulim V hc
        have h3 := ((AddCircle.continuous_mk' (1 : ℝ)).tendsto _).comp h2
        have h4 : Tendsto (fun _ : ℕ => (0 : T)) (V : Filter ℕ)
            (𝓝 ((ulim V (fun k => (p (Nat.pair n k) : ℝ)) : ℝ) : T)) := by
          refine h3.congr fun k => ?_
          exact coe_int _
        exact tendsto_nhds_unique h4 tendsto_const_nhds
      rw [h1, Pi.single_zero, map_zero]
    have hnull : ∀ x, Bdd x → Tendsto x atTop (𝓝 0) → Ψ x = 0 := by
      intro x _ hx0
      simp only [hΨ]
      have h1 : (fun n => ((ulim V (fun k => x (Nat.pair n k)) : ℝ) : T)) = (0 : ℕ → T) := by
        funext n
        have h2 : Tendsto (fun k => x (Nat.pair n k)) (V : Filter ℕ) (𝓝 0) := by
          refine (hx0.comp ?_).mono_left hV
          exact tendsto_atTop_mono (fun k => Nat.right_le_pair n k) tendsto_id
        have h3 : ulim V (fun k => x (Nat.pair n k)) = 0 := h2.limUnder_eq
        rw [h3]
        exact AddCircle.coe_zero 1
      rw [h1, Pi.single_zero, map_zero]
    have hsm : ∀ x : ℕ → ℝ, (∀ n, |x n| ≤ 2 * ε) → ‖Ψ x‖ ≤ 1 / 4 := by
      intro x hx
      simp only [hΨ]
      refine hθsmall _ fun i' n => ?_
      rcases eq_or_ne i' i with h | h
      · rw [h, Pi.single_eq_same]
        exact (norm_coe_le _).trans (abs_ulim_le V fun k => hx _)
      · rw [Pi.single_eq_of_ne h]
        simpa using (by linarith : (0:ℝ) ≤ 2 * ε)
    obtain ⟨J, W, σ, hσ, -, hrepr⟩ :=
      sequence_characters Ψ (2 * ε) (by linarith) hadd hint hnull hsm K1 hK1 hK1ρ
    refine ⟨J, fun j => (W j).map (fun m => (Nat.unpair m).1), σ, hσ, fun x hx => ?_⟩
    have hx' : Bdd (fun m => x (Nat.unpair m).1) := by
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, fun m => hc _⟩
    have h1 := hrepr _ hx'
    have h2 : Ψ (fun m => x (Nat.unpair m).1) = θ (Pi.single i (fun n => ((x n : ℝ) : T))) := by
      simp only [hΨ]
      congr 1
      congr 1
      funext n
      have h3 : ulim V (fun k => x (Nat.unpair (Nat.pair n k)).1) = x n := by
        have : (fun k => x (Nat.unpair (Nat.pair n k)).1) = fun _ => x n := by
          funext k
          rw [Nat.unpair_pair]
        rw [this]
        exact tendsto_const_nhds.limUnder_eq
      rw [h3]
    rw [← h2, h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : ulim (W j) (fun m => x (Nat.unpair m).1)
        = ulim ((W j).map (fun m => (Nat.unpair m).1)) x := by
      obtain ⟨c, hc⟩ := hx
      have h5 := tendsto_ulim ((W j).map (fun m => (Nat.unpair m).1)) hc
      rw [Ultrafilter.coe_map, tendsto_map'_iff] at h5
      exact h5.limUnder_eq
    rw [h4]
  choose J W σ hσ hrepθ using hone
  -- the remaining character of the line
  obtain ⟨vf, hvf⟩ : ∃ vf : ℝ → Fin (d + 1) → ℕ → ℝ,
      vf = fun y i n => if N ≤ n then rep (((b i * y * s n : ℝ) : T)) else 0 := ⟨_, rfl⟩
  have hvT : ∀ y i n, ((vf y i n : ℝ) : T)
      = if N ≤ n then ((b i * y * s n : ℝ) : T) else 0 := by
    intro y i n
    simp only [hvf]
    split_ifs
    · exact hrep2 _
    · exact AddCircle.coe_zero 1
  have hvbdd : ∀ y i, Bdd (vf y i) := by
    intro y i
    refine ⟨1 / 2, fun n => ?_⟩
    simp only [hvf]
    split_ifs
    · exact hrep1 _
    · rw [abs_zero]; norm_num
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Fin (d + 1) → ℕ → T,
      V = fun y i n => ((vf y i n : ℝ) : T) := ⟨_, rfl⟩
  have hVadd : ∀ y y', V (y + y') = V y + V y' := by
    intro y y'
    funext i n
    simp only [hV, Pi.add_apply]
    rw [hvT, hvT, hvT]
    split_ifs
    · rw [← AddCircle.coe_add]
      congr 1
      ring
    · rw [add_zero]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ →+ T, ∀ y, ψ y = g y - θ (V y) := by
    refine ⟨AddMonoidHom.mk' (fun y => g y - θ (V y)) (fun y y' => ?_), fun _ => rfl⟩
    rw [map_add, hVadd, map_add]
    abel
  have hψsmall : ∀ y, |y| ≤ δ → ‖ψ y‖ ≤ 1 / 4 := by
    intro y hy
    have hlow : ∀ i n, n < N → ‖((b i * y * s n : ℝ) : T)‖ ≤ ε := by
      intro i n hn
      refine (norm_coe_le _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (hpos n)]
      have h1 : |b i| * |y| * s n ≤ B * δ * s N :=
        mul_le_mul (mul_le_mul (hBi i) hy (abs_nonneg _) hB0) (hmono hn.le) (hpos n).le
          (mul_nonneg hB0 hδ.le)
      refine h1.trans ?_
      rw [hδdef]
      have h2 : B * (ε / (1 + B * s N)) * s N = ε * (B * s N) / (1 + B * s N) := by ring
      rw [h2, div_le_iff₀ hden]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    have hw : ‖g (Y (V y) - y)‖ ≤ 1 / 8 := by
      have habs : |Y (V y) - y| ≤ η := by
        refine (abs_sub _ _).trans ?_
        have h1 := hY1 (V y)
        linarith
      refine hg _ habs fun i n => ?_
      have hsplit : ((b i * (Y (V y) - y) * s n : ℝ) : T)
          = ((b i * Y (V y) * s n : ℝ) : T) - ((b i * y * s n : ℝ) : T) := by
        rw [← AddCircle.coe_sub]
        congr 1
        ring
      rw [hsplit]
      rcases lt_or_ge n N with hn | hn
      · refine (norm_sub_le _ _).trans ?_
        have h1 := hY2 (V y) i n hn
        have h2 := hlow i n hn
        linarith
      · have h1 := hY3 (V y) i n hn
        have h2 : V y i n = ((b i * y * s n : ℝ) : T) := by
          rw [hV]
          simp only []
          rw [hvT, if_pos hn]
        rw [h2] at h1
        linarith
    have heq : ψ y = -(g (Y (V y) - y)) - ((H (V y) : ℝ) : T) := by
      rw [hψ, hθ, map_sub]
      simp only [hθf]
      abel
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    have h5 : ‖((H (V y) : ℝ) : T)‖ ≤ 1 / 8 := (norm_coe_le _).trans (hHb _)
    linarith
  obtain ⟨t, ht, htψ⟩ := small_character ψ δ hδ hψsmall
  -- assembly
  obtain ⟨σ', hσ'⟩ : ∃ σ' : (i : Fin (d + 1)) → Fin (J i) → ℤ,
      σ' = fun i j => open Classical in if {n | N ≤ n} ∈ W i j then σ i j else 0 := ⟨_, rfl⟩
  refine ⟨t, J, W, σ', ht.trans (le_max_left _ _), ?_, fun y => ?_⟩
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : ∀ i, ∑ j, |(σ' i j : ℝ)| ≤ 2 * (K1 : ℝ) := by
      intro i
      have h2 : ∑ j, |(σ' i j : ℝ)| ≤ ∑ j, |(σ i j : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [hσ']
        split_ifs
        · exact le_rfl
        · simp
      refine h2.trans ?_
      exact_mod_cast hσ i
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have hsplit : θ (V y) = ∑ i, θ (Pi.single i (V y i)) := by
      rw [← map_sum, Finset.univ_sum_single]
    have hcoord : ∀ i, θ (Pi.single i (V y i))
        = ∑ j, σ' i j • limUnder (W i j : Filter ℕ) (fun n => ((b i * y * s n : ℝ) : T)) := by
      intro i
      have h1 : V y i = fun n => ((vf y i n : ℝ) : T) := by rw [hV]
      rw [h1, hrepθ i _ (hvbdd y i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨c, hc⟩ := hvbdd y i
      have h2 := tendsto_ulim (W i j) hc
      have h3 : Tendsto (fun n => ((vf y i n : ℝ) : T)) (W i j : Filter ℕ)
          (𝓝 ((ulim (W i j) (vf y i) : ℝ) : T)) :=
        ((AddCircle.continuous_mk' (1 : ℝ)).tendsto _).comp h2
      simp only [hσ']
      split_ifs with hm
      · have h4 : Tendsto (fun n => ((b i * y * s n : ℝ) : T)) (W i j : Filter ℕ)
            (𝓝 ((ulim (W i j) (vf y i) : ℝ) : T)) := by
          refine h3.congr' ?_
          filter_upwards [hm] with n hn
          rw [hvT, if_pos hn]
        rw [h4.limUnder_eq]
      · have hc' : {n | N ≤ n}ᶜ ∈ W i j := Ultrafilter.compl_mem_iff_notMem.2 hm
        have h5 : Tendsto (fun n => ((vf y i n : ℝ) : T)) (W i j : Filter ℕ) (𝓝 (0 : T)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hc'] with n hn
          rw [hvT, if_neg (show ¬ N ≤ n from hn)]
        rw [tendsto_nhds_unique h3 h5, zsmul_zero, zero_smul]
    have h6 : g y = ψ y + θ (V y) := by
      rw [hψ]
      abel
    rw [h6, htψ, hsplit]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hcoord i

end Countable
end PVGFour
