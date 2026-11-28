import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The full shadow enumeration has D_k = o(k²)

The argument uses every pair (i,n) with n > r_i. It applies to any enumeration
whose D-values are nondecreasing, and to any sequence r; it is independent of
the subsequent choices of square heights m_k. The zero-based k denotes the
paper's k+1. The final limit uses that positive index in the denominator.
-/
open Filter Topology
namespace PVG.Three
namespace EnumerationRate

def gap (r ix nn : ℕ → ℕ) (k : ℕ) : ℕ :=
  nn k ^ 2 - r (ix k) * (r (ix k) + 1)

/-- The full enumeration, allowing any order among equal D-values. -/
structure Full (r ix nn : ℕ → ℕ) : Prop where
  above : ∀ k, r (ix k) < nn k
  surjective : ∀ i n, r i < n → ∃ k, ix k = i ∧ nn k = n
  ordered : Monotone (gap r ix nn)

variable {r ix nn : ℕ → ℕ}

lemma gap_top (h : Full r ix nn) : Tendsto (gap r ix nn) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨k, hi, hn⟩ := h.surjective 0 (r 0 + B + 1) (by omega)
  have hb : B ≤ gap r ix nn k := by
    unfold gap
    rw [hi, hn]
    have hsq : r 0 * (r 0 + 1) + B ≤ (r 0 + B + 1) ^ 2 := by nlinarith
    omega
  exact eventually_atTop.2 ⟨k, fun j hj => hb.trans (h.ordered hj)⟩

/-- Count N rows of t pairs strictly before the current D-value. -/
lemma rows_before (h : Full r ix nn) (N t k : ℕ) (ht : 1 ≤ t)
    (hr : ∀ i < N, r i ≤ t) (hD : 16 * t ^ 2 ≤ gap r ix nn k) : N * t ≤ k := by
  classical
  have hex : ∀ p : ℕ × ℕ, ∃ j, ix j = p.1 ∧ nn j = r p.1 + p.2 + 1 :=
    fun p => h.surjective p.1 (r p.1 + p.2 + 1) (by omega)
  choose f hfi hfn using hex
  have hmem : ∀ p ∈ Finset.range N ×ˢ Finset.range t, f p ∈ Finset.range k := by
    intro p hp
    obtain ⟨hi, hs⟩ := Finset.mem_product.1 hp
    have hi' : p.1 < N := Finset.mem_range.1 hi
    have hs' : p.2 + 1 ≤ t := Finset.mem_range.1 hs
    have hr' := hr p.1 hi'
    have he : gap r ix nn (f p) + r p.1 * (r p.1 + 1) = (r p.1 + p.2 + 1) ^ 2 := by
      unfold gap
      rw [hfi, hfn]
      exact Nat.sub_add_cancel (by nlinarith)
    have hm : r p.1 * (p.2 + 1) ≤ t * t := Nat.mul_le_mul hr' hs'
    have hs2 : (p.2 + 1) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hs' 2
    have hb : gap r ix nn (f p) ≤ 3 * t ^ 2 := by nlinarith
    have hlt : gap r ix nn (f p) < gap r ix nn k := by nlinarith
    apply Finset.mem_range.2
    by_contra hh
    exact (not_lt_of_ge (h.ordered (by omega))) hlt
  have hinj : Set.InjOn f (↑(Finset.range N ×ˢ Finset.range t) : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    have hi : a.1 = b.1 := by rw [← hfi a, ← hfi b, he]
    have hn' : r a.1 + a.2 + 1 = r b.1 + b.2 + 1 := by rw [← hfn a, ← hfn b, he]
    apply Prod.ext hi
    rw [hi] at hn'
    omega
  simpa using Finset.card_le_card_of_injOn f hmem hinj

/-- Arbitrarily many rows give an arbitrarily small quadratic ratio. -/
lemma eventually_ratio_bound (h : Full r ix nn) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᶠ k in atTop, (gap r ix nn k : ℝ) / (k + 1 : ℝ) ^ 2 ≤ 64 / (N : ℝ) ^ 2 := by
  classical
  let M := (Finset.range N).sup r
  filter_upwards [(gap_top h).eventually (eventually_ge_atTop ((4 * (M + 1)) ^ 2))] with k hk
  let t := Nat.sqrt (gap r ix nn k) / 4
  have hl : 4 * (M + 1) ≤ Nat.sqrt (gap r ix nn k) := Nat.le_sqrt'.2 hk
  have ht : M + 1 ≤ t := by dsimp [t]; omega
  have ht1 : 1 ≤ t := by omega
  have hfloor : 4 * t ≤ Nat.sqrt (gap r ix nn k) := by dsimp [t]; omega
  have hD : 16 * t ^ 2 ≤ gap r ix nn k := by
    have h1 := Nat.pow_le_pow_left hfloor 2
    have h2 := Nat.sqrt_le' (gap r ix nn k)
    nlinarith
  have hrows := rows_before h N t k ht1 (fun i hi =>
    (Finset.le_sup (f := r) (Finset.mem_range.2 hi)).trans (by omega : M ≤ t)) hD
  have hu : gap r ix nn k ≤ 64 * t ^ 2 := by
    have h1 := Nat.lt_succ_sqrt' (gap r ix nn k)
    have h2 : Nat.sqrt (gap r ix nn k) + 1 ≤ 4 * t + 4 := by dsimp [t]; omega
    have h3 := Nat.pow_le_pow_left h2 2
    nlinarith
  have hcross : gap r ix nn k * N ^ 2 ≤ 64 * (k + 1) ^ 2 := by
    calc gap r ix nn k * N ^ 2 ≤ (64 * t ^ 2) * N ^ 2 := Nat.mul_le_mul_right _ hu
      _ = 64 * (N * t) ^ 2 := by ring
      _ ≤ 64 * k ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrows 2)
      _ ≤ 64 * (k + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ 2) (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).2
  exact_mod_cast hcross

/-- The requested o(k²) statement for every full nondecreasing enumeration. -/
theorem tendsto_gap_div_index_sq (h : Full r ix nn) :
    Tendsto (fun k => (gap r ix nn k : ℝ) / (k + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (64 / ε))
  have hN1 : 1 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hNnat : 1 ≤ N := by exact_mod_cast hN1.le
  have hNe : 64 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hsmall : (64 : ℝ) / (N : ℝ) ^ 2 < ε := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have h1 : (64 : ℝ) < ε * (N : ℝ) := by simpa [mul_comm] using (div_lt_iff₀ hε).1 hNe
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).2
    nlinarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_ratio_bound h N hNnat)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (hK k hk).trans_lt hsmall

/-- Positive row indices, exactly as in the manuscript. The row heights may be
arbitrary; taking `r i = 4^i` gives the full construction in Theorem 4.15. -/
theorem tendsto_positive_full_enumeration (r ix nn : ℕ → ℕ)
    (hpos : ∀ k, 1 ≤ ix k) (habove : ∀ k, r (ix k) < nn k)
    (hsurj : ∀ i n, 1 ≤ i → r i < n → ∃ k, ix k = i ∧ nn k = n)
    (horder : Monotone (fun k => nn k ^ 2 - r (ix k) * (r (ix k) + 1))) :
    Tendsto (fun k => ((nn k ^ 2 - r (ix k) * (r (ix k) + 1) : ℕ) : ℝ) /
      (k + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
  have he : ∀ k, ix k - 1 + 1 = ix k := fun k => by have := hpos k; omega
  have hg : gap (fun i => r (i + 1)) (fun k => ix k - 1) nn =
      fun k => nn k ^ 2 - r (ix k) * (r (ix k) + 1) := by
    funext k
    simp only [gap, he k]
  have h : Full (fun i => r (i + 1)) (fun k => ix k - 1) nn := {
    above := fun k => by simpa only [he k] using habove k
    surjective := by
      intro i n hn
      obtain ⟨k, hk, hk'⟩ := hsurj (i + 1) n (by omega) hn
      exact ⟨k, by omega, hk'⟩
    ordered := by rw [hg]; exact horder }
  simpa only [hg] using tendsto_gap_div_index_sq h

end EnumerationRate
end PVG.Three
