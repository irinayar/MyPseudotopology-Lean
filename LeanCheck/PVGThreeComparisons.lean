import LeanCheck.PVGThreeBaire
import LeanCheck.PVGThreeSufficient

/-!
# Comparison of the single-window and finite-class rigidity criteria

The hypothesis of `rig_of_avoids_seq` implies every nonnegative dyadic rational
is a coefficient and implies the hypothesis of `rig_of_classes` with one class.
Negative dyadic coefficients follow by the symmetry of `dint`.
-/

open Filter Topology Set
namespace PVG.Three
open Two Q95 Lac

/-- The variable-width avoidance hypothesis, independent of a typeclass instance. -/
def WindowAvoidance (L w : ℕ → ℕ) : Prop :=
  ∀ p0 N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ k m p q : ℕ, p < p0 → n < m →
    q + n ^ 2 = m ^ 2 + p → L k ≤ q + w k → q < L k → False

/-- Under avoidance the exponent eventually stays far from every square. -/
theorem squares_far_of_window_avoidance (L w : ℕ → ℕ) (hL : StrictMono L)
    (hw : Tendsto w atTop atTop) (ha : WindowAvoidance L w) (B : ℕ) :
    ∀ᶠ k in atTop, ∀ m : ℕ, m ^ 2 + B < L k ∨ L k + B < m ^ 2 := by
  obtain ⟨n, hn, hav⟩ := ha 1 (B + 1)
  have hnB : B < n ^ 2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    omega
  filter_upwards [hw.eventually (eventually_ge_atTop (n ^ 2 + B)),
    eventually_ge_atTop ((n + 1) ^ 2 + B + 1)] with k hkw hkl m
  by_contra hc
  push Not at hc
  have hLk : (n + 1) ^ 2 + B + 1 ≤ L k := hkl.trans (hL.id_le k)
  have hnm : n < m := by
    by_contra hh
    have : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith [hc.1]
  have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
  apply hav k m 0 (m ^ 2 - n ^ 2) (by omega) hnm
  · omega
  · omega
  · omega

/-- Far-from-square exponents put every nonnegative dyadic rational in A(delta). -/
theorem dyadic_coeff_of_squares_far (L : ℕ → ℕ)
    (hfar : ∀ B : ℕ, ∀ᶠ k in atTop, ∀ m : ℕ, m ^ 2 + B < L k ∨ L k + B < m ^ 2)
    (z j : ℕ) : InA (dyseq L) sT ((z : ℝ) / 2 ^ j) := by
  intro ε hε
  have h1 : Tendsto (fun v : ℕ => (z : ℝ) * ((2 : ℝ)⁻¹) ^ v) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).const_mul (z : ℝ)
    rwa [mul_zero] at this
  obtain ⟨v, hv⟩ := eventually_atTop.1 (h1.eventually_le_const hε)
  filter_upwards [hfar (j + v)] with k hk s
  have hsm : sT s = (2 : ℝ) ^ ((s + 1) ^ 2) := rfl
  have e1 : (z : ℝ) / 2 ^ j * dyseq L k * sT s =
      (z : ℝ) * 2 ^ ((s + 1) ^ 2) / 2 ^ (j + L k) := by
    rw [hsm, pow_add]
    unfold dyseq
    field_simp
  rw [e1]
  rcases le_or_gt (j + L k) ((s + 1) ^ 2) with hle | hlt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have e2 : (z : ℝ) * 2 ^ ((s + 1) ^ 2) / 2 ^ (j + L k) =
        (((z : ℤ) * 2 ^ d : ℤ) : ℝ) := by
      rw [hd, pow_add]
      push_cast
      field_simp
    rw [e2, dint_intZ]
    exact hε.le
  · have hgap : (s + 1) ^ 2 + v ≤ j + L k := by
      rcases hk (s + 1) with hh | hh <;> omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
    have hdv : v ≤ d := by omega
    have e2 : (z : ℝ) * 2 ^ ((s + 1) ^ 2) / 2 ^ (j + L k) =
        (z : ℝ) * ((2 : ℝ)⁻¹) ^ d := by
      rw [hd, pow_add, inv_pow]
      field_simp
    rw [e2]
    refine (dint_le_abs _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    exact hv d hdv

/-- The coefficient assertion includes signed integer numerators. -/
theorem integer_dyadic_coeff_of_window_avoidance (L w : ℕ → ℕ) (hL : StrictMono L)
    (hw : Tendsto w atTop atTop) (ha : WindowAvoidance L w) (z : ℤ) (j : ℕ) :
    InA (dyseq L) sT ((z : ℝ) / 2 ^ j) := by
  have hd := dyadic_coeff_of_squares_far L (squares_far_of_window_avoidance L w hL hw ha)
  cases z with
  | ofNat z => exact hd z j
  | negSucc z =>
      intro ε hε
      filter_upwards [hd (z + 1) j ε hε] with k hk n
      have he : ((Int.negSucc z : ℤ) : ℝ) / 2 ^ j * dyseq L k * sT n =
          - (((z + 1 : ℕ) : ℝ) / 2 ^ j * dyseq L k * sT n) := by
        push_cast
        ring
      rw [he, dint_neg]
      exact hk n

/-- Every finite set is served at every fixed width, after finite early windows
have been passed. This part does not need an exclusion on the original places. -/
theorem fine_of_window_avoidance (L w : ℕ → ℕ) (hL : StrictMono L)
    (hw : Tendsto w atTop atTop) (ha : WindowAvoidance L w)
    (h : ℕ) (P : Finset ℕ) : Fine L h P := by
  intro N0
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hw.eventually (eventually_ge_atTop h))
  obtain ⟨n, hn, hav⟩ := ha (P.sup id + 1) (N0 + L K + 2)
  refine ⟨n - 1, by omega, fun p hp k m q hnm he hl hq => ?_⟩
  have hn0 : 1 ≤ n := by omega
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at he
  have hp0 : p < P.sup id + 1 := by
    have hpbound : p ≤ P.sup id := Finset.le_sup (f := id) hp
    omega
  have hnm' : n < m + 1 := by omega
  rcases le_or_gt K k with hk | hk
  · exact hav k (m + 1) p q hp0 hnm' he (by have := hK k hk; omega) hq
  · have hLk : L k ≤ L K := hL.monotone hk.le
    have hqbig : n ≤ q := by
      have hsq : (n + 1) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left hnm' 2
      nlinarith
    omega

/-- Both hypotheses of `rig_of_classes` with c=1, as requested in L3(i). -/
theorem one_class_hypotheses_of_window_avoidance (L w : ℕ → ℕ)
    (hL : StrictMono L) (hw : Tendsto w atTop atTop) (ha : WindowAvoidance L w) :
    (∀ z j : ℕ, InA (dyseq L) sT ((z : ℝ) / 2 ^ j)) ∧
    (∀ h : ℕ, ∃ p1 : ℕ, ∃ col : ℕ → Fin 1, ∀ P : Finset ℕ,
      (∀ p ∈ P, p1 ≤ p) → (∀ p ∈ P, Out L h p) →
      (∀ p ∈ P, ∀ q ∈ P, col p = col q) → Fine L h P) := by
  refine ⟨dyadic_coeff_of_squares_far L (squares_far_of_window_avoidance L w hL hw ha),
    fun h => ⟨0, fun _ => 0, fun P _ _ _ => fine_of_window_avoidance L w hL hw ha h P⟩⟩

/-- The criterion comparison as an application of the newer theorem, without
using `rig_of_avoids_seq` as the proof of rigidity. -/
theorem rig_via_classes_of_window_avoidance (L w : ℕ → ℕ) (hL : StrictMono L)
    (hw : Tendsto w atTop atTop) (ha : WindowAvoidance L w) : Rig (dyseq L) := by
  obtain ⟨hd, hc⟩ := one_class_hypotheses_of_window_avoidance L w hL hw ha
  exact rig_of_classes L hL hd 1 hc

end PVG.Three
