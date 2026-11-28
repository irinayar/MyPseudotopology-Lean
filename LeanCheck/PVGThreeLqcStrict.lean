import LeanCheck.PVGThreeShadow

/-!
# Strict locally quasi-convex refinement for a dominated dyadic sequence

The second assertion of PVGthree Theorem 4.14. Every occurrence of a neighborhood
filter for a variable topology is explicit. No local topological-space instance
on the real line is installed. Topology order is Mathlib's reverse inclusion.
-/

open Filter Topology Set
open scoped Pointwise
namespace PVG.Three
open Two Q95 Lac

/-- Every basic uniform-character neighborhood finitely covers a sufficiently
small uniform-character set. No convergence assumption on `δ` is needed. -/
lemma uniform_cover_nhds (δ : ℕ → ℝ) (W : Set ℝ)
    (hW : W ∈ @nhds ℝ (gamTop δ) 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : Finset ℝ, ∀ x : ℝ,
      (∀ k, dint (δ k * x) ≤ ε) → ∃ f ∈ F, x - f ∈ W := by
  classical
  obtain ⟨B, hB, η, hη, hBW⟩ := (mem_nhds_gam δ W).1 hW
  obtain ⟨C, ρ, hρ, hCB⟩ := exists_bset_subset hB
  let v : ℝ → C → AddCircle (1 : ℝ) := fun x b => ((b.1 * x : ℝ) : AddCircle (1 : ℝ))
  let U : Set ℝ := {x | ∀ k, dint (δ k * x) ≤ η / 2}
  have ht : TotallyBounded (v '' U) :=
    (isCompact_univ (X := C → AddCircle (1 : ℝ))).totallyBounded.subset (subset_univ _)
  obtain ⟨t, htU, htfin, htcov⟩ := Metric.finite_approx_of_totallyBounded ht ρ hρ
  have hp : ∀ y ∈ t, ∃ f ∈ U, v f = y := fun y hy => htU hy
  choose! pre hpreU hprev using hp
  refine ⟨η / 2, half_pos hη, htfin.toFinset.image pre, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htcov (mem_image_of_mem v hx))
  refine ⟨pre y, Finset.mem_image.2 ⟨y, htfin.mem_toFinset.2 hy, rfl⟩, hBW _ (hCB ?_) ?_⟩
  · intro b hb
    have hd : dist (v x) (v (pre y)) < ρ := by
      rw [hprev y hy]
      exact Metric.mem_ball.1 hxy
    have h := (dist_le_pi_dist (v x) (v (pre y)) ⟨b, hb⟩).trans_lt hd
    simpa [v, dint, dist_eq_norm, mul_sub, AddCircle.coe_sub] using h
  · intro k
    have h1 := hx k
    have h2 := hpreU y hy k
    rw [mul_sub]
    exact (dint_sub_le _ _).trans (by linarith)

/-- The separated powers witness strictness against a second uniform topology. -/
theorem gam_not_le_of_far (L M : ℕ → ℕ) (hM : StrictMono M)
    (hfar : ∀ h : ℕ, ∀ᶠ i in atTop, ∀ k, M i + h ≤ L k ∨ L k < M i) :
    ¬ gamTop (dyseq L) ≤ gamTop (dyseq M) := by
  intro hle
  set y := dyseq M with hy
  have hypos : ∀ i, 0 < y i := fun i => by
    rw [hy]
    unfold dyseq
    positivity
  set x : ℕ → ℝ := fun i => 2 ^ (M i - 1) with hx
  have hxU : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ k, dint (dyseq L k * x i) ≤ ε := by
    intro ε hε
    obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [hfar h, eventually_ge_atTop 1] with i hi hi1 k
    have hMi : 1 ≤ M i := le_trans hi1 (hM.id_le i)
    rcases hi k with hk | hk
    · refine (dint_le_abs _).trans (le_trans ?_ hh.le)
      rw [dyseq_mul, hx, abs_of_pos (by positivity), div_le_iff₀ (by positivity), one_div, inv_pow,
        inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show L k ≤ M i - 1 by omega)
      have e : dyseq L k * x i = (((2 : ℤ) ^ d : ℤ) : ℝ) := by
        rw [hx]
        unfold dyseq
        simp only
        rw [hd, pow_add]
        push_cast
        field_simp
      rw [e, dint_intZ]
      exact hε.le
  have hW : {z : ℝ | ∀ j, dint (y j * z) ≤ 1 / 16} ∈ @nhds ℝ (gamTop y) 0 :=
    (mem_nhds_gam y _).2 ⟨univ, univ_mem, 1 / 16, by norm_num, fun z _ h => h⟩
  obtain ⟨ε, hε, F, hF⟩ := uniform_cover_nhds (dyseq L) _ (nhds_mono hle hW)
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 ((hxU ε hε).and (eventually_ge_atTop 1))
  have hcov : ∀ n : ℕ, ∃ g : F, ∀ j, dint (y j * (x (i0 + n) - g.1)) ≤ 1 / 16 := by
    intro n
    obtain ⟨g, hg, h⟩ := hF (x (i0 + n)) ((hi0 _ (Nat.le_add_right _ _)).1)
    exact ⟨⟨g, hg⟩, h⟩
  choose g hg using hcov
  obtain ⟨n1, n2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have key : ∀ a b : ℕ, a < b → g a = g b → False := by
    intro a b hab he
    set i := i0 + a with hi
    set j := i0 + b with hj
    have hij : i < j := by omega
    have h1 := hg a j
    have h2 := hg b j
    rw [← he] at h2
    have h3 : dint (y j * x j - y j * x i) ≤ 1 / 8 := by
      have e : y j * x j - y j * x i =
          y j * (x (i0 + b) - (g a).1) - y j * (x (i0 + a) - (g a).1) := by
        rw [← hi, ← hj]
        ring
      rw [e]
      exact (dint_sub_le _ _).trans (by linarith)
    have hMi : 1 ≤ M i := le_trans (hi0 i (by omega)).2 (hM.id_le i)
    have hMij : M i < M j := hM hij
    have hMj : 1 ≤ M j := by omega
    have h4 : y j * x j = 1 / 2 := by
      rw [hy, hx]
      unfold dyseq
      simp only
      have e : (2 : ℝ) ^ M j = 2 ^ (M j - 1) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      rw [e]
      field_simp
    have h5 : dint (y j * x i) ≤ 1 / 4 := by
      refine (dint_le_abs _).trans ?_
      rw [abs_of_pos (mul_pos (hypos j) (by rw [hx]; positivity)), hy, dyseq_mul, hx,
        div_le_iff₀ (by positivity)]
      have e : (2 : ℝ) ^ M j = 2 ^ (M i - 1) * 2 ^ (M j - (M i - 1)) := by
        rw [← pow_add]
        congr 1
        omega
      have h6 : (4 : ℝ) ≤ 2 ^ (M j - (M i - 1)) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (M j - (M i - 1)) := pow_le_pow_right₀ one_le_two (by omega)
      have h7 : (0 : ℝ) < 2 ^ (M i - 1) := by positivity
      rw [e]
      nlinarith
    have h6 := dint_add_le' (y j * x j - y j * x i) (y j * x i)
    rw [sub_add_cancel] at h6
    have h7 : dint (y j * x j) = 1 / 2 := by rw [h4, dint_half]
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact key n1 n2 h heq
  · exact key n2 n1 h heq.symm


/-- Theorem 4.14, second assertion: a locally quasi-convex serving topology
which is not coarser than `γ_δ`, with precisely the obstruction hypotheses. -/
theorem not_finest_lqc_of_dominated (L M : ℕ → ℕ) (hM : StrictMono M)
    (hA : ∀ a : ℝ, InA (dyseq L) sT a → InA (dyseq M) sT a)
    (hfar : ∀ h : ℕ, ∀ᶠ i in atTop, ∀ k, M i + h ≤ L k ∨ L k < M i) :
    ∃ γ : TopologicalSpace ℝ, Serves γ {a | InA (dyseq L) sT a} ∧
      LQC γ ∧ ¬ gamTop (dyseq L) ≤ γ := by
  have hs := serves_gam (dyseq M) (dyseq_tendsto M hM)
    (dyseq_le_one M) (dyseq_ne M)
  exact ⟨gamTop (dyseq M), ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
    fun a ha => hs.2.2.2.2 a (hA a ha)⟩, gam_lqc _, gam_not_le_of_far L M hM hfar⟩

/-- Explicit strict refinement, formed by the join of the two named topologies.
This is the topology constructed in the manuscript proof. -/
theorem strict_lqc_refinement_of_dominated (L M : ℕ → ℕ) (hL : StrictMono L)
    (hM : StrictMono M)
    (hA : ∀ a : ℝ, InA (dyseq L) sT a → InA (dyseq M) sT a)
    (hfar : ∀ h : ℕ, ∀ᶠ i in atTop, ∀ k, M i + h ≤ L k ∨ L k < M i) :
    let γδ := gamTop (dyseq L)
    let γη := gamTop (dyseq M)
    Serves (γδ ⊓ γη) {a | InA (dyseq L) sT a} ∧
      LQC (γδ ⊓ γη) ∧ (γδ ⊓ γη) < γδ := by
  dsimp only
  have hs := serves_gam (dyseq L) (dyseq_tendsto L hL)
    (dyseq_le_one L) (dyseq_ne L)
  have ht := serves_gam (dyseq M) (dyseq_tendsto M hM)
    (dyseq_le_one M) (dyseq_ne M)
  refine ⟨⟨isTopologicalAddGroup_inf hs.1 ht.1, inf_le_left.trans hs.2.1, ?_, ?_, ?_⟩,
    lqc_inf _ _ (gam_lqc _) (gam_lqc _), ?_⟩
  · intro he
    have hh : bohrTop ≤ gamTop (dyseq L) := he ▸ inf_le_left
    exact hs.2.2.1 (le_antisymm hs.2.1 hh)
  · rw [@nhds_inf ℝ (gamTop (dyseq L)) (gamTop (dyseq M)) 0]
    exact le_inf hs.2.2.2.1 ht.2.2.2.1
  · intro a ha
    exact tb_join _ _ hs.1 ht.1 _ (hs.2.2.2.2 a ha) (ht.2.2.2.2 a (hA a ha))
  · refine lt_of_le_of_ne inf_le_left ?_
    intro he
    exact gam_not_le_of_far L M hM hfar (he ▸ inf_le_right)

end PVG.Three
