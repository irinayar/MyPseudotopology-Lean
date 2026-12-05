import Mathlib
import LeanCheck.PVGFiveServing

/-!
# Fewer than continuum many `γ_δ` do not generate `γ_A` (Lean check)

`s n > 0`, monotone, with `s n / s (n+1) → 0`, and `α` enumerates a countable subgroup `A ≠ 0`.

* `exists_pattern`: points `y` with `α i0 * y * s n` prescribed (`c` on a given set of indices, `0`
  off it) and the other phases small.
* `gammaA_needs_continuum`: for a set `D` of null sequences of cardinality less than the continuum,
  the topologies `γ_δ`, `δ ∈ D`, do not generate `γ_A`.
* `gammaA_no_small_base`: fewer than continuum many neighbourhoods of `0` for `γ_A`, together with
  the Bohr neighbourhoods, never form a subbase at `0`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

namespace PVGFive
namespace Serving

open Filter Topology Set Cardinal
open PVG.Q95 (bohrTop)
open PVG.Two (gamTop InA bset)
open PVG.Lac (dint)
open PVGFour.Duality (Sset)

variable (s α : ℕ → ℝ)

/-- Points with a prescribed pattern of phases. -/
lemma exists_pattern (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) :
    ∃ i0 : ℕ, ∀ j : ℕ, ∃ (N0 : ℕ) (c : ℝ), 0 < c ∧ c ≤ 1 / 2 ∧ ∀ r : Set ℕ, ∃ y : ℝ,
      |y| ≤ 1 / ((j : ℝ) + 1) ∧
      (∀ m ≤ j, ∀ n, ‖((α m * y * s n : ℝ) : T)‖ ≤ 1 / ((j : ℝ) + 1)) ∧
      ∀ n ≥ N0, (n ∈ r → ‖((α i0 * y * s n : ℝ) : T) - (c : T)‖ ≤ c / 10) ∧
        (n ∉ r → ‖((α i0 * y * s n : ℝ) : T)‖ ≤ c / 10) := by
  classical
  obtain ⟨⟨a0, ha0⟩, ha0ne'⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hA
  have ha0ne : a0 ≠ 0 := fun h => ha0ne' (Subtype.ext h)
  obtain ⟨i0, hi0⟩ : a0 ∈ range α := by rw [hα]; exact ha0
  refine ⟨i0, fun j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = j + i0 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Submodule ℤ ℝ, M = Submodule.span ℤ (α '' Iic k) := ⟨_, rfl⟩
  have hfin : Module.Finite ℤ M := by
    rw [hM]
    exact Module.Finite.span_of_finite ℤ ((finite_Iic k).image α)
  have hmemM : ∀ m ≤ k, α m ∈ M := fun m hm => by
    rw [hM]
    exact Submodule.subset_span ⟨m, hm, rfl⟩
  have : Module.Free ℤ M := by infer_instance
  have hi0k : i0 ≤ k := by omega
  have hrank : 0 < Module.finrank ℤ M := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨α i0, hmemM i0 hi0k⟩, fun h => ?_⟩
    apply ha0ne
    rw [← hi0]
    exact congrArg Subtype.val h
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℤ M = d + 1 := ⟨Module.finrank ℤ M - 1, by omega⟩
  let bs : Module.Basis (Fin (d + 1)) ℤ M := (Module.finBasis ℤ M).reindex (finCongr hd)
  let b : Fin (d + 1) → ℝ := fun c => (bs c : ℝ)
  have hbZ : LinearIndependent ℤ b := by
    have := bs.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact this
  have hbQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hbZ
  let w : ℕ → Fin (d + 1) → ℤ := fun m c =>
    if h : α m ∈ M then bs.repr ⟨α m, h⟩ c else 0
  have hw : ∀ m ≤ k, α m = ∑ c, (w m c : ℝ) * b c := by
    intro m hm
    have h1 := congrArg Subtype.val (bs.sum_repr ⟨α m, hmemM m hm⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun c _ => ?_)
    simp only [w, dite_eq_left (hmemM m hm), b]
    rw [Submodule.coe_smul_of_tower, zsmul_eq_mul]
  obtain ⟨c0, hc0⟩ : ∃ c0, w i0 c0 ≠ 0 := by
    by_contra h
    push Not at h
    apply ha0ne
    rw [← hi0, hw i0 hi0k]
    exact Finset.sum_eq_zero fun c _ => by rw [h c]; simp
  obtain ⟨Wt, hWt⟩ : ∃ x : ℝ, x = 1 + ∑ m ∈ Finset.range (k + 1), ∑ c, |(w m c : ℝ)| := ⟨_, rfl⟩
  have hWt1 : 1 ≤ Wt := by
    have : (0 : ℝ) ≤ ∑ m ∈ Finset.range (k + 1), ∑ c, |(w m c : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hWtpos : 0 < Wt := by linarith
  have hsum : ∀ m ≤ k, ∑ c, |(w m c : ℝ)| ≤ Wt := by
    intro m hm
    have h1 : ∑ c, |(w m c : ℝ)| ≤ ∑ m ∈ Finset.range (k + 1), ∑ c, |(w m c : ℝ)| :=
      Finset.single_le_sum (f := fun m => ∑ c, |(w m c : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = 1 / (10 * ((j : ℝ) + 1) * Wt) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hcW : Wt * c = 1 / (10 * ((j : ℝ) + 1)) := by
    rw [hc]
    have : Wt ≠ 0 := hWtpos.ne'
    field_simp
  have h10 : 1 / (10 * ((j : ℝ) + 1)) ≤ 1 / 10 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have hcle : c ≤ 1 / (10 * ((j : ℝ) + 1)) := by
    rw [← hcW]
    exact le_mul_of_one_le_left hcpos.le hWt1
  obtain ⟨ε, hε⟩ : ∃ x : ℝ, x = c / (10 * Wt) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hεW : Wt * ε = c / 10 := by
    rw [hε]
    have : Wt ≠ 0 := hWtpos.ne'
    field_simp
  have hεc : ε ≤ c / 10 := by
    rw [← hεW]
    exact le_mul_of_one_le_left hεpos.le hWt1
  have h2j : 2 * (1 / (10 * ((j : ℝ) + 1))) ≤ 1 / ((j : ℝ) + 1) := by
    have h1 : 2 * (1 / (10 * ((j : ℝ) + 1))) = (1 / 5) * (1 / ((j : ℝ) + 1)) := by
      field_simp
      ring
    rw [h1]
    have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    linarith
  obtain ⟨N0, hN0⟩ := PVGFour.Countable.approximation b hbQ hpos hmono hq ε hεpos
  refine ⟨N0, c, hcpos, hcle.trans (h10.trans (by norm_num)), fun r => ?_⟩
  let θ : T := ((c / (w i0 c0 : ℝ) : ℝ) : T)
  let v : Fin (d + 1) → ℕ → T := fun c' n => if n ∈ r ∧ c' = c0 then θ else 0
  obtain ⟨y, hy, hlow, hhigh⟩ := hN0 v
  have hphase : ∀ m ≤ k, ∀ n : ℕ,
      ((α m * y * s n : ℝ) : T) = ∑ c', w m c' • ((b c' * y * s n : ℝ) : T) := by
    intro m hm n
    let φ : ℝ →+ T := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
    have h0 : α m * y * s n = ∑ c', (w m c') • (b c' * y * s n) := by
      rw [hw m hm, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [zsmul_eq_mul]
      ring
    show φ (α m * y * s n) = ∑ c', w m c' • φ (b c' * y * s n)
    rw [h0, map_sum]
    exact Finset.sum_congr rfl fun c' _ => map_zsmul φ _ _
  have hcomb : ∀ m ≤ k, ∀ u : Fin (d + 1) → T, (∀ c', ‖u c'‖ ≤ ε) →
      ‖∑ c', w m c' • u c'‖ ≤ c / 10 := by
    intro m hm u hu
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ c', ‖w m c' • u c'‖ ≤ |(w m c' : ℝ)| * ε := by
      intro c'
      refine (norm_zsmul_le _ _).trans ?_
      rw [Int.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hu c') (abs_nonneg _)
    refine (Finset.sum_le_sum fun c' _ => h1 c').trans ?_
    rw [← Finset.sum_mul, ← hεW]
    exact mul_le_mul_of_nonneg_right (hsum m hm) hεpos.le
  have hv : ∀ m n, ∑ c', w m c' • v c' n = if n ∈ r then w m c0 • θ else 0 := by
    intro m n
    by_cases hn : n ∈ r
    · rw [ite_eq_left hn, Finset.sum_eq_single c0]
      · simp [v, hn]
      · intro c' _ hc'
        simp [v, hc']
      · simp
    · rw [ite_eq_right hn]
      exact Finset.sum_eq_zero fun c' _ => by simp [v, hn]
  have hθ : ‖θ‖ ≤ c / |(w i0 c0 : ℝ)| := by
    refine (PVG.Lac.dint_le_abs _).trans ?_
    rw [abs_div, abs_of_pos hcpos]
  have hw1 : (1 : ℝ) ≤ |(w i0 c0 : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |w i0 c0| := Int.one_le_abs hc0
    exact_mod_cast h1
  have hmain : ∀ m ≤ k, ‖w m c0 • θ‖ ≤ Wt * c := by
    intro m hm
    refine (norm_zsmul_le _ _).trans ?_
    rw [Int.norm_eq_abs]
    have h1 : |(w m c0 : ℝ)| ≤ Wt :=
      le_trans (Finset.single_le_sum (f := fun c' => |(w m c' : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ c0)) (hsum m hm)
    have h2 : ‖θ‖ ≤ c := hθ.trans (div_le_self hcpos.le hw1)
    exact mul_le_mul h1 h2 (norm_nonneg _) hWtpos.le
  have herr : ∀ m ≤ k, ∀ n ≥ N0,
      ‖((α m * y * s n : ℝ) : T) - (if n ∈ r then w m c0 • θ else 0)‖ ≤ c / 10 := by
    intro m hm n hn
    rw [hphase m hm n, ← hv m n, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    exact hcomb m hm _ fun c' => hhigh c' n hn
  have hθ0 : w i0 c0 • θ = (c : T) := by
    have h1 : (w i0 c0 : ℝ) ≠ 0 := by exact_mod_cast hc0
    have h2 : (w i0 c0) • (c / (w i0 c0 : ℝ)) = c := by
      rw [zsmul_eq_mul]
      field_simp
    show (w i0 c0) • ((c / (w i0 c0 : ℝ) : ℝ) : T) = (c : T)
    rw [← AddCircle.coe_zsmul, h2]
  refine ⟨y, hy.trans ?_, fun m hm n => ?_, fun n hn => ⟨fun hnr => ?_, fun hnr => ?_⟩⟩
  · have h1 : 1 / (10 * ((j : ℝ) + 1)) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le hj1 (by linarith)
    linarith
  · have hmk : m ≤ k := by omega
    rcases lt_or_ge n N0 with hn | hn
    · rw [hphase m hmk n]
      refine (hcomb m hmk _ fun c' => hlow c' n hn).trans ?_
      have : (0 : ℝ) ≤ 1 / (10 * ((j : ℝ) + 1)) := by positivity
      linarith
    · have h1 := herr m hmk n hn
      have h2 : ‖(if n ∈ r then w m c0 • θ else (0 : T))‖ ≤ Wt * c := by
        split_ifs
        · exact hmain m hmk
        · rw [norm_zero]
          positivity
      have h3 := norm_le_norm_add_norm_sub' ((α m * y * s n : ℝ) : T)
        (if n ∈ r then w m c0 • θ else (0 : T))
      rw [hcW] at h2
      linarith
  · have h1 := herr i0 hi0k n hn
    rwa [ite_eq_left hnr, hθ0] at h1
  · have h1 := herr i0 hi0k n hn
    rwa [ite_eq_right hnr, sub_zero] at h1

/-- Fewer than continuum many of the topologies `γ_δ` do not generate `γ_A`. -/
theorem gammaA_needs_continuum (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) (D : Set (ℕ → ℝ)) (hd : ∀ δ ∈ D, Tendsto δ atTop (𝓝 0)) (hD : #D < 𝔠) :
    gamA s α ≠ ⨅ δ : D, gamTop δ.1 := by
  classical
  intro heq
  have hmem : ∀ i, α i ∈ A := fun i => by
    show α i ∈ (A : Set ℝ)
    rw [← hα]
    exact mem_range_self i
  obtain ⟨i0, hpat⟩ := exists_pattern s α A hpos hmono hq hα hA
  choose N0 c hcpos hc2 hpat using hpat
  choose y hy1 hy2 hy3 using hpat
  let r : Set ℕ → Set ℕ := fun t => {n | (Nat.unpair n).1 ∈ t}
  let z : Set ℕ → ℕ → ℝ := fun t j => y j (r t)
  have hj0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hz0 : ∀ t, Tendsto (z t) atTop (𝓝 0) := by
    intro t
    exact squeeze_zero_norm (fun j => by
      rw [Real.norm_eq_abs]
      exact hy1 j (r t)) hj0
  have hzA : ∀ t, ∀ a ∈ A, InA (z t) s a := by
    intro t a ha ε hε
    have h1 : a ∈ range α := by rw [hα]; exact ha
    obtain ⟨m, rfl⟩ := h1
    filter_upwards [eventually_ge_atTop m, hj0.eventually_le_const hε] with j hj hjε n
    exact le_trans (hy2 j (r t) m hj n) hjε
  -- every `z t` gives a neighbourhood of `0` for `γ_A`, hence for finitely many members of `D`
  have hstep : ∀ t : Set ℕ, ∃ (E : Finset D) (q J : ℕ),
      ∀ x : ℝ, (∀ δ ∈ E, ∀ k, dint (δ.1 k * x) ≤ 1 / (2 * ((q : ℝ) + 1))) →
        dint (z t J * x) ≤ 1 / 16 := by
    intro t
    have hW : {x : ℝ | ∀ j, dint (z t j * x) ≤ 1 / 32} ∈ @nhds ℝ (gamA s α) 0 := by
      refine nhds_mono (gamA_le_gam s α A hpos hmono hq hα hA (z t) (hz0 t) (hzA t)) ?_
      exact (PVG.Two.mem_nhds_gam (z t) _).2
        ⟨univ, Filter.univ_mem, 1 / 32, by norm_num, fun x _ hx => hx⟩
    have hn : @nhds ℝ (gamA s α) 0 = ⨅ δ : D, @nhds ℝ (gamTop δ.1) 0 := by
      rw [heq]
      exact nhds_iInf
    rw [hn, Filter.mem_iInf] at hW
    obtain ⟨I, hI, V, hV, hWV⟩ := hW
    have := hI.to_subtype
    have hV' : ∀ i : I, ∃ B ∈ @nhds ℝ bohrTop 0, ∃ η : ℝ, 0 < η ∧
        ∀ x ∈ B, (∀ k, dint (i.1.1 k * x) ≤ η) → x ∈ V i :=
      fun i => (PVG.Two.mem_nhds_gam i.1.1 _).1 (hV i)
    choose B hB η hη hBV using hV'
    have hB' : (⋂ i : I, B i) ∈ @nhds ℝ bohrTop 0 := (Filter.iInter_mem).2 hB
    have hq' : ∀ᶠ q : ℕ in atTop, ∀ i : I, 1 / ((q : ℝ) + 1) ≤ η i :=
      eventually_all.2 fun i => hj0.eventually_le_const (hη i)
    obtain ⟨q, hq''⟩ := hq'.exists
    obtain ⟨F, η', hη', hF⟩ := PVG.Two.exists_bset_subset hB'
    obtain ⟨R, hR, hcov⟩ := reps
      {x : ℝ | ∀ δ ∈ hI.toFinset, ∀ k, dint (δ.1 k * x) ≤ 1 / (2 * ((q : ℝ) + 1))} F hη'
    have hzR : ∀ᶠ j in atTop, ∀ f ∈ R, dint (z t j * f) ≤ 1 / 32 := by
      refine (eventually_all_finset R).2 fun f _ => ?_
      have h2 : Tendsto (fun j => |z t j * f|) atTop (𝓝 0) := by
        simpa using ((hz0 t).mul_const f).abs
      filter_upwards [h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32)] with j hj
      exact (PVG.Lac.dint_le_abs _).trans hj
    obtain ⟨J, hJ⟩ := hzR.exists
    refine ⟨hI.toFinset, q, J, fun x hx => ?_⟩
    obtain ⟨f, hfR, hf⟩ := hcov x hx
    have h1 : x - f ∈ {x : ℝ | ∀ j, dint (z t j * x) ≤ 1 / 32} := by
      rw [hWV]
      refine mem_iInter.2 fun i => hBV i _ (mem_iInter.1 (hF hf) i) fun k => ?_
      have hiE : i.1 ∈ hI.toFinset := hI.mem_toFinset.2 i.2
      have h2 : dint (i.1.1 k * x) ≤ 1 / (2 * ((q : ℝ) + 1)) := hx i.1 hiE k
      have h3 : dint (i.1.1 k * f) ≤ 1 / (2 * ((q : ℝ) + 1)) := hR hfR i.1 hiE k
      have h4 : 1 / (2 * ((q : ℝ) + 1)) + 1 / (2 * ((q : ℝ) + 1)) = 1 / ((q : ℝ) + 1) := by
        field_simp
        ring
      rw [mul_sub]
      refine (PVG.Two.dint_sub_le _ _).trans (le_trans ?_ (hq'' i))
      linarith
    have h5 : dint (z t J * (x - f)) ≤ 1 / 32 := h1 J
    have h6 : z t J * x = z t J * (x - f) + z t J * f := by ring
    rw [h6]
    refine (PVG.Lac.dint_add_le _ _).trans ?_
    have h7 := hJ f hfR
    linarith
  choose E q J hcls using hstep
  -- fewer than continuum many classes
  let cls : Set ℕ → Finset D × ℕ × ℕ := fun t => (E t, q t, J t)
  have hsmall : #(Finset D × ℕ × ℕ) < 𝔠 := by
    have h1 : #(Finset D) < 𝔠 := by
      have h2 : #(Finset D) ≤ #(List D) :=
        mk_le_of_surjective (f := fun l : List D => l.toFinset) fun F =>
          ⟨F.toList, F.toList_toFinset⟩
      exact lt_of_le_of_lt (h2.trans (mk_list_le_max _)) (max_lt aleph0_lt_continuum hD)
    have h3 : #(ℕ × ℕ) < 𝔠 := by
      rw [mk_eq_aleph0]
      exact aleph0_lt_continuum
    rw [mk_prod, lift_id, lift_id]
    exact mul_lt_of_lt aleph0_le_continuum h1 h3
  have hfib : ∃ p, (cls ⁻¹' {p}).Infinite := by
    by_contra h
    have h1 : ∀ p, #(cls ⁻¹' {p}) ≤ ℵ₀ := by
      intro p
      have h2 : (cls ⁻¹' {p}).Finite := by
        by_contra h3
        exact h ⟨p, h3⟩
      exact h2.countable.le_aleph0
    have h4 := mk_le_mk_mul_of_mk_preimage_le cls h1
    rw [mk_set_nat] at h4
    exact absurd h4 (not_le.2 (mul_lt_of_lt aleph0_le_continuum hsmall aleph0_lt_continuum))
  obtain ⟨⟨E0, q0, J0⟩, hinf⟩ := hfib
  have hcl : ∀ t ∈ cls ⁻¹' {(E0, q0, J0)}, ∀ x : ℝ,
      (∀ δ ∈ E0, ∀ k, dint (δ.1 k * x) ≤ 1 / (2 * ((q0 : ℝ) + 1))) →
        dint (z t J0 * x) ≤ 1 / 16 := by
    intro t ht x hx
    have h1 : (E t, q t, J t) = (E0, q0, J0) := ht
    simp only [Prod.mk.injEq] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    have h4 := hcls t x (by rw [h1, h2]; exact hx)
    rwa [h3] at h4
  -- total boundedness of `a S` and of the torus give two members of the class that are close
  have hcJ := hcpos J0
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c J0)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM0 : 0 < M := by exact_mod_cast hMpos
  let ρ : ℝ := 1 / (2 * ((q0 : ℝ) + 1)) / M
  have hρ : 0 < ρ := by positivity
  let U : Set ℝ := {x | ∀ δ ∈ E0, ∀ k, dint (δ.1 k * x) ≤ ρ}
  have hU : U ∈ @nhds ℝ (gamA s α) 0 := by
    have h1 : U = ⋂ δ ∈ E0, {x : ℝ | ∀ k, dint (δ.1 k * x) ≤ ρ} := by
      ext x
      simp [U]
    rw [h1]
    refine (Filter.biInter_finset_mem E0).2 fun δ _ => ?_
    have hAd : ∀ a ∈ A, InA δ.1 s a := by
      intro a ha
      have hle : gamA s α ≤ gamTop δ.1 := heq ▸ iInf_le (fun δ : D => gamTop δ.1) δ
      refine (tb_dil_gam_iff s δ.1 (hd δ.1 δ.2) a).1 fun W hW => ?_
      exact tb_of_trace s _ a (gammaA_trace s α A hα a ha) W (nhds_mono hle hW)
    refine nhds_mono (gamA_le_gam s α A hpos hmono hq hα hA δ.1 (hd δ.1 δ.2) hAd) ?_
    exact (PVG.Two.mem_nhds_gam δ.1 _).2 ⟨univ, Filter.univ_mem, ρ, hρ, fun x _ hx => hx⟩
  obtain ⟨F, hF⟩ := tb_of_trace s _ (α i0) (gammaA_trace s α A hα (α i0) (hmem i0)) U hU
  let f : Set ℕ → (F → T) := fun t v => ((z t J0 * v.1 : ℝ) : T)
  have htb : TotallyBounded (univ : Set (F → T)) := isCompact_univ.totallyBounded
  obtain ⟨cen, hcen, hcov⟩ := Metric.totallyBounded_iff.1 htb (c J0 / 10) (by positivity)
  have hpick : ∀ t, ∃ p ∈ cen, dist (f t) p < c J0 / 10 := by
    intro t
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 (hcov (mem_univ (f t)))
    exact ⟨p, hp, h⟩
  choose g hg hgd using hpick
  obtain ⟨t, ht, t', ht', hne, hgg⟩ :=
    hinf.exists_ne_map_eq_of_mapsTo (f := g) (fun t _ => hg t) hcen
  have hclose : dist (f t) (f t') < c J0 / 5 := by
    have h1 := hgd t
    have h2 := hgd t'
    rw [← hgg] at h2
    have h3 := dist_triangle_right (f t) (f t') (g t)
    linarith
  -- an index where the two patterns differ
  have hdiff : ∃ m, ¬ (m ∈ t ↔ m ∈ t') := by
    by_contra h
    push Not at h
    exact hne (Set.ext h)
  obtain ⟨m, hm⟩ := hdiff
  let n := Nat.pair m (N0 J0)
  have hn : N0 J0 ≤ n := Nat.right_le_pair _ _
  have hrn : ∀ u : Set ℕ, n ∈ r u ↔ m ∈ u := by
    intro u
    show (Nat.unpair (Nat.pair m (N0 J0))).1 ∈ u ↔ m ∈ u
    rw [Nat.unpair_pair]
  let x := α i0 * s n
  obtain ⟨f0, hf0, hxf⟩ := hF x ⟨s n, mem_insert_of_mem _ (Or.inl ⟨n, rfl⟩), rfl⟩
  have hsmallw : ∀ u ∈ cls ⁻¹' {(E0, q0, J0)}, dint (z u J0 * (x - f0)) ≤ 1 / (4 * M) := by
    intro u hu
    refine PVG.Two.dint_le_of_multiples M hM0 _ fun i hi1 hiM => ?_
    have h1 : (i : ℝ) * (z u J0 * (x - f0)) = z u J0 * ((i : ℝ) * (x - f0)) := by ring
    rw [h1]
    refine (hcl u hu _ fun δ hδ k => ?_).trans (by norm_num)
    have h2 : δ.1 k * ((i : ℝ) * (x - f0)) = (i : ℝ) * (δ.1 k * (x - f0)) := by ring
    rw [h2]
    refine (PVG.Two.dint_natmul_le i _).trans ?_
    have h3 : dint (δ.1 k * (x - f0)) ≤ ρ := hxf δ hδ k
    have h4 : (i : ℝ) * dint (δ.1 k * (x - f0)) ≤ (M : ℝ) * ρ :=
      mul_le_mul (by exact_mod_cast hiM) h3 (PVG.Two.dint_nonneg _) hMpos.le
    have h5 : (M : ℝ) * ρ = 1 / (2 * ((q0 : ℝ) + 1)) := by
      simp only [ρ]
      field_simp
    linarith
  have hf0d : dist ((z t J0 * f0 : ℝ) : T) ((z t' J0 * f0 : ℝ) : T) < c J0 / 5 :=
    lt_of_le_of_lt (dist_le_pi_dist (f t) (f t') ⟨f0, hf0⟩) hclose
  have hupper : ‖((z t J0 * x : ℝ) : T) - ((z t' J0 * x : ℝ) : T)‖
      ≤ 1 / (4 * M) + 1 / (4 * M) + c J0 / 5 := by
    have h1 : ((z t J0 * x : ℝ) : T) - ((z t' J0 * x : ℝ) : T)
        = ((z t J0 * (x - f0) : ℝ) : T) - ((z t' J0 * (x - f0) : ℝ) : T)
          + (((z t J0 * f0 : ℝ) : T) - ((z t' J0 * f0 : ℝ) : T)) := by
      rw [mul_sub, mul_sub, AddCircle.coe_sub, AddCircle.coe_sub]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hsmallw t ht) (hsmallw t' ht'))) ?_)
    rw [← dist_eq_norm]
    exact hf0d.le
  have hlower : c J0 - c J0 / 5 ≤ ‖((z t J0 * x : ℝ) : T) - ((z t' J0 * x : ℝ) : T)‖ := by
    have hx : ∀ u : Set ℕ, (z u J0 * x : ℝ) = α i0 * y J0 (r u) * s n := by
      intro u
      simp only [z, x]
      ring
    have hcn : ‖(c J0 : T)‖ = c J0 := by
      have h1 : |c J0| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_of_pos hcJ, abs_one]
        exact hc2 J0
      rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 h1, abs_of_pos hcJ]
    have key : ∀ u u' : Set ℕ, m ∈ u → m ∉ u' →
        c J0 - c J0 / 5 ≤ ‖((z u J0 * x : ℝ) : T) - ((z u' J0 * x : ℝ) : T)‖ := by
      intro u u' hu hu'
      have h1 := (hy3 J0 (r u) n hn).1 ((hrn u).2 hu)
      have h2 := (hy3 J0 (r u') n hn).2 (fun h => hu' ((hrn u').1 h))
      rw [hx u, hx u']
      have h3 : (c J0 : T)
          = (((α i0 * y J0 (r u) * s n : ℝ) : T) - ((α i0 * y J0 (r u') * s n : ℝ) : T))
            - (((α i0 * y J0 (r u) * s n : ℝ) : T) - (c J0 : T))
            + ((α i0 * y J0 (r u') * s n : ℝ) : T) := by abel
      have h4 := congrArg norm h3
      rw [hcn] at h4
      have h5 := norm_add_le
        ((((α i0 * y J0 (r u) * s n : ℝ) : T) - ((α i0 * y J0 (r u') * s n : ℝ) : T))
          - (((α i0 * y J0 (r u) * s n : ℝ) : T) - (c J0 : T)))
        ((α i0 * y J0 (r u') * s n : ℝ) : T)
      have h6 := norm_sub_le
        (((α i0 * y J0 (r u) * s n : ℝ) : T) - ((α i0 * y J0 (r u') * s n : ℝ) : T))
        (((α i0 * y J0 (r u) * s n : ℝ) : T) - (c J0 : T))
      linarith
    rcases em (m ∈ t) with h | h
    · exact key t t' h (fun h' => hm ⟨fun _ => h', fun _ => h⟩)
    · have h' : m ∈ t' := by
        by_contra hc'
        exact hm ⟨fun a => absurd a h, fun a => absurd a hc'⟩
      rw [norm_sub_rev]
      exact key t' t h' h
  have hMc : 1 < (M : ℝ) * c J0 := (div_lt_iff₀ hcJ).1 hM
  have hfin : 1 / (4 * (M : ℝ)) < c J0 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Fewer than continuum many neighbourhoods of `0` for `γ_A`, together with the Bohr
neighbourhoods, never form a subbase of neighbourhoods of `0` for `γ_A`. -/
theorem gammaA_no_small_base (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0)) (hα : range α = (A : Set ℝ))
    (hA : A ≠ ⊥) {ι : Type} (V : ι → Set ℝ) (hV : ∀ i, V i ∈ @nhds ℝ (gamA s α) 0)
    (hι : #ι < 𝔠) :
    ∃ O ∈ @nhds ℝ (gamA s α) 0, ∀ B ∈ @nhds ℝ bohrTop 0, ∀ I : Finset ι,
      ¬ B ∩ (⋂ i ∈ I, V i) ⊆ O := by
  classical
  by_contra h
  push Not at h
  choose δ h0 hin hnb using fun i => exists_delta s α A hpos hmono hq hα hA (V i) (hV i)
  let D : Set (ℕ → ℝ) := insert (fun _ => 0) (range δ)
  have hd : ∀ d ∈ D, Tendsto d atTop (𝓝 0) := by
    rintro d (rfl | ⟨i, rfl⟩)
    · exact tendsto_const_nhds
    · exact h0 i
  have hD : #D < 𝔠 := by
    refine lt_of_le_of_lt mk_insert_le ?_
    refine add_lt_of_lt aleph0_le_continuum (lt_of_le_of_lt mk_range_le hι) ?_
    exact lt_of_lt_of_le one_lt_aleph0 aleph0_le_continuum
  have h00 : (fun _ => (0 : ℝ)) ∈ D := mem_insert _ _
  refine gammaA_needs_continuum s α A hpos hmono hq hα hA D hd hD (le_antisymm ?_ ?_)
  · refine le_iInf fun d => gamA_finer s α A hpos hmono hq hα hA _ (PVG.Two.gam_group d.1)
      (usual_le_gam d.1 (hd d.1 d.2)) (PVG.Two.gam_le_bohr d.1) fun a ha => ?_
    refine (tb_dil_gam_iff s d.1 (hd d.1 d.2) a).2 ?_
    obtain ⟨d, hdD⟩ := d
    rcases hdD with rfl | ⟨i, rfl⟩
    · intro ε hε
      refine Eventually.of_forall fun k n => ?_
      simp only [mul_zero, zero_mul, PVG.Two.dint_zero]
      exact hε.le
    · exact hin i a ha
  · refine le_of_nhds0 _ _ (isTopologicalAddGroup_iInf fun d : D => PVG.Two.gam_group d.1)
      (gamA_group s α A hpos hmono hq hα hA) fun O hO => ?_
    obtain ⟨B, hB, I, hI⟩ := h O hO
    have hle : ∀ d : D, @nhds ℝ (⨅ d : D, gamTop d.1) 0 ≤ @nhds ℝ (gamTop d.1) 0 :=
      fun d => nhds_mono (iInf_le (fun d : D => gamTop d.1) d)
    have h1 : B ∈ @nhds ℝ (⨅ d : D, gamTop d.1) 0 :=
      hle ⟨_, h00⟩ (nhds_mono (PVG.Two.gam_le_bohr _) hB)
    have h2 : (⋂ i ∈ I, V i) ∈ @nhds ℝ (⨅ d : D, gamTop d.1) 0 := by
      refine (Filter.biInter_finset_mem I).2 fun i _ => ?_
      exact hle ⟨δ i, mem_insert_of_mem _ (mem_range_self i)⟩ (hnb i)
    exact Filter.mem_of_superset (Filter.inter_mem h1 h2) hI

end Serving
end PVGFive
