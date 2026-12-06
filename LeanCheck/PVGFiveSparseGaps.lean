import Mathlib
import LeanCheck.PVGFiveSparseNormal

/-!
# Closed sets of the modification and the gaps (Lean check)

`s` is a sequence as in `PVGFiveSparse` (`Fast s`), `Is s` the real ideal and `tmod (Is s)` the
topological modification.

* `isClosed_of_finite_inter` : a set that meets every member of the ideal in a finite set is closed.
* `isClosed_int` : the integers are closed for the modification.
* `bohr_pair` : precompactness of the Bohr topology: the differences of the terms of a sequence of
  reals come into every neighbourhood of `0`.
* `gaps_closed`, `gaps_blocks` : the intervals `[t n / 2, 2 t n]` with
  `t n = s n * sqrt (s (n+1) / s n)` are missed by every piece from some `n` on; their union `Hset`
  is closed for the modification, avoids `0`, and contains blocks of consecutive integers of every
  length.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

open Filter Topology Set Pointwise
open scoped Classical

set_option warn.classDefReducibility false
set_option linter.style.haveILetI false

namespace PVGFive
namespace Sparse

open PVG PVG.Q95 PVG.Lac
open PVGFive.Serving (usual)

variable {s : ℕ → ℝ}

/-! ### Closed sets -/

/-- A closed set of the modification meets the Bohr closure of its traces only inside itself. -/
lemma closure_inter_subset {I : Set (Set ℝ)} {F : Set ℝ} (hF : @IsClosed ℝ (tmod I) F) {J : Set ℝ}
    (hJ : J ∈ I) : @closure ℝ bohrTop (J ∩ F) ⊆ F := by
  have hU : @IsOpen ℝ (tmod I) Fᶜ := (@isOpen_compl_iff ℝ F (tmod I)).2 hF
  have h := (open_iff I Fᶜ).1 hU J hJ
  have hd : J \ Fᶜ = J ∩ F := by
    ext x
    simp
  rw [hd] at h
  intro x hx
  by_contra hxF
  have : x ∈ @closure ℝ bohrTop (J ∩ F) ∩ Fᶜ := ⟨hx, hxF⟩
  rw [h] at this
  exact this

/-- A set whose Bohr closure inside every piece stays inside it is closed for the modification. -/
lemma isClosed_of_closure_subset' {I : Set (Set ℝ)} {F : Set ℝ}
    (h : ∀ J ∈ I, @closure ℝ bohrTop (J ∩ F) ⊆ F) : @IsClosed ℝ (tmod I) F := by
  refine (@isOpen_compl_iff ℝ F (tmod I)).1 ?_
  refine (open_iff I Fᶜ).2 fun J hJ => ?_
  have hd : J \ Fᶜ = J ∩ F := by
    ext x
    simp
  rw [hd, Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx1, hx2⟩
  exact hx2 (h J hJ hx1)

lemma bohr_t1 : @T1Space ℝ bohrTop := @T2Space.t1Space ℝ bohrTop bohr_t2

lemma isClosed_of_finite_inter {I : Set (Set ℝ)} {F : Set ℝ} (h : ∀ J ∈ I, (J ∩ F).Finite) :
    @IsClosed ℝ (tmod I) F := by
  refine isClosed_of_closure_subset' fun J hJ => ?_
  have hc : @IsClosed ℝ bohrTop (J ∩ F) := @Set.Finite.isClosed ℝ bohrTop bohr_t1 _ (h J hJ)
  intro x hx
  have h2 : x ∈ J ∩ F := (@IsClosed.closure_eq ℝ bohrTop _ hc) ▸ hx
  exact h2.2

lemma continuous_e_bohr : @Continuous ℝ K bohrTop _ e := continuous_induced_dom

/-- The integers are closed for the modification. -/
lemma isClosed_int (I : Set (Set ℝ)) : @IsClosed ℝ (tmod I) (range (Int.cast : ℤ → ℝ)) := by
  have h1 : @IsClosed ℝ bohrTop (range (Int.cast : ℤ → ℝ)) := by
    have hc : @Continuous ℝ (AddCircle (1 : ℝ)) bohrTop _ (fun x => (x : AddCircle (1 : ℝ))) := by
      have h2 : (fun x : ℝ => (x : AddCircle (1 : ℝ))) = (fun κ : K => κ 1) ∘ e := by
        funext x
        show (x : AddCircle (1 : ℝ)) = ((1 * x : ℝ) : AddCircle (1 : ℝ))
        rw [one_mul]
      rw [h2]
      exact @Continuous.comp ℝ K (AddCircle (1 : ℝ)) bohrTop _ _ _ _ (continuous_eval 1)
        continuous_e_bohr
    have h3 : range (Int.cast : ℤ → ℝ) = (fun x : ℝ => (x : AddCircle (1 : ℝ))) ⁻¹' {0} := by
      ext x
      simp only [mem_range, mem_preimage, mem_singleton_iff]
      rw [AddCircle.coe_eq_zero_iff]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by simp⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, by simpa using hk⟩
    rw [h3]
    exact @IsClosed.preimage ℝ (AddCircle (1 : ℝ)) bohrTop _ _ hc {0} isClosed_singleton
  exact IsClosed.mono (t₁ := tmod I) (t₂ := bohrTop) h1 (tmod_le_bohr I)

/-! ### Precompactness -/

/-- The differences of the terms of a sequence of reals come into every Bohr neighbourhood of `0`. -/
lemma bohr_pair (z : ℕ → ℝ) {N : Set ℝ} (hN : N ∈ @nhds ℝ bohrTop 0) :
    ∃ i j : ℕ, i < j ∧ z j - z i ∈ N := by
  rw [nhds_bohr, e_zero] at hN
  obtain ⟨Y, hY, hYN⟩ := Filter.mem_comap.1 hN
  have hneg : (fun w : K => -w) ⁻¹' Y ∈ 𝓝 (0 : K) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_zero])
  obtain ⟨i, j, -, hij, h⟩ := close_pair (fun k => e (z k)) hneg 0
  refine ⟨i, j, hij, hYN ?_⟩
  show e (z j - z i) ∈ Y
  have h3 : e (z j - z i) = -(e (z i) - e (z j)) := by rw [e_sub, neg_sub]
  rw [h3]
  exact h

/-! ### The gaps -/

lemma eventually_ge_s (hs : Fast s) (M : ℝ) : ∃ N : ℕ, ∀ n, N ≤ n → M ≤ s n := by
  obtain ⟨t, ⟨N, rfl⟩, hN⟩ := unbounded_range hs M
  refine ⟨N, fun n hn => ?_⟩
  have h1 : s N ≤ s n := hs.mono.monotone hn
  have h2 : M < |s N| := hN
  rw [abs_of_pos (hs.pos N)] at h2
  linarith

/-- The estimate for the size of the elements of a piece. -/
lemma size_estimate (hs : Fast s) (h : ℝ) (l : List ℝ) :
    ∃ (Y0 b δ : ℝ) (T0 : ℕ), 0 < δ ∧ 0 ≤ b ∧ ∀ y ∈ Icc (-h) h + sumS s l,
      |y| ≤ Y0 ∨ ∃ T : ℕ, T0 ≤ T ∧ δ / 2 * s T ≤ |y| ∧ |y| ≤ (b + 1) * s T := by
  obtain ⟨δ, hδ, hmin⟩ := exists_delta (Cset l)
  set b : ℝ := (l.map abs).sum with hb
  have hb0 : 0 ≤ b := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hs.ratio.eventually_ge_atTop (4 * (b + 1) / δ))
  obtain ⟨T2, hT2⟩ := eventually_ge_s hs (4 * |h| / δ)
  obtain ⟨T3, hT3⟩ := eventually_ge_s hs |h|
  set T0 : ℕ := max (max (T1 + 1) T2) T3 with hT0
  have hT0a : ∀ T, T0 ≤ T → T1 + 1 ≤ T := fun T hT => le_trans (le_trans (le_max_left _ _)
    (le_max_left _ _)) hT
  have hT0b : ∀ T, T0 ≤ T → 4 * |h| / δ ≤ s T := fun T hT =>
    hT2 T (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
  have hT0c : ∀ T, T0 ≤ T → |h| ≤ s T := fun T hT => hT3 T (le_trans (le_max_right _ _) hT)
  refine ⟨|h| + b * s T0, b, δ, T0, hδ, hb0, ?_⟩
  rintro y ⟨t, ht, σ, hσ, rfl⟩
  beta_reduce
  have ht' : |t| ≤ |h| := (abs_le.2 ⟨ht.1, ht.2⟩).trans (le_abs_self h)
  obtain ⟨d, hd, hnorm, hlc⟩ := rep l σ hσ
  by_cases hd0 : d = 0
  · left
    rw [hd0] at hlc
    have : σ = 0 := by rw [← hlc]; simp
    rw [this, add_zero]
    have := mul_nonneg hb0 (hs.pos T0).le
    linarith
  · have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.2 hd0
    set T : ℕ := d.support.max' hne with hT
    have hTmem : T ∈ d.support := d.support.max'_mem hne
    have hdT : δ ≤ |d T| := hmin _ (hd T) (Finsupp.mem_support_iff.1 hTmem)
    have hsplit : σ = d T * s T + ∑ k ∈ d.support.erase T, d k * s k := by
      rw [← hlc, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [smul_eq_mul]
      exact (Finset.add_sum_erase _ (fun k => d k * s k) hTmem).symm
    have hup : |σ| ≤ b * s T := by
      rw [← hlc, Finsupp.linearCombination_apply, Finsupp.sum]
      calc |∑ k ∈ d.support, d k • s k| ≤ ∑ k ∈ d.support, |d k • s k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ d.support, |d k| * s T := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [smul_eq_mul, abs_mul, abs_of_pos (hs.pos k)]
            exact mul_le_mul_of_nonneg_left (hs.mono.monotone (d.support.le_max' k hk))
              (abs_nonneg _)
        _ = (∑ k ∈ d.support, |d k|) * s T := (Finset.sum_mul _ _ _).symm
        _ ≤ b * s T := mul_le_mul_of_nonneg_right (hnorm _) (hs.pos T).le
    by_cases hTT : T0 ≤ T
    · right
      refine ⟨T, hTT, ?_, ?_⟩
      · have h1 : T - 1 + 1 = T := by have := hT0a T hTT; omega
        have h2 := hT1 (T - 1) (by have := hT0a T hTT; omega)
        rw [h1] at h2
        have h3 : 4 * (b + 1) / δ * s (T - 1) ≤ s T := (le_div_iff₀ (hs.pos _)).1 h2
        have h4 : 4 * (b + 1) * s (T - 1) ≤ δ * s T := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h3
          linarith
        have h5 : 4 * |h| ≤ δ * s T := by
          have := hT0b T hTT
          rw [div_le_iff₀ hδ] at this
          linarith
        have hrest : |∑ k ∈ d.support.erase T, d k * s k| ≤ b * s (T - 1) := by
          calc |∑ k ∈ d.support.erase T, d k * s k| ≤ ∑ k ∈ d.support.erase T, |d k * s k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ d.support.erase T, |d k| * s (T - 1) := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [abs_mul, abs_of_pos (hs.pos k)]
                refine mul_le_mul_of_nonneg_left (hs.mono.monotone ?_) (abs_nonneg _)
                obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hk
                have h8 := d.support.le_max' k h7
                omega
            _ = (∑ k ∈ d.support.erase T, |d k|) * s (T - 1) := (Finset.sum_mul _ _ _).symm
            _ ≤ b * s (T - 1) := mul_le_mul_of_nonneg_right (hnorm _) (hs.pos _).le
        have hσlow : δ * s T - b * s (T - 1) ≤ |σ| := by
          have h6 : |d T * s T| ≤ |σ| + |∑ k ∈ d.support.erase T, d k * s k| := by
            have : d T * s T = σ - ∑ k ∈ d.support.erase T, d k * s k := by rw [hsplit]; ring
            rw [this]
            exact abs_sub _ _
          rw [abs_mul, abs_of_pos (hs.pos T)] at h6
          have h7 : δ * s T ≤ |d T| * s T := mul_le_mul_of_nonneg_right hdT (hs.pos T).le
          linarith
        have h9 : |σ| - |t| ≤ |t + σ| := by
          have := abs_sub (t + σ) t
          rw [add_sub_cancel_left] at this
          linarith [abs_sub_comm (t + σ) t]
        linarith [h9, hσlow, h4, h5, ht', hs.pos (T - 1), hs.pos T]
      · have h9 : |t + σ| ≤ |t| + |σ| := abs_add_le _ _
        have h10 := hT0c T hTT
        have : |h| + b * s T ≤ (b + 1) * s T := by linarith
        linarith
    · left
      have h9 : |t + σ| ≤ |t| + |σ| := abs_add_le _ _
      have h10 : b * s T ≤ b * s T0 :=
        mul_le_mul_of_nonneg_left (hs.mono.monotone (by omega)) hb0
      linarith

variable (s) in
/-- `ρ n = sqrt (s (n+1) / s n)`. -/
noncomputable def rho (n : ℕ) : ℝ := Real.sqrt (s (n + 1) / s n)

variable (s) in
/-- The midpoints `t n = s n * ρ n`, the geometric means of `s n` and `s (n+1)`. -/
noncomputable def tt (n : ℕ) : ℝ := s n * rho s n

variable (s) in
/-- The union of the intervals `[t n / 2, 2 t n]`. -/
def Hset : Set ℝ := ⋃ n : ℕ, Icc (tt s n / 2) (2 * tt s n)

lemma rho_pos (hs : Fast s) (n : ℕ) : 0 < rho s n :=
  Real.sqrt_pos.2 (div_pos (hs.pos _) (hs.pos _))

lemma rho_tendsto (hs : Fast s) : Tendsto (rho s) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp hs.ratio

lemma rho_sq (hs : Fast s) (n : ℕ) : s (n + 1) = rho s n ^ 2 * s n := by
  have h : rho s n ^ 2 = s (n + 1) / s n := Real.sq_sqrt (div_pos (hs.pos _) (hs.pos _)).le
  rw [h]
  field_simp [(hs.pos n).ne']

lemma tt_pos (hs : Fast s) (n : ℕ) : 0 < tt s n := mul_pos (hs.pos n) (rho_pos hs n)

lemma Hset_pos (hs : Fast s) : (0 : ℝ) ∉ Hset s := by
  intro h
  obtain ⟨n, hn⟩ := mem_iUnion.1 h
  have := tt_pos hs n
  linarith [hn.1]

/-- Every piece misses all the intervals `[t n / 2, 2 t n]` with large `n`. -/
lemma piece_misses (hs : Fast s) (h : ℝ) (l : List ℝ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ y ∈ Icc (-h) h + sumS s l, y ∉ Icc (tt s n / 2) (2 * tt s n) := by
  obtain ⟨Y0, b, δ, T0, hδ, hb, hy⟩ := size_estimate hs h l
  have e1 : ∀ᶠ n in atTop, 2 * (b + 1) + 1 ≤ rho s n :=
    (rho_tendsto hs).eventually_ge_atTop _
  have e2 : ∀ᶠ n in atTop, 4 / δ + 1 ≤ rho s n := (rho_tendsto hs).eventually_ge_atTop _
  have e3 : ∀ᶠ n in atTop, 2 * Y0 + 1 ≤ s n := by
    obtain ⟨N, hN⟩ := eventually_ge_s hs (2 * Y0 + 1)
    exact eventually_atTop.2 ⟨N, hN⟩
  have e4 : ∀ᶠ n in atTop, 1 ≤ rho s n := (rho_tendsto hs).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨max N T0, fun n hn y hy' hmem => ?_⟩
  obtain ⟨he1, he2, he3, he4⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hn0 : T0 ≤ n := le_trans (le_max_right _ _) hn
  have hsn := hs.pos n
  have hρ := rho_pos hs n
  have htt : tt s n = s n * rho s n := rfl
  have hsucc := rho_sq hs n
  have hhalf : tt s n / 2 ≤ y := hmem.1
  have hy0 : 0 < y := lt_of_lt_of_le (by have := tt_pos hs n; linarith) hhalf
  rw [← abs_of_pos hy0] at hhalf hmem
  rcases hy y hy' with hY | ⟨T, hT0, hTlow, hThigh⟩
  · -- |y| ≤ Y0 < t n / 2
    have : Y0 < tt s n / 2 := by
      rw [htt]
      have h1 := mul_le_mul_of_nonneg_left he4 hsn.le
      linarith
    rw [abs_of_pos hy0] at hY hhalf
    linarith
  · rw [abs_of_pos hy0] at hTlow hThigh hmem hhalf
    by_cases hTn : T ≤ n
    · have h1 : (b + 1) * s T ≤ (b + 1) * s n :=
        mul_le_mul_of_nonneg_left (hs.mono.monotone hTn) (by linarith)
      have : (b + 1) * s n < tt s n / 2 := by
        rw [htt]
        have h2 := mul_le_mul_of_nonneg_right he1 hsn.le
        linarith
      linarith
    · have hTn' : n + 1 ≤ T := by omega
      have h1 : δ / 2 * s (n + 1) ≤ δ / 2 * s T :=
        mul_le_mul_of_nonneg_left (hs.mono.monotone hTn') (by linarith)
      have h2 : 2 * tt s n < δ / 2 * s (n + 1) := by
        rw [hsucc, htt]
        have h3 : 4 / δ + 1 ≤ rho s n := he2
        have h4 : 4 + δ ≤ δ * rho s n := by
          have h5 : 4 / δ ≤ rho s n - 1 := by linarith
          rw [div_le_iff₀ hδ] at h5
          linarith
        have h5 : (4 + δ) * (rho s n * s n) ≤ (δ * rho s n) * (rho s n * s n) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        have h6 := mul_pos (mul_pos hδ hρ) hsn
        linarith
      linarith [hmem.2]

/-- The union `Hset` is closed for the modification. -/
lemma Hset_closed_of (hs : Fast s) {I : Set (Set ℝ)}
    (hI : ∀ J ∈ I, ∃ (h : ℝ) (l : List ℝ), J ⊆ Icc (-h) h + sumS s l) :
    @IsClosed ℝ (tmod I) (Hset s) := by
  refine isClosed_of_closure_subset' fun J hJ => ?_
  obtain ⟨h, l, hJsub⟩ := hI J hJ
  obtain ⟨N, hN⟩ := piece_misses hs h l
  set P : Set ℝ := Icc (-h) h + sumS s l with hP
  have hcl : @IsClosed ℝ bohrTop P := isClosed_piece hs h l
  have hfin : P ∩ Hset s = P ∩ ⋃ n ∈ Finset.range N, Icc (tt s n / 2) (2 * tt s n) := by
    ext y
    simp only [mem_inter_iff, Hset, mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hyP, n, hyn⟩
      refine ⟨hyP, n, ?_, hyn⟩
      by_contra hnN
      exact hN n (not_lt.1 hnN) y hyP hyn
    · rintro ⟨hyP, n, -, hyn⟩
      exact ⟨hyP, n, hyn⟩
  have hcomp : @IsClosed ℝ bohrTop (⋃ n ∈ Finset.range N, Icc (tt s n / 2) (2 * tt s n)) := by
    refine @isClosed_biUnion_finset ℝ ℕ bohrTop _ _ fun n _ => ?_
    have hc : @IsCompact ℝ bohrTop (Icc (tt s n / 2) (2 * tt s n)) := by
      have hid : @Continuous ℝ ℝ usual bohrTop id :=
        continuous_id_iff_le.2 PVGFive.Serving.usual_le_bohr
      have hc0 : @IsCompact ℝ usual (Icc (tt s n / 2) (2 * tt s n)) := isCompact_Icc
      have := @IsCompact.image ℝ ℝ usual bohrTop (Icc (tt s n / 2) (2 * tt s n)) id hc0 hid
      rwa [image_id] at this
    exact @IsCompact.isClosed ℝ bohrTop bohr_t2 _ hc
  have hPH : @IsClosed ℝ bohrTop (P ∩ Hset s) := by
    rw [hfin]
    exact @IsClosed.inter ℝ P _ bohrTop hcl hcomp
  have hmono : @closure ℝ bohrTop (J ∩ Hset s) ⊆ @closure ℝ bohrTop (P ∩ Hset s) :=
    @closure_mono ℝ bohrTop _ _ (inter_subset_inter_left _ hJsub)
  intro x hx
  have := hmono hx
  rw [@IsClosed.closure_eq ℝ bohrTop _ hPH] at this
  exact this.2

lemma Hset_closed (hs : Fast s) : @IsClosed ℝ (tmod (Is s)) (Hset s) :=
  Hset_closed_of hs fun J ⟨h, l, hJ⟩ => ⟨h, l, hJ⟩

/-- `Hset` contains blocks of consecutive integers of every length. -/
lemma Hset_blocks (hs : Fast s) (L : ℕ) :
    ∃ w : ℤ, ∀ k : ℤ, |k| ≤ L → ((w + k : ℤ) : ℝ) ∈ Hset s := by
  have e1 : ∀ᶠ n in atTop, 2 * (L : ℝ) + 2 ≤ tt s n := by
    obtain ⟨N, hN⟩ := eventually_ge_s hs (2 * (L : ℝ) + 2)
    have e2 : ∀ᶠ n in atTop, 1 ≤ rho s n := (rho_tendsto hs).eventually_ge_atTop _
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 e2
    refine eventually_atTop.2 ⟨max N N2, fun n hn => ?_⟩
    have h1 := hN n (le_trans (le_max_left _ _) hn)
    have h2 := hN2 n (le_trans (le_max_right _ _) hn)
    have := hs.pos n
    show _ ≤ s n * rho s n
    have h3 := mul_le_mul_of_nonneg_left h2 this.le
    linarith
  obtain ⟨n, hn⟩ := e1.exists
  set w : ℤ := ⌈tt s n / 2⌉ + L with hw
  refine ⟨w, fun k hk => ?_⟩
  refine mem_iUnion.2 ⟨n, ?_, ?_⟩
  · have hk' := abs_le.1 hk
    have h1 : tt s n / 2 ≤ ⌈tt s n / 2⌉ := Int.le_ceil _
    have h2 : ((w + k : ℤ) : ℝ) = (⌈tt s n / 2⌉ : ℝ) + L + k := by
      rw [hw]; push_cast; ring
    have h3 : (-(L : ℤ) : ℝ) ≤ k := by exact_mod_cast hk'.1
    rw [h2]
    push_cast at h3
    linarith
  · have hk' := abs_le.1 hk
    have h1 : (⌈tt s n / 2⌉ : ℝ) < tt s n / 2 + 1 := Int.ceil_lt_add_one _
    have h2 : ((w + k : ℤ) : ℝ) = (⌈tt s n / 2⌉ : ℝ) + L + k := by
      rw [hw]; push_cast; ring
    have h3 : (k : ℝ) ≤ L := by exact_mod_cast hk'.2
    rw [h2]
    linarith

end Sparse
end PVGFive
