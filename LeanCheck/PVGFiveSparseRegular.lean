import Mathlib
import LeanCheck.PVGFiveSparseGaps

/-!
# The modification for all real coefficients is not regular (Lean check)

`s` as in `PVGFiveSparse` (`Fast s`), `tmod (IsA s A)` the topological modification of the real ideal.

* `occurrence` : for a closed set `F` of the modification with `0 ∉ F`, some interval of
  coefficients has the property that no block of `2 r + 1` consecutive integers around `z`, with
  `z / s n` in the interval and `n` large, lies in `F` (Baire category and precompactness).
* `occurrence'` : the same for an open set `V` that contains an integer, in the form that the block
  meets `V`.
* `syndetic` : for an open set `V` containing an integer there is `r` such that every block of
  `2 r + 1` consecutive integers meets the closure of `V ∩ ℤ`.
* `not_regular` : the modification is not regular.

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

variable {s : ℕ → ℝ} {A : Set ℝ}

/-- The set `A` of coefficients meets every dense open family in every interval (equivalently, `A`
is not meagre in any open interval). -/
def NonMeagreIn (A : Set ℝ) : Prop :=
  ∀ u v : ℝ, u < v → ∀ D : ℕ × ℕ → Set ℝ, (∀ p, IsOpen (D p)) → (∀ p, Dense (D p)) →
    ∃ a ∈ A, a ∈ Ioo u v ∧ ∀ p, a ∈ D p

/-- Translating a piece with coefficients in `A` gives a piece with coefficients in `A`. -/
lemma translate_mem_IsA (x : ℝ) {J : Set ℝ} (hJ : J ∈ IsA s A) : (fun y => x + y) '' J ∈ IsA s A := by
  obtain ⟨h, l, hl, hsub⟩ := hJ
  refine ⟨h + |x|, l, hl, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t, ht, w, hw, rfl⟩ := hsub hy
  refine ⟨x + t, ?_, w, hw, by ring⟩
  have h1 := neg_abs_le x
  have h2 := le_abs_self x
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `F` contains the integers `z - r, …, z + r`. -/
def Blk (F : Set ℝ) (z : ℤ) (r : ℕ) : Prop := ∀ k : ℤ, |k| ≤ r → ((z + k : ℤ) : ℝ) ∈ F

/-- Local occurrence for a closed set of the modification that avoids `0`. -/
lemma occurrence (hs : Fast s) (hAm : NonMeagreIn A) {F : Set ℝ} (hF : @IsClosed ℝ (tmod (IsA s A)) F) (h0 : (0 : ℝ) ∉ F)
    {c d : ℝ} (hcd : c < d) :
    ∃ u v : ℝ, c ≤ u ∧ u < v ∧ v ≤ d ∧ ∃ r N : ℕ, ∀ n, N ≤ n → ∀ z : ℤ, u < z / s n →
      z / s n < v → ¬ Blk F z r := by
  by_contra hcon
  push Not at hcon
  -- the open sets of the Baire argument
  let O : ℕ × ℕ → Set ℝ := fun p =>
    (⋃ n : ℕ, ⋃ (_ : p.2 ≤ n), ⋃ z : ℤ, ⋃ (_ : Blk F z p.1),
      (fun a : ℝ => |a * s n - z|) ⁻¹' Iio (1 / 4)) ∪ (Icc c d)ᶜ
  have hOopen : ∀ p, IsOpen (O p) := by
    intro p
    refine IsOpen.union ?_ isClosed_Icc.isOpen_compl
    refine isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_iUnion fun z =>
      isOpen_iUnion fun _ => ?_
    exact isOpen_Iio.preimage (by fun_prop)
  have hOdense : ∀ p, Dense (O p) := by
    intro p
    rw [dense_iff_inter_open]
    intro W hW hWne
    by_cases hout : (W ∩ (Icc c d)ᶜ).Nonempty
    · obtain ⟨x, hxW, hxc⟩ := hout
      exact ⟨x, hxW, Or.inr hxc⟩
    · have hWsub : W ⊆ Icc c d := by
        by_contra hns
        obtain ⟨x, hx, hxn⟩ := Set.not_subset.1 hns
        exact hout ⟨x, hx, hxn⟩
      obtain ⟨w, hw⟩ := hWne
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW w hw
      have hwI := hWsub hw
      set u : ℝ := max c (w - ε / 2) with hu
      set v : ℝ := min d (w + ε / 2) with hv
      have huv : u < v := by
        rw [hu, hv]
        refine max_lt (lt_min hcd (by linarith [hwI.1])) (lt_min (by linarith [hwI.2]) (by linarith))
      have hcu : c ≤ u := le_max_left _ _
      have hvd : v ≤ d := min_le_left _ _
      obtain ⟨n, hn, z, hz1, hz2, hz3⟩ := hcon u v hcu huv hvd p.1 p.2
      have hsn := hs.pos n
      have hzs : (z : ℝ) = z / s n * s n := by field_simp
      refine ⟨z / s n, ?_, Or.inl ?_⟩
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : w - ε / 2 ≤ u := le_max_right _ _
        have h2 : v ≤ w + ε / 2 := min_le_right _ _
        constructor <;> linarith
      · refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hn, mem_iUnion.2 ⟨z, mem_iUnion.2 ⟨hz3, ?_⟩⟩⟩⟩
        show |z / s n * s n - z| < 1 / 4
        rw [← hzs, sub_self, abs_zero]
        norm_num
  obtain ⟨a, haA, haI, haO⟩ := hAm c d hcd O hOopen hOdense
  have hA : ∀ r N : ℕ, ∃ n, N ≤ n ∧ ∃ z : ℤ, |a * s n - z| < 1 / 4 ∧ Blk F z r := by
    intro r N
    have h1 := haO (r, N)
    rcases h1 with h1 | h1
    · obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      obtain ⟨hNn, h2⟩ := mem_iUnion.1 hn
      obtain ⟨z, h3⟩ := mem_iUnion.1 h2
      obtain ⟨hB, h4⟩ := mem_iUnion.1 h3
      exact ⟨n, hNn, z, h4, hB⟩
    · exact absurd ⟨haI.1.le, haI.2.le⟩ h1
  -- the sequence of integers
  choose nx hnx zx hz using fun p : ℕ × ℕ => hA p.1 p.2
  let next : ℕ → ℕ → ℕ × ℤ := fun n M => (nx (M + 1, n + 1), zx (M + 1, n + 1))
  let st : ℕ → ℕ × ℤ × ℕ := fun j => Nat.rec (motive := fun _ => ℕ × ℤ × ℕ) (0, 0, 0)
    (fun _ q => ((next q.1 q.2.2).1, (next q.1 q.2.2).2, max q.2.2 (next q.1 q.2.2).2.natAbs)) j
  have hst : ∀ j, st (j + 1) = ((next (st j).1 (st j).2.2).1, (next (st j).1 (st j).2.2).2,
      max (st j).2.2 (next (st j).1 (st j).2.2).2.natAbs) := fun j => rfl
  let zz : ℕ → ℝ := fun j => (((st (j + 1)).2.1 : ℤ) : ℝ)
  let nn : ℕ → ℕ := fun j => (st (j + 1)).1
  have hspec : ∀ j, |a * s (nn j) - zz j| < 1 / 4 ∧ Blk F (st (j + 1)).2.1 ((st j).2.2 + 1) := by
    intro j
    have h := hz ((st j).2.2 + 1, (st j).1 + 1)
    exact h
  have hMmono : ∀ i j, i ≤ j → (st i).2.2 ≤ (st j).2.2 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      rw [hst j]
      exact ih.trans (le_max_left _ _)
  have hMge : ∀ i, ((st (i + 1)).2.1).natAbs ≤ (st (i + 1)).2.2 := by
    intro i
    rw [hst i]
    exact le_max_right _ _
  have hdiff : ∀ i l, i < l → zz l - zz i ∈ F := by
    intro i l hil
    have hB := (hspec l).2
    have h1 : ((st (i + 1)).2.1).natAbs ≤ (st l).2.2 :=
      (hMge i).trans (hMmono (i + 1) l hil)
    have h2 : |-(st (i + 1)).2.1| ≤ ((st l).2.2 + 1 : ℕ) := by
      rw [abs_neg]
      have : |(st (i + 1)).2.1| = (((st (i + 1)).2.1).natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [this]
      exact_mod_cast Nat.le_succ_of_le h1
    have h3 := hB (-(st (i + 1)).2.1) h2
    have h4 : (((st (l + 1)).2.1 + -(st (i + 1)).2.1 : ℤ) : ℝ) = zz l - zz i := by
      simp only [zz]
      push_cast
      ring
    rw [h4] at h3
    exact h3
  set P : Set ℝ := Icc (-(1 / 2)) (1 / 2) + sumS s [a, a] with hP
  have hPI : P ∈ IsA s A :=
    ⟨1 / 2, [a, a], by intro x hx; simp at hx; rw [hx]; exact haA, subset_rfl⟩
  have hdiffP : ∀ i l, i < l → zz l - zz i ∈ P := by
    intro i l hil
    have hl := (hspec l).1
    have hi := (hspec i).1
    refine ⟨(zz l - a * s (nn l)) - (zz i - a * s (nn i)), ?_,
      a * s (nn l) + (a * (-s (nn i)) + 0), ?_, by ring⟩
    · rw [abs_lt] at hl hi
      constructor <;> linarith [hl.1, hl.2, hi.1, hi.2]
    · refine ⟨a * s (nn l), ⟨s (nn l), s_mem _, rfl⟩, a * (-s (nn i)) + 0,
        ⟨a * (-s (nn i)), ⟨-s (nn i), Or.inr (Or.inr ⟨nn i, rfl⟩), rfl⟩, 0, rfl, rfl⟩, rfl⟩
  have h0cl : (0 : ℝ) ∈ @closure ℝ bohrTop (P ∩ F) := by
    refine (@mem_closure_iff_nhds ℝ bohrTop _ _).2 fun N hN => ?_
    obtain ⟨i, l, hil, hN'⟩ := bohr_pair zz hN
    exact ⟨zz l - zz i, hN', hdiffP i l hil, hdiff i l hil⟩
  exact h0 (closure_inter_subset hF hPI h0cl)

/-- Translations are continuous for the modification. -/
lemma tr_cont (x : ℝ) : @Continuous ℝ ℝ (tmod (IsA s A)) (tmod (IsA s A)) (fun y => x + y) :=
  continuous_translate (fun x _ h => translate_mem_IsA x h) x

/-- Local occurrence for an open set of the modification that contains an integer. -/
lemma occurrence' (hs : Fast s) (hAm : NonMeagreIn A) {V : Set ℝ} (hV : @IsOpen ℝ (tmod (IsA s A)) V) {x : ℤ}
    (hx : (x : ℝ) ∈ V) {c d : ℝ} (hcd : c < d) :
    ∃ u v : ℝ, c ≤ u ∧ u < v ∧ v ≤ d ∧ ∃ r N : ℕ, ∀ n, N ≤ n → ∀ z : ℤ, u < z / s n →
      z / s n < v → ∃ k : ℤ, |k| ≤ r ∧ ((z + k : ℤ) : ℝ) ∈ V := by
  set V0 : Set ℝ := (fun y : ℝ => (x : ℝ) + y) ⁻¹' V with hV0def
  have hV0 : @IsOpen ℝ (tmod (IsA s A)) V0 :=
    @IsOpen.preimage ℝ ℝ (tmod (IsA s A)) (tmod (IsA s A)) _ (tr_cont (s := s) (A := A) x) V hV
  have hF : @IsClosed ℝ (tmod (IsA s A)) (range (Int.cast : ℤ → ℝ) ∩ V0ᶜ) :=
    @IsClosed.inter ℝ _ _ (tmod (IsA s A)) (isClosed_int _)
      ((@isClosed_compl_iff ℝ (tmod (IsA s A)) V0).2 hV0)
  have h0 : (0 : ℝ) ∉ range (Int.cast : ℤ → ℝ) ∩ V0ᶜ := fun h => h.2 (by simpa [hV0def] using hx)
  obtain ⟨u0, v0, hcu0, hu0v0, hv0d, r, N, hocc⟩ := occurrence hs hAm hF h0 hcd
  set η : ℝ := (v0 - u0) / 3 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  obtain ⟨N2, hN2⟩ := eventually_ge_s hs ((|(x : ℝ)| + 1) / η)
  refine ⟨u0 + η, v0 - η, by linarith, by rw [hη]; linarith, by linarith, r, max N N2,
    fun n hn z hz1 hz2 => ?_⟩
  have hsn := hs.pos n
  have hxs : |(x : ℝ)| / s n < η := by
    have h1 := hN2 n (le_trans (le_max_right _ _) hn)
    rw [div_le_iff₀ hηpos] at h1
    rw [div_lt_iff₀ hsn]
    linarith
  have hxs' : -(η) < (x : ℝ) / s n ∧ (x : ℝ) / s n < η := by
    have h1 : |(x : ℝ) / s n| = |(x : ℝ)| / s n := by rw [abs_div, abs_of_pos hsn]
    have h2 := abs_lt.1 (h1 ▸ hxs : |(x : ℝ) / s n| < η)
    exact h2
  have hzx : ((z - x : ℤ) : ℝ) / s n = z / s n - x / s n := by push_cast; ring
  have hz' : u0 < ((z - x : ℤ) : ℝ) / s n ∧ ((z - x : ℤ) : ℝ) / s n < v0 := by
    rw [hzx]
    constructor <;> linarith [hxs'.1, hxs'.2]
  have hB := hocc n (le_trans (le_max_left _ _) hn) (z - x) hz'.1 hz'.2
  unfold Blk at hB
  push Not at hB
  obtain ⟨k, hk, hkF⟩ := hB
  refine ⟨k, hk, ?_⟩
  by_contra hnot
  apply hkF
  refine ⟨⟨z - x + k, rfl⟩, ?_⟩
  show (((z - x + k : ℤ) : ℝ)) ∉ V0
  intro hmem
  apply hnot
  have : (x : ℝ) + ((z - x + k : ℤ) : ℝ) = ((z + k : ℤ) : ℝ) := by push_cast; ring
  rw [← this]
  exact hmem

/-- Every block of `2 r + 1` consecutive integers meets the closure of `V ∩ ℤ`. -/
lemma syndetic (hs : Fast s) (hAm : NonMeagreIn A) {V : Set ℝ} (hV : @IsOpen ℝ (tmod (IsA s A)) V) {x : ℤ}
    (hx : (x : ℝ) ∈ V) :
    ∃ r : ℕ, ∀ w : ℤ, ∃ k : ℤ, |k| ≤ r ∧
      ((w + k : ℤ) : ℝ) ∈ @closure ℝ (tmod (IsA s A)) (V ∩ range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨u, v, hu1, huv, hv2, r, N, hocc⟩ := occurrence' hs hAm hV hx (c := 1) (d := 2) (by norm_num)
  refine ⟨r, fun w => ?_⟩
  by_contra hno
  push Not at hno
  set C : Set ℝ := @closure ℝ (tmod (IsA s A)) (V ∩ range (Int.cast : ℤ → ℝ)) with hC
  have hCc : @IsClosed ℝ (tmod (IsA s A)) C := @isClosed_closure ℝ (tmod (IsA s A)) _
  set W' : Set ℝ := {y | ∀ k : ℤ, |k| ≤ r → (k : ℝ) + y ∈ Cᶜ} with hW'
  have hW'open : @IsOpen ℝ (tmod (IsA s A)) W' := by
    have : W' = ⋂ k ∈ Finset.Icc (-(r : ℤ)) r, (fun y : ℝ => (k : ℝ) + y) ⁻¹' Cᶜ := by
      ext y
      simp only [hW', mem_setOf_eq, mem_iInter, mem_preimage, Finset.mem_Icc]
      constructor
      · intro h k hk
        exact h k (abs_le.2 hk)
      · intro h k hk
        exact h k (abs_le.1 hk)
    rw [this]
    refine @isOpen_biInter_finset ℝ ℤ (tmod (IsA s A)) _ _ fun k _ => ?_
    exact @IsOpen.preimage ℝ ℝ (tmod (IsA s A)) (tmod (IsA s A)) _ (tr_cont (s := s) (A := A) k) Cᶜ
      ((@isOpen_compl_iff ℝ C (tmod (IsA s A))).2 hCc)
  have hwW : (w : ℝ) ∈ W' := by
    intro k hk
    have h1 : ((w + k : ℤ) : ℝ) ∉ C := hno k hk
    have h2 : (k : ℝ) + w = ((w + k : ℤ) : ℝ) := by push_cast; ring
    show (k : ℝ) + w ∉ C
    rw [h2]
    exact h1
  set η : ℝ := (v - u) / 4 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  obtain ⟨u', v', hu', hu'v', hv', r', N', hocc'⟩ :=
    occurrence' hs hAm hW'open hwW (c := u + η) (d := v - η) (by rw [hη]; linarith)
  obtain ⟨N3, hN3⟩ := eventually_ge_s hs (max (2 / (v' - u')) ((r' + 1) / η))
  set n : ℕ := max (max N N') N3 with hn
  have hsn := hs.pos n
  have hn1 : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn2 : N' ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn3 := hN3 n (le_max_right _ _)
  have hlen : 1 < s n * (v' - u') := by
    have h1 : 2 / (v' - u') ≤ s n := le_trans (le_max_left _ _) hn3
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  have hrs : ((r' : ℝ) + 1) / η ≤ s n := le_trans (le_max_right _ _) hn3
  set z : ℤ := ⌊u' * s n⌋ + 1 with hz
  have hz1 : u' < z / s n := by
    rw [lt_div_iff₀ hsn]
    have := Int.lt_floor_add_one (u' * s n)
    rw [hz]
    push_cast
    linarith
  have hz2 : z / s n < v' := by
    rw [div_lt_iff₀ hsn]
    have := Int.floor_le (u' * s n)
    rw [hz]
    push_cast
    nlinarith
  obtain ⟨k, hk, hkW⟩ := hocc' n hn2 z hz1 hz2
  -- the integer y = z + k
  set y : ℤ := z + k with hy
  have hrs' : (r' : ℝ) / s n < η := by
    rw [div_lt_iff₀ hsn]
    rw [div_le_iff₀ hηpos] at hrs
    linarith
  have hk' : |(k : ℝ)| ≤ r' := by exact_mod_cast hk
  have hys : u < (y : ℝ) / s n ∧ (y : ℝ) / s n < v := by
    have h1 : (y : ℝ) / s n = z / s n + k / s n := by rw [hy]; push_cast; ring
    have h2 : |(k : ℝ) / s n| ≤ r' / s n := by
      rw [abs_div, abs_of_pos hsn]
      exact div_le_div_of_nonneg_right hk' hsn.le
    have h3 := abs_le.1 (h2.trans hrs'.le)
    rw [h1]
    constructor <;> linarith [h3.1, h3.2]
  obtain ⟨k2, hk2, hk2V⟩ := hocc n hn1 y hys.1 hys.2
  have hmemC : ((y + k2 : ℤ) : ℝ) ∈ C :=
    @subset_closure ℝ (tmod (IsA s A)) (V ∩ range (Int.cast : ℤ → ℝ)) _ ⟨hk2V, ⟨y + k2, rfl⟩⟩
  have hyW : (y : ℝ) ∈ W' := hkW
  have := hyW k2 hk2
  apply this
  have h5 : (k2 : ℝ) + y = ((y + k2 : ℤ) : ℝ) := by push_cast; ring
  rw [h5]
  exact hmemC

/-- **The modification for all real coefficients is not regular.** -/
theorem not_regular_A (hs : Fast s) (hAm : NonMeagreIn A) :
    ¬ @RegularSpace ℝ (tmod (IsA s A)) := by
  intro hreg
  have hHopen : @IsOpen ℝ (tmod (IsA s A)) (Hset s)ᶜ :=
    (@isOpen_compl_iff ℝ (Hset s) (tmod (IsA s A))).2 (Hset_closed_of hs fun J ⟨h, l, _, hJ⟩ => ⟨h, l, hJ⟩)
  have h0 : (0 : ℝ) ∈ (Hset s)ᶜ := Hset_pos hs
  have hHnh : (Hset s)ᶜ ∈ @nhds ℝ (tmod (IsA s A)) 0 :=
    @IsOpen.mem_nhds ℝ (tmod (IsA s A)) 0 (Hset s)ᶜ hHopen h0
  obtain ⟨C, ⟨hCn, hCc⟩, hCsub⟩ :=
    ((@closed_nhds_basis ℝ (tmod (IsA s A)) hreg 0).mem_iff).1 hHnh
  obtain ⟨U, hUC, hUo, hU0⟩ := (@mem_nhds_iff ℝ (tmod (IsA s A)) 0 C).1 hCn
  obtain ⟨r, hr⟩ := syndetic hs hAm hUo (x := 0) (by simpa using hU0)
  obtain ⟨w, hw⟩ := Hset_blocks hs r
  obtain ⟨k, hk, hkcl⟩ := hr w
  have hsub : @closure ℝ (tmod (IsA s A)) (U ∩ range (Int.cast : ℤ → ℝ)) ⊆ C :=
    @closure_minimal ℝ (tmod (IsA s A)) _ _ ((inter_subset_left).trans hUC) hCc
  exact hCsub (hsub hkcl) (hw k hk)

/-- The set of all real numbers is not meagre in any interval. -/
lemma nonMeagreIn_univ : NonMeagreIn (Set.univ : Set ℝ) := by
  intro u v huv D hD hdense
  have hd := dense_iInter_of_isOpen hD hdense
  obtain ⟨a, haI, haD⟩ := hd.inter_open_nonempty (Ioo u v) isOpen_Ioo ⟨(u + v) / 2, by
    constructor <;> linarith⟩
  exact ⟨a, mem_univ _, haI, fun p => mem_iInter.1 haD p⟩

lemma Is_eq_IsA_univ : Is s = IsA s (Set.univ : Set ℝ) := by
  ext J
  constructor
  · rintro ⟨h, l, hJ⟩
    exact ⟨h, l, fun _ _ => mem_univ _, hJ⟩
  · rintro ⟨h, l, -, hJ⟩
    exact ⟨h, l, hJ⟩

/-- **The modification for all real coefficients is not regular.** -/
theorem not_regular (hs : Fast s) : ¬ @RegularSpace ℝ (tmod (Is s)) := by
  rw [Is_eq_IsA_univ]
  exact not_regular_A hs nonMeagreIn_univ

end Sparse
end PVGFive
