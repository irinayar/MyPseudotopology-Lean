import Mathlib
import LeanCheck.PVGFiveAdherence
import LeanCheck.PVGNotGroupAClosure

/-!
# Section 5 of PVG IV for every sparse sequence (Lean check)

`s n > 0`, strictly increasing, `s (n+1) / s n → ∞`; `S` is the set of the `± s n` and `0` (`Sg`);
`Is` is the ideal of the subsets of the sets `[-h, h] + a₁ S + … + a_k S`, and `IsZ` the same with
integers `a_i`.  The convergence is `xiConv I` for the Bohr topology.

* `far` : the estimate: the numbers `s p₁ - s p₂ + 3^i (s p₃ - s m)` are not `0`, and a member of
  `Is` contains them for finitely many `i` only.
* `Is_isIdeal` : `Is` is an ideal in the sense of `PVGIdeal` (so `xiConv Is` is a pseudotopological
  vector group).
* `modTop_not_continuousAdd` : for every ideal `I ⊆ Is` with the sets used, addition is not
  continuous for the topological modification (`_Is`, `_IsZ`).
* `vicinity_ne_nhds` : some member of the vicinity filter at `0` contains no open set around `0`
  (`_Is`, `_IsZ`).
* `adherence_not_idempotent` : the adherence is not idempotent (`_Is`, `_IsZ`).

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

open Filter Topology Set Pointwise
open scoped Classical

namespace PVGFive
namespace Sparse

open PVG PVG.Q95 PVG.Lac

/-- The hypotheses on the sequence. -/
structure Fast (s : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < s n
  mono : StrictMono s
  ratio : Tendsto (fun k => s (k + 1) / s k) atTop atTop

variable {s : ℕ → ℝ}

lemma Fast.ne (hs : Fast s) : ∀ k, s k ≠ 0 := fun k => (hs.pos k).ne'

lemma Fast.absRatio (hs : Fast s) : Tendsto (fun k => |s (k + 1)| / |s k|) atTop atTop := by
  have h : (fun k => |s (k + 1)| / |s k|) = fun k => s (k + 1) / s k := by
    funext k
    rw [abs_of_pos (hs.pos _), abs_of_pos (hs.pos _)]
  rw [h]
  exact hs.ratio

lemma exists_M (hs : Fast s) (i : ℕ) :
    ∃ M, 2 * i < M ∧ ∀ j, M ≤ j → 27 ^ i * s j ≤ s (j + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.ratio.eventually_ge_atTop ((27 : ℝ) ^ i))
  refine ⟨max N (2 * i + 1), by omega, fun j hj => ?_⟩
  exact (le_div_iff₀ (hs.pos j)).1 (hN j (le_trans (le_max_left _ _) hj))

/-- The index `M_i`. -/
noncomputable def Mi (hs : Fast s) (i : ℕ) : ℕ := (exists_M hs i).choose

lemma two_mul_lt_Mi (hs : Fast s) (i : ℕ) : 2 * i < Mi hs i := (exists_M hs i).choose_spec.1

lemma Mi_spec (hs : Fast s) {i j : ℕ} (hj : Mi hs i ≤ j) : 27 ^ i * s j ≤ s (j + 1) :=
  (exists_M hs i).choose_spec.2 j hj

/-! ### The ideals -/

variable (s) in
/-- `S = {0} ∪ {± s n}`. -/
def Sg : Set ℝ := insert 0 (range s ∪ range (fun n => -s n))

lemma s_mem (n : ℕ) : s n ∈ Sg s := Or.inr (Or.inl ⟨n, rfl⟩)

lemma zero_mem_Sg : (0 : ℝ) ∈ Sg s := Or.inl rfl

variable (s) in
/-- `a₁ S + … + a_k S`. -/
def sumS : List ℝ → Set ℝ
  | [] => {0}
  | a :: l => a • Sg s + sumS l

lemma zero_mem_sumS : ∀ l : List ℝ, (0 : ℝ) ∈ sumS s l
  | [] => rfl
  | a :: l => ⟨0, ⟨0, zero_mem_Sg, by simp⟩, 0, zero_mem_sumS l, by simp⟩

lemma sumS_append : ∀ (l1 l2 : List ℝ), sumS s (l1 ++ l2) = sumS s l1 + sumS s l2
  | [], l2 => by
    simp only [List.nil_append, sumS]
    rw [Set.singleton_zero, zero_add]
  | a :: l1, l2 => by
    simp only [List.cons_append, sumS]
    rw [sumS_append l1 l2, add_assoc]

variable (s) in
/-- The ideal with real coefficients. -/
def Is : Set (Set ℝ) := {A | ∃ (h : ℝ) (l : List ℝ), A ⊆ Icc (-h) h + sumS s l}

variable (s) in
/-- The ideal with integer coefficients. -/
def IsZ : Set (Set ℝ) :=
  {A | ∃ (h : ℝ) (l : List ℝ), (∀ a ∈ l, ∃ k : ℤ, a = k) ∧ A ⊆ Icc (-h) h + sumS s l}

lemma IsZ_sub_Is : ∀ J ∈ IsZ s, J ∈ Is s := by
  rintro J ⟨h, l, -, hJ⟩
  exact ⟨h, l, hJ⟩

/-! ### Representation of the elements and the estimate -/

lemma sum_abs_single (T : Finset ℕ) (p : ℕ) (c : ℝ) :
    ∑ n ∈ T, |(Finsupp.single p c : ℕ →₀ ℝ) n| ≤ |c| := by
  have h : ∀ n, |(Finsupp.single p c : ℕ →₀ ℝ) n| = if p = n then |c| else 0 := by
    intro n
    rw [Finsupp.single_apply]
    split <;> simp
  simp only [h]
  rw [Finset.sum_ite_eq T p (fun _ => |c|)]
  split
  · exact le_rfl
  · exact abs_nonneg c

lemma rep : ∀ (l : List ℝ) (x : ℝ), x ∈ sumS s l →
    ∃ d : ℕ →₀ ℝ, (∀ n, d n ∈ Cset l) ∧ (∀ T : Finset ℕ, ∑ n ∈ T, |d n| ≤ (l.map abs).sum) ∧
      Finsupp.linearCombination ℝ s d = x
  | [], x, hx => by
    have h0 : x = 0 := hx
    refine ⟨0, fun n => ?_, fun T => ?_, ?_⟩
    · simpa using zero_mem_Cset []
    · simp
    · simp [h0]
  | a :: l, x, hx => by
    obtain ⟨u, ⟨σ, hσ, rfl⟩, y, hy, rfl⟩ := hx
    obtain ⟨d, hd, hn, hx⟩ := rep l y hy
    have hb : ((a :: l).map abs).sum = |a| + (l.map abs).sum := by simp
    -- adding a term `c * s m` with `c = ± a`
    have step : ∀ (m : ℕ) (c : ℝ), (c = a ∨ c = -a) →
        ∃ d' : ℕ →₀ ℝ, (∀ n, d' n ∈ Cset (a :: l)) ∧
          (∀ T : Finset ℕ, ∑ n ∈ T, |d' n| ≤ ((a :: l).map abs).sum) ∧
          Finsupp.linearCombination ℝ s d' = c * s m + y := by
      intro m c hc
      refine ⟨Finsupp.single m c + d, fun n => ?_, fun T => ?_, ?_⟩
      · rw [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hmn : m = n
        · rw [if_pos hmn]
          simp only [Cset, Finset.mem_union, Finset.mem_image]
          rcases hc with rfl | rfl
          · exact Or.inl (Or.inr ⟨d n, hd n, by ring⟩)
          · exact Or.inr ⟨d n, hd n, by ring⟩
        · rw [if_neg hmn, zero_add]
          exact Cset_sub a l (hd n)
      · have h1 : ∑ n ∈ T, |(Finsupp.single m c + d) n| ≤
            ∑ n ∈ T, |(Finsupp.single m c : ℕ →₀ ℝ) n| + ∑ n ∈ T, |d n| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun n _ => ?_
          rw [Finsupp.add_apply]
          exact abs_add_le _ _
        have h2 := sum_abs_single T m c
        have h3 : |c| = |a| := by
          rcases hc with rfl | rfl
          · rfl
          · exact abs_neg a
        rw [hb]
        linarith [hn T]
      · rw [map_add, Finsupp.linearCombination_single, hx, smul_eq_mul]
    rcases hσ with h0 | ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨d, fun n => Cset_sub a l (hd n), fun T => ?_, ?_⟩
      · rw [hb]
        linarith [hn T, abs_nonneg a]
      · rw [hx, h0]
        simp
    · obtain ⟨d', h1, h2, h3⟩ := step m a (Or.inl rfl)
      refine ⟨d', h1, h2, ?_⟩
      rw [h3, ← hm]
      simp only [smul_eq_mul]
    · obtain ⟨d', h1, h2, h3⟩ := step m (-a) (Or.inr rfl)
      refine ⟨d', h1, h2, ?_⟩
      rw [h3, ← hm]
      simp only [smul_eq_mul]
      ring

lemma exists_delta (F : Finset ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ F, c ≠ 0 → δ ≤ |c| := by
  induction F using Finset.induction with
  | empty => exact ⟨1, one_pos, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert a F _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases ha : a = 0
    · refine ⟨δ, hδ, fun c hc hc0 => ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact absurd ha hc0
      · exact h c hc hc0
    · refine ⟨min δ |a|, lt_min hδ (abs_pos.2 ha), fun c hc hc0 => ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h c hc hc0)

/-- The numbers of the estimate are not `0`. -/
lemma far_ne (hs : Fast s) {i p1 p2 p3 m : ℕ} (hi : 1 ≤ i) (h1 : p1 < m) (h3 : Mi hs i ≤ p3)
    (h3m : p3 < m) : s p1 - s p2 + 3 ^ i * (s p3 - s m) ≠ 0 := by
  have hm : m - 1 + 1 = m := by omega
  have hj : Mi hs i ≤ m - 1 := by omega
  have h4 := Mi_spec hs hj
  rw [hm] at h4
  have h5 : s p3 ≤ s (m - 1) := hs.mono.monotone (by omega)
  have h27 : (27 : ℝ) ≤ 27 ^ i := by
    calc (27 : ℝ) = 27 ^ 1 := (pow_one _).symm
      _ ≤ 27 ^ i := pow_le_pow_right₀ (by norm_num) hi
  have h3i : (3 : ℝ) ≤ 3 ^ i := by
    calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
      _ ≤ 3 ^ i := pow_le_pow_right₀ (by norm_num) hi
  have h6 : 2 * s p3 ≤ s m := by
    have h7 : 27 * s (m - 1) ≤ 27 ^ i * s (m - 1) :=
      mul_le_mul_of_nonneg_right h27 (hs.pos _).le
    linarith [hs.pos (m - 1)]
  have h8 : s p1 < s m := hs.mono h1
  have h9 : 3 * (s m - s p3) ≤ 3 ^ i * (s m - s p3) :=
    mul_le_mul_of_nonneg_right h3i (by linarith [hs.pos p3])
  have h10 := hs.pos p2
  have h11 := hs.pos m
  have h12 : s p1 - s p2 + 3 ^ i * (s p3 - s m) < 0 := by
    have h13 : 3 ^ i * (s p3 - s m) = -(3 ^ i * (s m - s p3)) := by ring
    rw [h13]
    linarith
  exact h12.ne

/-- A member of `Is` contains the numbers of the estimate for finitely many `i` only. -/
theorem far (hs : Fast s) (h : ℝ) (l : List ℝ) :
    ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∀ p1 p2 p3 m : ℕ, p1 < m → p2 < m → Mi hs i ≤ p3 → p3 < m →
      s p1 - s p2 + 3 ^ i * (s p3 - s m) ∉ Icc (-h) h + sumS s l := by
  obtain ⟨δ, hδ, hmin⟩ := exists_delta (Cset l)
  set b : ℝ := (l.map abs).sum with hb
  have hb0 : 0 ≤ b := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y
  have hs0 := hs.pos 0
  have E1 : ∀ᶠ i : ℕ in atTop, b + δ + 1 ≤ (3 : ℝ) ^ i :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually_ge_atTop _
  have E2 : ∀ᶠ i : ℕ in atTop, (|h| / s 0 + b + 5) / δ ≤ (9 : ℝ) ^ i :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9)).eventually_ge_atTop _
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 (E1.and E2)
  refine ⟨i0, fun i hi p1 p2 p3 m h1 h2 h3 h3m hmem => ?_⟩
  obtain ⟨hc, h9⟩ := hi0 i hi
  set c : ℝ := (3 : ℝ) ^ i with hcdef
  have hc1 : (1 : ℝ) ≤ c := one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ c := le_trans zero_le_one hc1
  obtain ⟨x0, hx0, σ, hσ, hsum⟩ := hmem
  have hx0' : |x0| ≤ |h| := (abs_le.2 ⟨hx0.1, hx0.2⟩).trans (le_abs_self h)
  obtain ⟨d, hd, hn, hlc⟩ := rep l σ hσ
  set f : ℕ →₀ ℝ := Finsupp.single p1 1 - Finsupp.single p2 1 + Finsupp.single p3 c
    - Finsupp.single m c - d with hf
  have hfx : Finsupp.linearCombination ℝ s f = x0 := by
    have hsum' : x0 + σ = s p1 - s p2 + c * (s p3 - s m) := hsum
    rw [hf]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, smul_eq_mul, one_mul, hlc]
    linear_combination -hsum'
  have hfn : ∀ T : Finset ℕ, ∑ n ∈ T, |f n| ≤ 2 + 2 * c + b := by
    intro T
    have h4 : ∑ n ∈ T, |f n| ≤ ∑ n ∈ T, (|(Finsupp.single p1 1 : ℕ →₀ ℝ) n| +
        |(Finsupp.single p2 1 : ℕ →₀ ℝ) n| + |(Finsupp.single p3 c : ℕ →₀ ℝ) n| +
        |(Finsupp.single m c : ℕ →₀ ℝ) n| + |d n|) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [hf]
      simp only [Finsupp.sub_apply, Finsupp.add_apply]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact abs_sub _ _
    simp only [Finset.sum_add_distrib] at h4
    have a1 := sum_abs_single T p1 1
    have a2 := sum_abs_single T p2 1
    have a3 := sum_abs_single T p3 c
    have a4 := sum_abs_single T m c
    rw [abs_one] at a1 a2
    rw [abs_of_nonneg hc0] at a3 a4
    linarith [hn T]
  have hother : ∀ n, m ≤ n → p1 ≠ n ∧ p2 ≠ n ∧ p3 ≠ n := fun n hn' => ⟨by omega, by omega, by omega⟩
  have hdm : |d m| ≤ b := by simpa using hn {m}
  have hfm : f m = -c - d m := by
    obtain ⟨q1, q2, q3⟩ := hother m le_rfl
    rw [hf]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' q1, Finsupp.single_eq_of_ne' q2, Finsupp.single_eq_of_ne' q3]
    ring
  have hfm_ge : δ ≤ |f m| := by
    rw [hfm]
    have h4 : c - b ≤ |-c - d m| := by
      have h5 : -c - d m = -(c + d m) := by ring
      rw [h5, abs_neg]
      have h6 := (abs_le.1 hdm).1
      exact le_trans (by linarith) (le_abs_self _)
    linarith
  have hfm0 : f m ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hfm_ge
    linarith
  have hne : f.support.Nonempty := ⟨m, Finsupp.mem_support_iff.2 hfm0⟩
  set T : ℕ := f.support.max' hne with hT
  have hTmem : T ∈ f.support := f.support.max'_mem hne
  have hmT : m ≤ T := f.support.le_max' m (Finsupp.mem_support_iff.2 hfm0)
  have hfT : δ ≤ |f T| := by
    rcases eq_or_lt_of_le hmT with h4 | h4
    · rw [← h4]
      exact hfm_ge
    · obtain ⟨q1, q2, q3⟩ := hother T hmT
      have q4 : m ≠ T := h4.ne
      have h5 : f T = -d T := by
        rw [hf]
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne' q1,
          Finsupp.single_eq_of_ne' q2, Finsupp.single_eq_of_ne' q3, Finsupp.single_eq_of_ne' q4]
        ring
      have h6 : d T ≠ 0 := by
        intro h7
        exact Finsupp.mem_support_iff.1 hTmem (by rw [h5, h7, neg_zero])
      rw [h5, abs_neg]
      exact hmin _ (hd T) h6
  have hTm1 : T - 1 + 1 = T := by omega
  have hbig : 27 ^ i * s (T - 1) ≤ s T := by
    have hj : Mi hs i ≤ T - 1 := by omega
    have h4 := Mi_spec hs hj
    rwa [hTm1] at h4
  have hsplit : x0 = f T * s T + ∑ n ∈ f.support.erase T, f n * s n := by
    rw [← hfx, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    exact (Finset.add_sum_erase _ (fun n => f n * s n) hTmem).symm
  have hrest : |∑ n ∈ f.support.erase T, f n * s n| ≤ (2 + 2 * c + b) * s (T - 1) := by
    calc |∑ n ∈ f.support.erase T, f n * s n| ≤ ∑ n ∈ f.support.erase T, |f n * s n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ f.support.erase T, |f n| * s (T - 1) := by
          refine Finset.sum_le_sum fun n hn' => ?_
          rw [abs_mul, abs_of_pos (hs.pos n)]
          refine mul_le_mul_of_nonneg_left (hs.mono.monotone ?_) (abs_nonneg _)
          obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hn'
          have h6 : n ≤ T := f.support.le_max' n h5
          omega
      _ = (∑ n ∈ f.support.erase T, |f n|) * s (T - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 + 2 * c + b) * s (T - 1) := mul_le_mul_of_nonneg_right (hfn _) (hs.pos _).le
  have hfirst : δ * (27 ^ i * s (T - 1)) ≤ |f T * s T| := by
    rw [abs_mul, abs_of_pos (hs.pos T)]
    exact mul_le_mul hfT hbig (mul_nonneg (by positivity) (hs.pos _).le) (abs_nonneg _)
  have hlow : δ * (27 ^ i * s (T - 1)) - (2 + 2 * c + b) * s (T - 1) ≤ |x0| := by
    have h4 : |f T * s T| ≤ |x0| + |∑ n ∈ f.support.erase T, f n * s n| := by
      have h5 : f T * s T = x0 - ∑ n ∈ f.support.erase T, f n * s n := by
        rw [hsplit]
        ring
      rw [h5]
      exact abs_sub _ _
    linarith
  have h27 : (27 : ℝ) ^ i = c * 9 ^ i := by
    rw [hcdef, ← mul_pow]
    norm_num
  have h9' : |h| / s 0 + b + 5 ≤ δ * 9 ^ i := by
    have h4 := (div_le_iff₀ hδ).1 h9
    linarith [mul_comm δ ((9 : ℝ) ^ i)]
  have hq : 0 ≤ |h| / s 0 := div_nonneg (abs_nonneg h) hs0.le
  have hcoef : |h| / s 0 + 1 ≤ δ * 27 ^ i - (2 + 2 * c + b) := by
    have h4 : δ * 27 ^ i - (2 + 2 * c + b) = c * (δ * 9 ^ i - 2) - 2 - b := by
      rw [h27]
      ring
    have h5 : δ * 9 ^ i - 2 ≤ c * (δ * 9 ^ i - 2) :=
      le_mul_of_one_le_left (by linarith) hc1
    linarith
  have hfinal : |h| < |x0| := by
    have h4 : (|h| / s 0 + 1) * s 0 ≤ (δ * 27 ^ i - (2 + 2 * c + b)) * s (T - 1) :=
      mul_le_mul hcoef (hs.mono.monotone (Nat.zero_le _)) hs0.le (by linarith)
    have h5 : (|h| / s 0 + 1) * s 0 = |h| + s 0 := by
      field_simp
    have h6 : (δ * 27 ^ i - (2 + 2 * c + b)) * s (T - 1) =
        δ * (27 ^ i * s (T - 1)) - (2 + 2 * c + b) * s (T - 1) := by ring
    linarith
  linarith

/-! ### `Is` is an ideal -/

theorem Is_isIdeal (hs : Fast s) : IsIdeal (Is s) where
  mono := by
    rintro A B ⟨h, l, hA⟩ hBA
    exact ⟨h, l, hBA.trans hA⟩
  union := by
    rintro A B ⟨h1, l1, hA⟩ ⟨h2, l2, hB⟩
    refine ⟨max h1 h2, l1 ++ l2, union_subset (hA.trans ?_) (hB.trans ?_)⟩
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨x, ⟨le_trans (neg_le_neg (le_max_left _ _)) hx.1, hx.2.trans (le_max_left _ _)⟩, y,
        ?_, rfl⟩
      rw [sumS_append]
      exact ⟨y, hy, 0, zero_mem_sumS l2, add_zero y⟩
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨x, ⟨le_trans (neg_le_neg (le_max_right _ _)) hx.1, hx.2.trans (le_max_right _ _)⟩, y,
        ?_, rfl⟩
      rw [sumS_append]
      exact ⟨0, zero_mem_sumS l1, y, hy, zero_add y⟩
  single x := by
    refine ⟨|x|, [], ?_⟩
    rintro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨y, ⟨neg_abs_le y, le_abs_self y⟩, 0, rfl, add_zero y⟩
  ne_univ := by
    rintro ⟨h, l, hu⟩
    obtain ⟨i0, hi0⟩ := far hs h l
    set i := i0 with hi
    set n := Mi hs i with hn
    exact hi0 i le_rfl 0 0 n (n + 1) (by omega) (by omega) le_rfl (by omega) (hu (mem_univ _))
  add := by
    rintro A B ⟨h1, l1, hA⟩ ⟨h2, l2, hB⟩
    refine ⟨h1 + h2, l1 ++ l2, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨x1, hx1, y1, hy1, rfl⟩ := hA ha
    obtain ⟨x2, hx2, y2, hy2, rfl⟩ := hB hb
    refine ⟨x1 + x2, ⟨by linarith [hx1.1, hx2.1], by linarith [hx1.2, hx2.2]⟩, y1 + y2, ?_, by
      ring⟩
    rw [sumS_append]
    exact ⟨y1, hy1, y2, hy2, rfl⟩
  smul := by
    rintro a A ⟨h, l, hA⟩
    have key : ∀ (l : List ℝ), ∀ y ∈ sumS s l, a * y ∈ sumS s (l.map (fun c => a * c)) := by
      intro l
      induction l with
      | nil =>
        intro y hy
        have h0 : y = 0 := hy
        rw [h0, mul_zero]
        exact rfl
      | cons c l ih =>
        rintro _ ⟨u, ⟨σ, hσ, rfl⟩, w, hw, rfl⟩
        refine ⟨(a * c) • σ, ⟨σ, hσ, rfl⟩, a * w, ih w hw, ?_⟩
        simp only [smul_eq_mul]
        ring
    refine ⟨|a| * h, l.map (fun c => a * c), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := hA hz
    have hxh : |x| ≤ h := abs_le.2 ⟨hx.1, hx.2⟩
    have h1 : |a * x| ≤ |a| * h := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hxh (abs_nonneg a)
    refine ⟨a * x, ⟨(abs_le.1 h1).1, (abs_le.1 h1).2⟩, a * y, key l y hy, ?_⟩
    simp only [smul_eq_mul]
    ring

/-! ### The sets used -/

variable (s) in
/-- `{c (s a - s b)}`. -/
def JJ (c : ℝ) : Set ℝ := {z | ∃ a b : ℕ, z = c * (s a - s b)}

lemma JJ_mem_IsZ {c : ℝ} (hc : ∃ k : ℤ, c = k) : JJ s c ∈ IsZ s := by
  refine ⟨0, [c, -c], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hc
    · obtain ⟨k, hk⟩ := hc
      exact ⟨-k, by rw [hk]; push_cast; ring⟩
  · rintro z ⟨a, b, rfl⟩
    refine ⟨0, ⟨by simp, by simp⟩, c * s a + ((-c) * s b + 0), ?_, by ring⟩
    refine ⟨c * s a, ⟨s a, s_mem a, rfl⟩, (-c) * s b + 0, ?_, rfl⟩
    exact ⟨(-c) * s b, ⟨s b, s_mem b, rfl⟩, 0, rfl, rfl⟩

lemma translate_mem_IsZ {c : ℝ} (hc : ∃ k : ℤ, c = k) (a b : ℕ) :
    (fun w => (s a - s b) + w) '' JJ s c ∈ IsZ s := by
  refine ⟨0, [1, -1, c, -c], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact hc
    · obtain ⟨k, hk⟩ := hc
      exact ⟨-k, by rw [hk]; push_cast; ring⟩
  · rintro _ ⟨_, ⟨n, m, rfl⟩, rfl⟩
    refine ⟨0, ⟨by simp, by simp⟩,
      1 * s a + ((-1) * s b + (c * s n + ((-c) * s m + 0))), ?_, by ring⟩
    refine ⟨1 * s a, ⟨s a, s_mem a, rfl⟩, _, ?_, rfl⟩
    refine ⟨(-1) * s b, ⟨s b, s_mem b, rfl⟩, _, ?_, rfl⟩
    refine ⟨c * s n, ⟨s n, s_mem n, rfl⟩, _, ?_, rfl⟩
    exact ⟨(-c) * s m, ⟨s m, s_mem m, rfl⟩, 0, rfl, rfl⟩

lemma pow3_int (i : ℕ) : ∃ k : ℤ, (3 : ℝ) ^ i = k := ⟨3 ^ i, by push_cast; ring⟩

/-- An ideal inside `Is` that has the sets used. -/
structure Uses (s : ℕ → ℝ) (I : Set (Set ℝ)) : Prop where
  sub : ∀ J ∈ I, J ∈ Is s
  diff : ∀ i : ℕ, JJ s (3 ^ i) ∈ I
  trans : ∀ i a b : ℕ, (fun w => (s a - s b) + w) '' JJ s (3 ^ i) ∈ I

lemma Uses.one {I : Set (Set ℝ)} (hI : Uses s I) : JJ s 1 ∈ I := by simpa using hI.diff 0

lemma uses_IsZ : Uses s (IsZ s) :=
  ⟨IsZ_sub_Is, fun i => JJ_mem_IsZ (pow3_int i), fun i a b => translate_mem_IsZ (pow3_int i) a b⟩

lemma uses_Is : Uses s (Is s) :=
  ⟨fun _ h => h, fun i => IsZ_sub_Is _ (JJ_mem_IsZ (pow3_int i)),
    fun i a b => IsZ_sub_Is _ (translate_mem_IsZ (pow3_int i) a b)⟩

/-! ### The modification -/

/-- The open sets of the topological modification, by the closure test. -/
lemma open_iff (I : Set (Set ℝ)) (U : Set ℝ) :
    @IsOpen ℝ (modTop (@xiConv ℝ bohrTop I)) U ↔ ∀ J ∈ I, @closure ℝ bohrTop (J \ U) ∩ U = ∅ :=
  @mem_modTop_iff ℝ _ _ bohrTop bohr_isTopologicalAddGroup bohr_constSMul I U

/-- Local Bohr neighbourhoods inside an open set of the modification. -/
lemma local_nhds {I : Set (Set ℝ)} {V : Set ℝ} (hV : @IsOpen ℝ (modTop (@xiConv ℝ bohrTop I)) V)
    {x : ℝ} (hx : x ∈ V) {J : Set ℝ} (hJ : J ∈ I) :
    ∃ Y : Set K, IsOpen Y ∧ e x ∈ Y ∧ ∀ z ∈ J, e z ∈ Y → z ∈ V := by
  let tB : TopologicalSpace ℝ := bohrTop
  have hcl := (open_iff I V).1 hV J hJ
  have h1 : x ∉ closure (J \ V) := by
    intro h
    have : x ∈ closure (J \ V) ∩ V := ⟨h, hx⟩
    rw [hcl] at this
    exact this
  have h2 : (closure (J \ V))ᶜ ∈ @nhds ℝ bohrTop x := isClosed_closure.isOpen_compl.mem_nhds h1
  rw [nhds_bohr] at h2
  obtain ⟨Y, hY, hYsub⟩ := Filter.mem_comap.1 h2
  obtain ⟨Y', hY'Y, hY'o, hxY'⟩ := mem_nhds_iff.1 hY
  refine ⟨Y', hY'o, hxY', fun z hz hzY => ?_⟩
  by_contra hzV
  exact hYsub (hY'Y hzY) (subset_closure ⟨hz, hzV⟩)

/-! ### The sets `E_i` -/

/-- The index tuples `(k, l, n, m)`. -/
def Pq (hs : Fast s) (i : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  1 ≤ q.1 ∧ q.1 ≤ i ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ i ∧ q.1 ≠ q.2.1 ∧ Mi hs i ≤ q.2.2.1 ∧ q.2.2.1 < q.2.2.2

variable (s) in
/-- The element with index tuple `q`. -/
def Fq (i : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  s (q.2.2.1 - q.1) - s (q.2.2.2 - q.2.1) + 3 ^ i * (s q.2.2.1 - s q.2.2.2)

def EE (hs : Fast s) (i : ℕ) : Set ℝ := Fq s i '' {q | Pq hs i q}

def EA (hs : Fast s) : Set ℝ := {y | ∃ i, 2 ≤ i ∧ y ∈ EE hs i}

lemma e_Fq (i : ℕ) (q : ℕ × ℕ × ℕ × ℕ) :
    e (Fq s i q) = e (s (q.2.2.1 - q.1)) - e (s (q.2.2.2 - q.2.1)) + (3 ^ i : ℝ) • e (s q.2.2.1) -
      (3 ^ i : ℝ) • e (s q.2.2.2) := by
  unfold Fq
  rw [e_add, e_sub, e_mul_sub]
  abel

/-- The Bohr closure of `E_i` is `E_i`. -/
theorem closure_EE (hs : Fast s) {i : ℕ} (hi : 2 ≤ i) {x : ℝ}
    (hx : x ∈ @closure ℝ bohrTop (EE hs i)) : x ∈ EE hs i := by
  classical
  let tB : TopologicalSpace ℝ := bohrTop
  have hind : @Topology.IsInducing ℝ K tB _ e := ⟨rfl⟩
  have hx' : e x ∈ closure (e '' EE hs i) := by
    have := hind.closure_eq_preimage_closure_image (EE hs i)
    rw [this] at hx
    exact hx
  obtain ⟨U, hUmem, hUle⟩ := mem_closure_iff_ultrafilter.1 hx'
  set g : ℕ × ℕ × ℕ × ℕ → K := fun q => e (Fq s i q) with hg
  set s0 : Set (ℕ × ℕ × ℕ × ℕ) := {q | Pq hs i q} with hs0
  have hne : (Filter.comap g (U : Filter K) ⊓ 𝓟 s0).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro W hW
    obtain ⟨t, ht, htW⟩ := Filter.mem_comap.1 hW
    have hmem : t ∩ e '' EE hs i ∈ (U : Filter K) := Filter.inter_mem ht hUmem
    obtain ⟨z, hzt, y, ⟨q, hq, rfl⟩, rfl⟩ := Filter.nonempty_of_mem hmem
    exact ⟨q, htW hzt, hq⟩
  set V : Ultrafilter (ℕ × ℕ × ℕ × ℕ) := Ultrafilter.of (Filter.comap g (U : Filter K) ⊓ 𝓟 s0)
    with hV
  have hVle : (V : Filter (ℕ × ℕ × ℕ × ℕ)) ≤ Filter.comap g (U : Filter K) ⊓ 𝓟 s0 :=
    Ultrafilter.of_le _
  have hPmem : s0 ∈ (V : Filter (ℕ × ℕ × ℕ × ℕ)) :=
    hVle (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have htend : Tendsto g (V : Filter (ℕ × ℕ × ℕ × ℕ)) (𝓝 (e x)) :=
    (Filter.tendsto_iff_comap.2 (hVle.trans inf_le_left)).mono_right hUle
  have hP : ∀ᶠ q in (V : Filter (ℕ × ℕ × ℕ × ℕ)), Pq hs i q := hPmem
  have hExt : ∀ q₀, V = pure q₀ → x ∈ EE hs i := by
    intro q₀ hq₀
    have hP0 : Pq hs i q₀ := by
      have : s0 ∈ ((pure q₀ : Ultrafilter _) : Filter _) := hq₀ ▸ hPmem
      simpa [hs0] using this
    rw [hq₀, Ultrafilter.coe_pure] at htend
    have h1 : g q₀ = e x :=
      tendsto_nhds_unique ((tendsto_pure_pure g q₀).mono_right (pure_le_nhds _)) htend
    exact ⟨q₀, hP0, e_injective' h1⟩
  obtain ⟨k₀, hk⟩ := const_of_bdd V (fun q => q.1) i (hP.mono fun q hq => hq.2.1)
  obtain ⟨l₀, hl⟩ := const_of_bdd V (fun q => q.2.1) i (hP.mono fun q hq => hq.2.2.2.1)
  obtain ⟨q1, ⟨hq1k, hq1l⟩, hq1P⟩ := ((hk.and hl).and hP).exists
  obtain ⟨hk1, hki, hl1, hli, hkl, hMn, hnm⟩ := hq1P
  have hk1' : 1 ≤ k₀ := by rw [← hq1k]; exact hk1
  have hl1' : 1 ≤ l₀ := by rw [← hq1l]; exact hl1
  have hkl' : k₀ ≠ l₀ := by rw [← hq1k, ← hq1l]; exact hkl
  set Z1 : Ultrafilter ℕ := V.map (fun q => q.2.2.1) with hZ1
  set Z2 : Ultrafilter ℕ := V.map (fun q => q.2.2.2) with hZ2
  by_cases hZ2f : Free Z2
  swap
  · obtain ⟨m₀, hm₀⟩ := not_free_iff hZ2f
    have hm : ∀ᶠ q in (V : Filter (ℕ × ℕ × ℕ × ℕ)), q.2.2.2 = m₀ := by
      have h1 : ({m₀} : Set ℕ) ∈ ((Z2 : Ultrafilter ℕ) : Filter ℕ) := by
        rw [hm₀]; exact Filter.mem_pure.2 rfl
      rw [hZ2, Ultrafilter.coe_map, Filter.mem_map] at h1
      exact h1
    set T : Set (ℕ × ℕ × ℕ × ℕ) := (fun n => (k₀, l₀, n, m₀)) '' Set.Iic m₀ with hT
    have hTmem : T ∈ (V : Filter (ℕ × ℕ × ℕ × ℕ)) := by
      filter_upwards [hk, hl, hm, hP] with q h1 h2 h3 h4
      refine ⟨q.2.2.1, ?_, ?_⟩
      · simp only [Set.mem_Iic]
        have := h4.2.2.2.2.2.2
        omega
      · show (k₀, l₀, q.2.2.1, m₀) = q
        rw [← h1, ← h2, ← h3]
    obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem ((Set.finite_Iic m₀).image _) hTmem
    exact hExt a ha
  set c : ℝ := 3 ^ i with hc
  have hc3 : 3 ≤ c := by
    calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
      _ ≤ 3 ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
  have hEq : ∀ᶠ q in (V : Filter (ℕ × ℕ × ℕ × ℕ)), g q = e (s (q.2.2.1 - k₀)) -
      e (s (q.2.2.2 - l₀)) + c • e (s q.2.2.1) - c • e (s q.2.2.2) := by
    filter_upwards [hk, hl] with q h1 h2
    show e (Fq s i q) = _
    rw [e_Fq, h1, h2]
  have T1 := tendsto_e_comp s V (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 - k₀)
  have T2 := tendsto_e_comp s V (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 - l₀)
  have T3 := tendsto_e_comp s V (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1)
  have T4 := tendsto_e_comp s V (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2)
  have hsm : ∀ κ : K, Tendsto (fun κ' : K => c • κ') (𝓝 κ) (𝓝 (c • κ)) :=
    fun κ => (continuous_smul_const c).tendsto κ
  have Tlim := ((T1.sub T2).add ((hsm _).comp T3)).sub ((hsm _).comp T4)
  have huniq := tendsto_nhds_unique (htend.congr' hEq) Tlim
  have hL1 : V.map (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 - k₀) = shiftU k₀ Z1 :=
    (shiftU_map V (fun q => q.2.2.1) k₀).symm
  have hL2 : V.map (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 - l₀) = shiftU l₀ Z2 :=
    (shiftU_map V (fun q => q.2.2.2) l₀).symm
  rw [hL1, hL2] at huniq
  have huniq' : e x = L s (shiftU k₀ Z1) - L s (shiftU l₀ Z2) + c • L s Z1 - c • L s Z2 :=
    huniq
  by_cases hZ1f : Free Z1
  · exfalso
    have hA : Free (shiftU k₀ Z1) := shiftU_free hZ1f k₀
    have hB : Free (shiftU l₀ Z2) := shiftU_free hZ2f l₀
    have h4 : (1 : ℝ) • L s (shiftU k₀ Z1) + (-1 : ℝ) • L s (shiftU l₀ Z2) + c • L s Z1 +
        (-c) • L s Z2 = e x := by
      rw [huniq']
      have one_smul' : ∀ y : K, (1 : ℝ) • y = y := fun y => one_smul ℝ y
      have neg_smul' : ∀ (a : ℝ) (y : K), (-a) • y = -(a • y) := fun a y => neg_smul a y
      simp only [one_smul', neg_smul']
      abel
    have h5 := indep4y s hs.ne hs.absRatio _ _ _ _ hA hB hZ1f hZ2f 1 (-1) c (-c) x h4
    have hAC : shiftU k₀ Z1 ≠ Z1 := shiftU_ne hZ1f hk1'
    by_cases hCD : Z1 = Z2
    · have hAB : shiftU k₀ Z1 ≠ shiftU l₀ Z2 := by rw [← hCD]; exact shiftU_inj hZ1f hkl'
      have hAD : shiftU k₀ Z1 ≠ Z2 := by rw [← hCD]; exact hAC
      have := h5 (shiftU k₀ Z1) (by simp)
      rw [if_pos rfl, if_neg hAB, if_neg hAC, if_neg hAD] at this
      norm_num at this
    · have := h5 Z1 (by simp)
      rw [if_neg hAC.symm, if_pos rfl, if_neg hCD] at this
      by_cases hCB : Z1 = shiftU l₀ Z2
      · rw [if_pos hCB] at this
        linarith
      · rw [if_neg hCB] at this
        linarith
  · exfalso
    obtain ⟨n₀, hn₀⟩ := not_free_iff hZ1f
    have hL1' : L s (shiftU k₀ Z1) = e (s (n₀ - k₀)) := by
      rw [hn₀]
      unfold shiftU
      rw [Ultrafilter.map_pure, L_pure]
    have hL3' : L s Z1 = e (s n₀) := by rw [hn₀, L_pure]
    rw [hL1', hL3'] at huniq'
    have key : L s (shiftU l₀ Z2) + c • L s Z2 = e (s (n₀ - k₀) + c * s n₀ - x) := by
      rw [e_comb, huniq']
      abel
    have hne : shiftU l₀ Z2 ≠ Z2 := shiftU_ne hZ2f hl1'
    have hWi : Function.Injective (![shiftU l₀ Z2, Z2] : Fin 2 → Ultrafilter ℕ) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
      · exact absurd hab hne
      · exact absurd hab.symm hne
    have hWf : ∀ j, Free ((![shiftU l₀ Z2, Z2] : Fin 2 → Ultrafilter ℕ) j) := by
      intro j
      fin_cases j
      · exact shiftU_free hZ2f l₀
      · exact hZ2f
    exact independence s hs.ne hs.absRatio ![shiftU l₀ Z2, Z2] hWi hWf ![1, c]
      ⟨0, by simp⟩ (s (n₀ - k₀) + c * s n₀ - x) (by simpa [Fin.sum_univ_two] using key)

lemma Fq_ne_zero (hs : Fast s) {i : ℕ} (hi : 1 ≤ i) {q : ℕ × ℕ × ℕ × ℕ} (hq : Pq hs i q) :
    Fq s i q ≠ 0 := by
  obtain ⟨hk1, hki, hl1, hli, hkl, hMn, hnm⟩ := hq
  have := two_mul_lt_Mi hs i
  exact far_ne hs hi (by omega) hMn hnm

lemma zero_notMem_EA (hs : Fast s) : (0 : ℝ) ∉ EA hs := by
  rintro ⟨i, hi, q, hq, h0⟩
  exact Fq_ne_zero hs (by omega) hq h0

/-- The complement of the union of the `E_i` is open for the modification. -/
lemma EA_compl_open (hs : Fast s) {I : Set (Set ℝ)} (hI : ∀ J ∈ I, J ∈ Is s) :
    @IsOpen ℝ (modTop (@xiConv ℝ bohrTop I)) (EA hs)ᶜ := by
  refine (open_iff I _).2 fun J hJ => ?_
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx1, hx2⟩
  refine hx2 ?_
  let tB : TopologicalSpace ℝ := bohrTop
  obtain ⟨h, l, hJsub⟩ := hI J hJ
  obtain ⟨i0, hi0⟩ := far hs h l
  have hsub : J \ (EA hs)ᶜ ⊆ ⋃ j : Fin i0, EE hs (j.1 + 2) := by
    rintro y ⟨hyJ, hyE⟩
    have hyE' : y ∈ EA hs := by simpa using hyE
    obtain ⟨i, hi2, q, hq, rfl⟩ := hyE'
    have hlt : i < i0 := by
      by_contra hge
      obtain ⟨hk1, hki, hl1, hli, hkl, hMn, hnm⟩ := hq
      have := two_mul_lt_Mi hs i
      exact hi0 i (not_lt.1 hge) (q.2.2.1 - q.1) (q.2.2.2 - q.2.1) q.2.2.1 q.2.2.2 (by omega)
        (by omega) hMn hnm (hJsub hyJ)
    refine mem_iUnion.2 ⟨⟨i - 2, by omega⟩, ?_⟩
    have h2 : i - 2 + 2 = i := by omega
    show Fq s i q ∈ EE hs (i - 2 + 2)
    rw [h2]
    exact ⟨q, hq, rfl⟩
  have h1 : closure (J \ (EA hs)ᶜ) ⊆ ⋃ j : Fin i0, EE hs (j.1 + 2) := by
    calc closure (J \ (EA hs)ᶜ) ⊆ closure (⋃ j : Fin i0, EE hs (j.1 + 2)) := closure_mono hsub
      _ = ⋃ j : Fin i0, closure (EE hs (j.1 + 2)) := closure_iUnion_of_finite _
      _ ⊆ ⋃ j : Fin i0, EE hs (j.1 + 2) :=
        iUnion_mono fun j y hy => closure_EE hs (by omega) hy
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h1 hx1)
  exact ⟨j.1 + 2, by omega, hj⟩

/-- Addition is not continuous for the topological modification. -/
theorem modTop_not_continuousAdd (hs : Fast s) {I : Set (Set ℝ)} (hI : Uses s I) :
    ¬ @ContinuousAdd ℝ (modTop (@xiConv ℝ bohrTop I)) _ := by
  intro hca
  letI τ : TopologicalSpace ℝ := modTop (@xiConv ℝ bohrTop I)
  have hU : IsOpen (EA hs)ᶜ := EA_compl_open hs hI.sub
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 + p.2) := hca.continuous_add
  have hpre := hcont.isOpen_preimage _ hU
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' (EA hs)ᶜ := by
    simpa using zero_notMem_EA hs
  obtain ⟨V1, V2, hV1, hV2, h01, h02, hsub⟩ := isOpen_prod_iff.1 hpre 0 0 h00
  set V : Set ℝ := V1 ∩ V2 with hVdef
  have hVopen : IsOpen V := hV1.inter hV2
  have h0V : (0 : ℝ) ∈ V := ⟨h01, h02⟩
  have hVV : ∀ u ∈ V, ∀ w ∈ V, u + w ∈ (EA hs)ᶜ := fun u hu w hw =>
    hsub (Set.mk_mem_prod hu.1 hw.2)
  obtain ⟨W0, hW0⟩ : ∃ W0 : Ultrafilter ℕ, Free W0 :=
    ⟨Ultrafilter.of Filter.cofinite, Ultrafilter.of_le _⟩
  set p : ℕ → K := fun k => L s (shiftU k W0) with hp
  obtain ⟨Y0, hY0, h0Y0, hY0V⟩ := local_nhds hVopen h0V hI.one
  rw [e_zero] at h0Y0
  obtain ⟨κ, hκ⟩ := exists_clusterPt_of_compactSpace (Filter.map p atTop)
  have hsub0 : ∃ V1 ∈ 𝓝 κ, ∀ a ∈ V1, ∀ c ∈ V1, a - c ∈ Y0 := by
    have h1 : Tendsto (fun q : K × K => q.1 - q.2) (𝓝 (κ, κ)) (𝓝 (κ - κ)) :=
      continuous_sub.tendsto (κ, κ)
    rw [sub_self] at h1
    have h2 := h1 (hY0.mem_nhds h0Y0)
    rw [nhds_prod_eq, Filter.mem_map, mem_prod_self_iff] at h2
    obtain ⟨V1, hV1, hV1sub⟩ := h2
    exact ⟨V1, hV1, fun a ha c hc => hV1sub (Set.mk_mem_prod ha hc)⟩
  obtain ⟨Vk, hVk, hVkY⟩ := hsub0
  have hfreq : ∃ᶠ j in atTop, p j ∈ Vk := (mapClusterPt_iff_frequently.1 hκ) Vk hVk
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨k, hk1, hkV⟩ := hfreq 1
  obtain ⟨l, hl, hlV⟩ := hfreq (k + 1)
  have hl1 : 1 ≤ l := by omega
  have hkl : k ≠ l := by omega
  have hpkl : p k - p l ∈ Y0 := hVkY _ hkV _ hlV
  set i : ℕ := max (max k l) 2 with hi
  have hi2 : 2 ≤ i := le_max_right _ _
  have hki : k ≤ i := le_trans (le_max_left _ _) (le_max_left _ _)
  have hli : l ≤ i := le_trans (le_max_right _ _) (le_max_left _ _)
  set c : ℝ := 3 ^ i with hc
  obtain ⟨Yi, hYi, h0Yi, hYiV⟩ := local_nhds hVopen h0V (hI.diff i)
  rw [e_zero] at h0Yi
  have hpl : ∀ l' : ℕ, Tendsto (fun m => e (s (m - l'))) (W0 : Filter ℕ) (𝓝 (p l')) :=
    fun l' => tendsto_e_comp s W0 (fun m => m - l')
  have hL3 : Tendsto (fun m => e (s m)) (W0 : Filter ℕ) (𝓝 (L s W0)) := tendsto_L s W0
  have hsm : ∀ κ : K, Tendsto (fun κ' : K => c • κ') (𝓝 κ) (𝓝 (c • κ)) :=
    fun κ => (continuous_smul_const c).tendsto κ
  have hB1 : ∀ᶠ n in (W0 : Filter ℕ), e (s (n - k)) - p l ∈ Y0 :=
    ((hpl k).sub_const (p l)).eventually (hY0.mem_nhds hpkl)
  have hB2 : ∀ᶠ n in (W0 : Filter ℕ), c • e (s n) - c • L s W0 ∈ Yi := by
    have h1 := ((hsm _).comp hL3).sub_const (c • L s W0)
    rw [sub_self] at h1
    exact h1.eventually (hYi.mem_nhds h0Yi)
  have hB3 : ∀ᶠ n in (W0 : Filter ℕ), Mi hs i ≤ n := by
    refine hW0 (Filter.mem_cofinite.2 ((Set.finite_Iio (Mi hs i)).subset ?_))
    intro n hn
    simpa using hn
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hB1.and hB2).and hB3).exists
  have hC1 : ∀ᶠ m in (W0 : Filter ℕ), e (s (n - k)) - e (s (m - l)) ∈ Y0 :=
    ((tendsto_const_nhds (x := e (s (n - k)))).sub (hpl l)).eventually (hY0.mem_nhds hn1)
  have hC2 : ∀ᶠ m in (W0 : Filter ℕ), c • e (s n) - c • e (s m) ∈ Yi :=
    ((tendsto_const_nhds (x := c • e (s n))).sub ((hsm _).comp hL3)).eventually (hYi.mem_nhds hn2)
  have hC3 : ∀ᶠ m in (W0 : Filter ℕ), n < m := by
    refine hW0 (Filter.mem_cofinite.2 ((Set.finite_Iic n).subset ?_))
    intro m hm
    simpa using hm
  obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := ((hC1.and hC2).and hC3).exists
  have hu : s (n - k) - s (m - l) ∈ V := by
    have h1 : s (n - k) - s (m - l) ∈ JJ s 1 := ⟨n - k, m - l, by rw [one_mul]⟩
    refine hY0V _ h1 ?_
    rw [e_sub]
    exact hm1
  have hw : c * (s n - s m) ∈ V := by
    have h1 : c * (s n - s m) ∈ JJ s c := ⟨n, m, rfl⟩
    refine hYiV _ h1 ?_
    rw [e_mul_sub]
    exact hm2
  have hyE : s (n - k) - s (m - l) + c * (s n - s m) ∈ EA hs :=
    ⟨i, hi2, (k, l, n, m), ⟨hk1, hki, hl1, hli, hkl, hn3, hm3⟩, rfl⟩
  exact hVV _ hu _ hw hyE

theorem modTop_not_topAddGroup (hs : Fast s) {I : Set (Set ℝ)} (hI : Uses s I) :
    ¬ @IsTopologicalAddGroup ℝ (modTop (@xiConv ℝ bohrTop I)) _ := by
  intro h
  exact modTop_not_continuousAdd hs hI
    (@IsTopologicalAddGroup.toContinuousAdd ℝ (modTop (@xiConv ℝ bohrTop I)) _ h)

/-! ### The vicinity filter and the adherence -/

/-- `s p - s q + 3^p (s n - s m)`. -/
def Cp (hs : Fast s) (p q : ℕ) : Set ℝ :=
  {y | ∃ n m : ℕ, Mi hs p ≤ n ∧ n < m ∧ y = s p - s q + 3 ^ p * (s n - s m)}

/-- The set whose complement lies in the vicinity filter. -/
def Cv (hs : Fast s) : Set ℝ := {y | ∃ p q : ℕ, q < p ∧ y ∈ Cp hs p q}

/-- `0` is not in the Bohr closure of one of the sets `Cp`. -/
lemma zero_notMem_closure_Cp (hs : Fast s) {p q : ℕ} (hqp : q < p) :
    (0 : ℝ) ∉ @closure ℝ bohrTop (Cp hs p q) := by
  classical
  intro h0
  let tB : TopologicalSpace ℝ := bohrTop
  have hind : @Topology.IsInducing ℝ K tB _ e := ⟨rfl⟩
  have hx' : e 0 ∈ closure (e '' Cp hs p q) := by
    have := hind.closure_eq_preimage_closure_image (Cp hs p q)
    rw [this] at h0
    exact h0
  obtain ⟨U, hUmem, hUle⟩ := mem_closure_iff_ultrafilter.1 hx'
  set u : ℝ := s p - s q with hu
  set c : ℝ := 3 ^ p with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu0 : u ≠ 0 := (sub_pos.2 (hs.mono hqp)).ne'
  set g : ℕ × ℕ → K := fun r => e (u + c * (s r.1 - s r.2)) with hg
  set s0 : Set (ℕ × ℕ) := {r | Mi hs p ≤ r.1 ∧ r.1 < r.2} with hs0
  have hne : (Filter.comap g (U : Filter K) ⊓ 𝓟 s0).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro W hW
    obtain ⟨t, ht, htW⟩ := Filter.mem_comap.1 hW
    have hmem : t ∩ e '' Cp hs p q ∈ (U : Filter K) := Filter.inter_mem ht hUmem
    obtain ⟨z, hzt, y, hyC, rfl⟩ := Filter.nonempty_of_mem hmem
    obtain ⟨n, m, hn, hnm, rfl⟩ := hyC
    exact ⟨(n, m), htW hzt, hn, hnm⟩
  set V : Ultrafilter (ℕ × ℕ) := Ultrafilter.of (Filter.comap g (U : Filter K) ⊓ 𝓟 s0) with hV
  have hVle : (V : Filter (ℕ × ℕ)) ≤ Filter.comap g (U : Filter K) ⊓ 𝓟 s0 := Ultrafilter.of_le _
  have hPmem : s0 ∈ (V : Filter (ℕ × ℕ)) :=
    hVle (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have htend : Tendsto g (V : Filter (ℕ × ℕ)) (𝓝 (e 0)) :=
    (Filter.tendsto_iff_comap.2 (hVle.trans inf_le_left)).mono_right hUle
  have hP : ∀ᶠ r in (V : Filter (ℕ × ℕ)), Mi hs p ≤ r.1 ∧ r.1 < r.2 := hPmem
  have hmain : ∀ n m : ℕ, Mi hs p ≤ n → n < m → u + c * (s n - s m) ≠ 0 := by
    intro n m hn hnm
    have hp1 : 1 ≤ p := by omega
    have := two_mul_lt_Mi hs p
    exact far_ne hs (i := p) (p1 := p) (p2 := q) (p3 := n) (m := m) hp1 (by omega) hn hnm
  set Z1 : Ultrafilter ℕ := V.map (fun r => r.1) with hZ1
  set Z2 : Ultrafilter ℕ := V.map (fun r => r.2) with hZ2
  by_cases hZ2f : Free Z2
  swap
  · obtain ⟨m0, hm0⟩ := not_free_iff hZ2f
    have hm : ∀ᶠ r in (V : Filter (ℕ × ℕ)), r.2 = m0 := by
      have h1 : ({m0} : Set ℕ) ∈ ((Z2 : Ultrafilter ℕ) : Filter ℕ) := by
        rw [hm0]; exact Filter.mem_pure.2 rfl
      rw [hZ2, Ultrafilter.coe_map, Filter.mem_map] at h1
      exact h1
    set T : Set (ℕ × ℕ) := (fun n => (n, m0)) '' Set.Iic m0 with hT
    have hTmem : T ∈ (V : Filter (ℕ × ℕ)) := by
      filter_upwards [hm, hP] with r h1 h2
      refine ⟨r.1, ?_, ?_⟩
      · simp only [Set.mem_Iic]
        omega
      · show (r.1, m0) = r
        rw [← h1]
    obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem ((Set.finite_Iic m0).image _) hTmem
    have hPa : Mi hs p ≤ a.1 ∧ a.1 < a.2 := by
      have : s0 ∈ ((pure a : Ultrafilter _) : Filter _) := ha ▸ hPmem
      simpa [hs0] using this
    rw [ha, Ultrafilter.coe_pure] at htend
    have h1 : g a = e 0 :=
      tendsto_nhds_unique ((tendsto_pure_pure g a).mono_right (pure_le_nhds _)) htend
    exact hmain a.1 a.2 hPa.1 hPa.2 (e_injective' h1)
  have h2 : Tendsto (fun r : ℕ × ℕ => e (s r.2)) (V : Filter (ℕ × ℕ)) (𝓝 (L s Z2)) := by
    have h := tendsto_L s Z2
    rw [hZ2, Ultrafilter.coe_map, tendsto_map'_iff] at h
    exact h
  have h1 : Tendsto (fun r : ℕ × ℕ => e (s r.1)) (V : Filter (ℕ × ℕ)) (𝓝 (L s Z1)) := by
    have h := tendsto_L s Z1
    rw [hZ1, Ultrafilter.coe_map, tendsto_map'_iff] at h
    exact h
  have hlim : e u + c • L s Z1 - c • L s Z2 = 0 := by
    have h3 : Tendsto g (V : Filter (ℕ × ℕ)) (𝓝 (e u + c • L s Z1 - c • L s Z2)) := by
      have h4 : g = fun r : ℕ × ℕ => e u + c • e (s r.1) - c • e (s r.2) := by
        funext r
        have h5 : u + c * (s r.1 - s r.2) = u + c * s r.1 - c * s r.2 := by ring
        simp only [hg]
        rw [h5, e_sub, e_add, ← smul_e, ← smul_e]
      rw [h4]
      exact (tendsto_const_nhds.add (((continuous_smul_const c).tendsto _).comp h1)).sub
        (((continuous_smul_const c).tendsto _).comp h2)
    have h6 := tendsto_nhds_unique h3 htend
    rwa [e_zero] at h6
  have hneg : e (-u) = -e u := by
    have h := e_sub 0 u
    rwa [zero_sub, e_zero, zero_sub] at h
  have hns : ∀ κ : K, (-c) • κ = -(c • κ) := fun κ => neg_smul c κ
  have hrel : c • L s Z1 + (-c) • L s Z2 = e (-u) := by
    rw [hneg, hns, ← sub_eq_add_neg]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← hlim]
    abel
  have h00 : ∀ κ : K, (0 : ℝ) • κ = 0 := fun κ => zero_smul ℝ κ
  by_cases hZ1f : Free Z1
  · by_cases heq : Z1 = Z2
    · rw [heq] at hrel
      have h0 : c • L s Z2 + (-c) • L s Z2 = 0 := by
        rw [hns, add_neg_cancel]
      rw [h0] at hrel
      have h7 : e (-u) = e 0 := by rw [← hrel, e_zero]
      exact hu0 (neg_eq_zero.1 (e_injective' h7))
    · have h8 := indep4y s hs.ne hs.absRatio Z1 Z2 Z1 Z1 hZ1f hZ2f hZ1f hZ1f c (-c) 0 0 (-u)
        (by rw [h00, add_zero, add_zero]; exact hrel) Z1 (by simp)
      simp [heq] at h8
      exact hc0 h8
  · obtain ⟨a, ha⟩ := not_free_iff hZ1f
    rw [ha, L_pure] at hrel
    have h9 : (-c) • L s Z2 = e (-u - c * s a) := by
      rw [e_sub, ← smul_e, ← hrel]
      abel
    have h8 := indep4y s hs.ne hs.absRatio Z2 Z2 Z2 Z2 hZ2f hZ2f hZ2f hZ2f (-c) 0 0 0
      (-u - c * s a) (by rw [h00, add_zero, add_zero, add_zero]; exact h9) Z2 (by simp)
    simp at h8
    exact hc0 h8

/-- The adherence of `X` for the ideal `I`. -/
def adhr (I : Set (Set ℝ)) (X : Set ℝ) : Set ℝ := ⋃ J ∈ I, @closure ℝ bohrTop (J ∩ X)

lemma zero_notMem_closure_inter (hs : Fast s) {J : Set ℝ} (hJ : J ∈ Is s) :
    (0 : ℝ) ∉ @closure ℝ bohrTop (J ∩ Cv hs) := by
  classical
  let tB : TopologicalSpace ℝ := bohrTop
  intro h
  obtain ⟨h0, l, hJsub⟩ := hJ
  obtain ⟨i0, hi0⟩ := far hs h0 l
  have hsub : J ∩ Cv hs ⊆ ⋃ p : Fin i0, ⋃ q : Fin p.1, Cp hs p.1 q.1 := by
    rintro y ⟨hyJ, p, q, hqp, n, m, hn, hnm, rfl⟩
    have hlt : p < i0 := by
      by_contra hge
      have := two_mul_lt_Mi hs p
      exact hi0 p (not_lt.1 hge) p q n m (by omega) (by omega) hn hnm (hJsub hyJ)
    exact mem_iUnion.2 ⟨⟨p, hlt⟩, mem_iUnion.2 ⟨⟨q, hqp⟩, n, m, hn, hnm, rfl⟩⟩
  have h3 := closure_mono hsub h
  rw [closure_iUnion_of_finite] at h3
  obtain ⟨p, hp⟩ := mem_iUnion.1 h3
  rw [closure_iUnion_of_finite] at hp
  obtain ⟨q, hq⟩ := mem_iUnion.1 hp
  exact zero_notMem_closure_Cp hs q.2 hq

/-- Every `s p - s q` with `q < p` is adherent to `Cv` through one translated piece. -/
lemma sub_mem_adhr (hs : Fast s) {I : Set (Set ℝ)} (hI : Uses s I) {p q : ℕ} (hqp : q < p) :
    s p - s q ∈ adhr I (Cv hs) := by
  classical
  let tB : TopologicalSpace ℝ := bohrTop
  set u : ℝ := s p - s q with hu
  refine mem_iUnion₂.2 ⟨_, hI.trans p p q, mem_closure_iff_nhds.2 fun N hN => ?_⟩
  rw [nhds_bohr] at hN
  obtain ⟨Y, hY, hYN⟩ := Filter.mem_comap.1 hN
  have hY' : (fun z : K => e u + z) ⁻¹' Y ∈ 𝓝 (0 : K) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hY)
  obtain ⟨n, m, hn, hnm, hnmY⟩ := close_pair (fun k => (3 ^ p : ℝ) • e (s k)) hY' (Mi hs p)
  set w : ℝ := 3 ^ p * (s n - s m) with hw
  have hwJ : w ∈ JJ s (3 ^ p) := ⟨n, m, rfl⟩
  have hy : e (u + w) ∈ Y := by
    have h3 : e (u + w) = e u + ((3 ^ p : ℝ) • e (s n) - (3 ^ p : ℝ) • e (s m)) := by
      rw [e_add, hw, e_mul_sub]
    rw [h3]
    exact hnmY
  exact ⟨u + w, hYN hy, ⟨w, hwJ, rfl⟩, p, q, hqp, n, m, hn, hnm, rfl⟩

/-- Two terms of the sequence with a difference in a Bohr neighbourhood of `0`. -/
lemma exists_small_sub {N : Set ℝ} (hN : N ∈ @nhds ℝ bohrTop 0) :
    ∃ q p : ℕ, q < p ∧ s p - s q ∈ N := by
  rw [nhds_bohr, e_zero] at hN
  obtain ⟨Y, hY, hYN⟩ := Filter.mem_comap.1 hN
  have hneg : (fun z : K => -z) ⁻¹' Y ∈ 𝓝 (0 : K) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_zero])
  obtain ⟨q, p, -, hqp, hpq⟩ := close_pair (fun k => e (s k)) hneg 0
  refine ⟨q, p, hqp, hYN ?_⟩
  have h3 : e (s p - s q) = -(e (s q) - e (s p)) := by rw [e_sub, neg_sub]
  show e (s p - s q) ∈ Y
  rw [h3]
  exact hpq

/-- The adherence is not idempotent. -/
theorem adherence_not_idempotent (hs : Fast s) {I : Set (Set ℝ)} (hI : Uses s I) :
    (0 : ℝ) ∉ adhr I (Cv hs) ∧ (0 : ℝ) ∈ adhr I (adhr I (Cv hs)) := by
  classical
  let tB : TopologicalSpace ℝ := bohrTop
  constructor
  · intro h
    obtain ⟨J, hJ, h⟩ := mem_iUnion₂.1 h
    exact zero_notMem_closure_inter hs (hI.sub J hJ) h
  · refine mem_iUnion₂.2 ⟨_, hI.one, mem_closure_iff_nhds.2 fun N hN => ?_⟩
    obtain ⟨q, p, hqp, hN'⟩ := exists_small_sub (s := s) hN
    exact ⟨s p - s q, hN', ⟨p, q, by rw [one_mul]⟩, sub_mem_adhr hs hI hqp⟩

/-- Some member of the vicinity filter at `0` contains no set that is open around `0` for the
modification. -/
theorem vicinity_ne_nhds (hs : Fast s) {I : Set (Set ℝ)} (hI : Uses s I) :
    ∃ A : Set ℝ, (∀ F : Filter ℝ, @xiConv ℝ bohrTop I F 0 → A ∈ F) ∧
      ∀ V : Set ℝ, @IsOpen ℝ (modTop (@xiConv ℝ bohrTop I)) V → (0 : ℝ) ∈ V → ¬ V ⊆ A := by
  classical
  let tB : TopologicalSpace ℝ := bohrTop
  refine ⟨(Cv hs)ᶜ, fun F hF => ?_, fun V hV h0V hVA => ?_⟩
  · obtain ⟨hB, J, hJF, hJ⟩ := hF
    have h1 := zero_notMem_closure_inter hs (hI.sub J hJ)
    have h2 : (closure (J ∩ Cv hs))ᶜ ∈ @nhds ℝ bohrTop 0 :=
      isClosed_closure.isOpen_compl.mem_nhds h1
    refine Filter.mem_of_superset (Filter.inter_mem (hB h2) hJF) fun x hx hxC => ?_
    exact hx.1 (subset_closure ⟨hx.2, hxC⟩)
  · obtain ⟨Y0, hY0, h0Y0, hY0V⟩ := local_nhds hV h0V hI.one
    have hN0 : e ⁻¹' Y0 ∈ @nhds ℝ bohrTop 0 := by
      rw [nhds_bohr]
      exact Filter.preimage_mem_comap (hY0.mem_nhds h0Y0)
    obtain ⟨q, p, hqp, hN'⟩ := exists_small_sub (s := s) hN0
    set u : ℝ := s p - s q with hu
    have huV : u ∈ V := hY0V u ⟨p, q, by rw [one_mul]⟩ hN'
    obtain ⟨Y1, hY1, h0Y1, hY1V⟩ := local_nhds hV huV (hI.trans p p q)
    have hY1' : (fun z : K => e u + z) ⁻¹' Y1 ∈ 𝓝 (0 : K) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hY1.mem_nhds h0Y1)
    obtain ⟨n, m, hn, hnm, hnmY⟩ := close_pair (fun k => (3 ^ p : ℝ) • e (s k)) hY1' (Mi hs p)
    set w : ℝ := 3 ^ p * (s n - s m) with hw
    have hwJ : w ∈ JJ s (3 ^ p) := ⟨n, m, rfl⟩
    have hy1 : e (u + w) ∈ Y1 := by
      have h3 : e (u + w) = e u + ((3 ^ p : ℝ) • e (s n) - (3 ^ p : ℝ) • e (s m)) := by
        rw [e_add, hw, e_mul_sub]
      rw [h3]
      exact hnmY
    have hyV : u + w ∈ V := hY1V (u + w) ⟨w, hwJ, rfl⟩ hy1
    have hyC : u + w ∈ Cv hs := ⟨p, q, hqp, n, m, hn, hnm, rfl⟩
    exact hVA hyV hyC

/-! ### The two ideals -/

theorem modTop_not_topAddGroup_Is (hs : Fast s) :
    ¬ @IsTopologicalAddGroup ℝ (modTop (@xiConv ℝ bohrTop (Is s))) _ :=
  modTop_not_topAddGroup hs uses_Is

theorem modTop_not_topAddGroup_IsZ (hs : Fast s) :
    ¬ @IsTopologicalAddGroup ℝ (modTop (@xiConv ℝ bohrTop (IsZ s))) _ :=
  modTop_not_topAddGroup hs uses_IsZ

theorem vicinity_ne_nhds_Is (hs : Fast s) :
    ∃ A : Set ℝ, (∀ F : Filter ℝ, @xiConv ℝ bohrTop (Is s) F 0 → A ∈ F) ∧
      ∀ V : Set ℝ, @IsOpen ℝ (modTop (@xiConv ℝ bohrTop (Is s))) V → (0 : ℝ) ∈ V → ¬ V ⊆ A :=
  vicinity_ne_nhds hs uses_Is

theorem vicinity_ne_nhds_IsZ (hs : Fast s) :
    ∃ A : Set ℝ, (∀ F : Filter ℝ, @xiConv ℝ bohrTop (IsZ s) F 0 → A ∈ F) ∧
      ∀ V : Set ℝ, @IsOpen ℝ (modTop (@xiConv ℝ bohrTop (IsZ s))) V → (0 : ℝ) ∈ V → ¬ V ⊆ A :=
  vicinity_ne_nhds hs uses_IsZ

theorem adherence_not_idempotent_Is (hs : Fast s) :
    (0 : ℝ) ∉ adhr (Is s) (Cv hs) ∧ (0 : ℝ) ∈ adhr (Is s) (adhr (Is s) (Cv hs)) :=
  adherence_not_idempotent hs uses_Is

theorem adherence_not_idempotent_IsZ (hs : Fast s) :
    (0 : ℝ) ∉ adhr (IsZ s) (Cv hs) ∧ (0 : ℝ) ∈ adhr (IsZ s) (adhr (IsZ s) (Cv hs)) :=
  adherence_not_idempotent hs uses_IsZ

end Sparse
end PVGFive
