import Mathlib

/-!
# PVG IV: the colour test `D^*` is not the closure in general

For a sequence `s : ℕ → ℝ` the set `Dstar s E` consists of the real numbers `x` such that for
every finite colouring `χ : ℕ → Fin r`, every `N` and every `ε > 0` there are a finite list of
triples `(c, n, m)` with `c` a nonzero integer and `n, m ≥ N` of the same colour, and a point
`d ∈ E`, with `|d - x - ∑ c (s n - s m)| < ε`.

* `Dstar_zero_of_int`: if all `s n` are integers, then `Dstar s {0} = {0}`.
* `Dstar_zero_of_linearIndependent`: if the `s n` are linearly independent over `ℚ`,
  then `Dstar s {0} = univ`.

This is Proposition `prop:colourfails` of PVG IV (PVGfive).
-/

open Set

namespace PVGFive
namespace Colour

/-- One term `c * (s n - s m)` of the colour test. -/
def term (s : ℕ → ℝ) (p : ℤ × ℕ × ℕ) : ℝ := (p.1 : ℝ) * (s p.2.1 - s p.2.2)

/-- The colour test `D^*` with integer coefficients. -/
def Dstar (s : ℕ → ℝ) (E : Set ℝ) : Set ℝ :=
  {x | ∀ (r : ℕ) (χ : ℕ → Fin r) (N : ℕ) (ε : ℝ), 0 < ε →
    ∃ l : List (ℤ × ℕ × ℕ), ∃ d ∈ E,
      (∀ p ∈ l, p.1 ≠ 0 ∧ N ≤ p.2.1 ∧ N ≤ p.2.2 ∧ χ p.2.1 = χ p.2.2) ∧
      |d - x - (l.map (term s)).sum| < ε}

lemma zero_mem_Dstar (s : ℕ → ℝ) : (0 : ℝ) ∈ Dstar s {0} := by
  intro r χ N ε hε
  exact ⟨[], 0, rfl, by simp, by simpa using hε⟩

/-! ## Integer sequences -/

/-- If all differences in the list are divisible by `q`, so is the sum. -/
lemma sum_dvd (s : ℕ → ℝ) (z : ℕ → ℤ) (hz : ∀ n, s n = z n) (q : ℤ) :
    ∀ l : List (ℤ × ℕ × ℕ), (∀ p ∈ l, q ∣ z p.2.1 - z p.2.2) →
      ∃ w : ℤ, (l.map (term s)).sum = (q : ℝ) * w
  | [], _ => ⟨0, by simp⟩
  | p :: l, h => by
    obtain ⟨w, hw⟩ := sum_dvd s z hz q l (fun p hp => h p (List.mem_cons_of_mem _ hp))
    obtain ⟨k, hk⟩ := h p List.mem_cons_self
    refine ⟨p.1 * k + w, ?_⟩
    have hk' : (z p.2.1 : ℝ) - z p.2.2 = q * k := by exact_mod_cast hk
    simp only [List.map_cons, List.sum_cons, hw, term, hz, hk']
    push_cast
    ring

/-- **Integer sequences:** the colour test gives nothing new on `{0}`. -/
theorem Dstar_zero_of_int {s : ℕ → ℝ} (z : ℕ → ℤ) (hz : ∀ n, s n = z n) :
    Dstar s {0} = {0} := by
  ext x
  refine ⟨fun hx => ?_, fun hx => by rw [mem_singleton_iff.1 hx]; exact zero_mem_Dstar s⟩
  rw [mem_singleton_iff]
  by_contra hx0
  have hax : 0 < |x| := abs_pos.2 hx0
  set q : ℕ := ⌈|x|⌉₊ + 1 with hq
  have hq0 : 0 < q := Nat.succ_pos _
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq0
  have hxq : |x| + 1 ≤ (q : ℝ) := by
    have := Nat.le_ceil (|x|)
    rw [hq]; push_cast; linarith
  let χ : ℕ → Fin q := fun n => ⟨(z n % (q : ℤ)).toNat, by
    have h1 : 0 ≤ z n % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
    have h2 : z n % (q : ℤ) < q := Int.emod_lt_of_pos _ hqZ
    omega⟩
  obtain ⟨l, d, hd, hl, hlt⟩ := hx q χ 0 (min 1 |x|) (lt_min one_pos hax)
  rw [mem_singleton_iff] at hd
  subst hd
  have hdiv : ∀ p ∈ l, (q : ℤ) ∣ z p.2.1 - z p.2.2 := by
    intro p hp
    have hc := (hl p hp).2.2.2
    simp only [χ, Fin.mk.injEq] at hc
    have h1 : 0 ≤ z p.2.1 % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
    have h2 : 0 ≤ z p.2.2 % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
    have he : z p.2.1 % (q : ℤ) = z p.2.2 % (q : ℤ) := by omega
    exact Int.ModEq.dvd (he.symm : z p.2.2 ≡ z p.2.1 [ZMOD q])
  obtain ⟨w, hw⟩ := sum_dvd s z hz q l hdiv
  rw [hw, Int.cast_natCast] at hlt
  rcases eq_or_ne w 0 with rfl | hw0
  · simp only [Int.cast_zero, mul_zero, sub_zero, zero_sub, abs_neg] at hlt
    exact absurd hlt (not_lt.2 (min_le_right _ _))
  · have hw1 : (1 : ℝ) ≤ |(w : ℝ)| := by
      have : (1 : ℤ) ≤ |w| := Int.one_le_abs hw0
      exact_mod_cast this
    have h3 : |(q : ℝ) * w| - |x| ≤ |0 - x - (q : ℝ) * w| := by
      have h := abs_sub_abs_le_abs_sub ((q : ℝ) * w) (-x)
      rw [abs_neg] at h
      have e : (0 : ℝ) - x - q * w = -((q : ℝ) * w - (-x)) := by ring
      rw [e, abs_neg]
      exact h
    have h4 : (q : ℝ) ≤ |(q : ℝ) * w| := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast hq0 : (0 : ℝ) < q)]
      have : (0 : ℝ) ≤ q := by positivity
      calc (q : ℝ) = q * 1 := by ring
        _ ≤ q * |(w : ℝ)| := mul_le_mul_of_nonneg_left hw1 this
    have : (1 : ℝ) ≤ |0 - x - (q : ℝ) * w| := by linarith
    linarith [min_le_left (1 : ℝ) |x|]

/-! ## Rationally independent sequences -/

/-- Dropping the triples with coefficient `0` does not change the sum. -/
lemma sum_filter (s : ℕ → ℝ) :
    ∀ l : List (ℤ × ℕ × ℕ),
      ((l.filter (fun p => p.1 ≠ 0)).map (term s)).sum = (l.map (term s)).sum
  | [] => rfl
  | p :: l => by
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, sum_filter s l]
    · rename_i h
      have hp : p.1 = 0 := by simpa using h
      rw [List.map_cons, List.sum_cons, sum_filter s l]
      simp [term, hp]

/-- Four increasing indices of one colour, all at least `N`. -/
lemma four_same_colour {r : ℕ} (χ : ℕ → Fin r) (N : ℕ) :
    ∃ a b c d : ℕ, N ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
      χ b = χ a ∧ χ c = χ a ∧ χ d = χ a := by
  have hex : ∃ y : Fin r, {n | N ≤ n ∧ χ n = y}.Infinite := by
    by_contra h
    have hfin : (⋃ y : Fin r, {n | N ≤ n ∧ χ n = y}).Finite :=
      Set.finite_iUnion (fun y => Set.not_infinite.1 (fun hi => h ⟨y, hi⟩))
    apply Set.Ici_infinite N (hfin.subset ?_)
    intro n hn
    exact Set.mem_iUnion.2 ⟨χ n, hn, rfl⟩
  obtain ⟨y, hA⟩ := hex
  obtain ⟨a, ⟨haN, hay⟩, -⟩ := hA.exists_gt N
  obtain ⟨b, ⟨-, hby⟩, hab⟩ := hA.exists_gt a
  obtain ⟨c, ⟨-, hcy⟩, hbc⟩ := hA.exists_gt b
  obtain ⟨d, ⟨-, hdy⟩, hcd⟩ := hA.exists_gt c
  exact ⟨a, b, c, d, haN, hab, hbc, hcd, by rw [hby, hay], by rw [hcy, hay], by rw [hdy, hay]⟩

/-- **Rationally independent sequences:** the colour test gives all of `ℝ` on `{0}`. -/
theorem Dstar_zero_of_linearIndependent {s : ℕ → ℝ} (hs : LinearIndependent ℚ s) :
    Dstar s {0} = univ := by
  refine eq_univ_of_forall fun x => ?_
  intro r χ N ε hε
  obtain ⟨a, b, c, d, haN, hab, hbc, hcd, hb, hc, hd⟩ := four_same_colour χ N
  set u := s b - s a with hu
  set v := s d - s c with hv
  have hinj : Function.Injective ![a, b, c, d] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have hli := Fintype.linearIndependent_iff.1 (hs.comp _ hinj)
  have hirr : Irrational (u / v) := by
    rintro ⟨q, hq⟩
    have hv0 : v ≠ 0 := by
      intro h0
      have := hli ![0, 0, -1, 1] (by
        simp [Fin.sum_univ_four, Rat.smul_def] <;> linarith [h0]) 3
      simp at this
    have huv : u = q * v := by rw [hq, div_mul_cancel₀ u hv0]
    rw [hu, hv] at huv
    have := hli ![-1, 1, q, -q] (by
      simp [Fin.sum_univ_four, Rat.smul_def] <;> linarith [huv]) 0
    simp at this
  have hdense := dense_addSubgroupClosure_pair_iff.2 hirr
  obtain ⟨y, hy1, hy2⟩ := Metric.dense_iff.1 hdense (-x) ε hε
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hy2
  let l0 : List (ℤ × ℕ × ℕ) := [(m, b, a), (n, d, c)]
  refine ⟨l0.filter (fun p => p.1 ≠ 0), 0, rfl, ?_, ?_⟩
  · intro p hp
    rw [List.mem_filter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hp2' : p.1 ≠ 0 := by simpa using hp2
    simp only [l0, List.mem_cons, List.not_mem_nil, or_false] at hp1
    rcases hp1 with rfl | rfl
    · exact ⟨hp2', by simp; omega, by simpa using haN, by simpa using hb⟩
    · exact ⟨hp2', by simp; omega, by simp; omega, by simpa using hd.trans hc.symm⟩
  · rw [sum_filter]
    have hsum : (l0.map (term s)).sum = y := by
      simp only [l0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term, add_zero]
      rw [← hmn, hu, hv]
      simp [zsmul_eq_mul]
    rw [hsum]
    rw [Metric.mem_ball, Real.dist_eq] at hy1
    have e : (0 : ℝ) - x - y = -(y - -x) := by ring
    rw [e, abs_neg]
    exact hy1

/-! ## Factorials -/

/-- **Integer sequences, factorials:** if all `s n` are distinct integers, then `0` passes the
colour test for the set of factorials `j!`, `j ≥ 2`. (The article shows that `0` is not in the Bohr
closure of this set; that part is not formalized.) -/
theorem zero_mem_Dstar_factorial {s : ℕ → ℝ} (z : ℕ → ℤ) (hz : ∀ n, s n = z n)
    (hinj : Function.Injective z) :
    (0 : ℝ) ∈ Dstar s {x | ∃ j : ℕ, 2 ≤ j ∧ x = (j.factorial : ℝ)} := by
  intro r χ N ε hε
  obtain ⟨a, b, -, -, haN, hab, -, -, hb, -, -⟩ := four_same_colour χ N
  set δ : ℤ := z b - z a with hδ
  have hδ0 : δ ≠ 0 := fun h0 => (ne_of_gt hab) (hinj (sub_eq_zero.1 h0))
  set j : ℕ := max 2 δ.natAbs with hj
  have hdvdN : δ.natAbs ∣ j.factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.2 hδ0) (le_max_right _ _)
  have hdvd : δ ∣ (j.factorial : ℤ) :=
    Int.natAbs_dvd.1 (by exact_mod_cast hdvdN)
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact (Nat.factorial_ne_zero j) (by exact_mod_cast hc)
  refine ⟨[(c, b, a)], (j.factorial : ℝ), ⟨j, le_max_left _ _, rfl⟩, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hc0, le_trans haN hab.le, haN, hb⟩
  · have hcR : (j.factorial : ℝ) = (δ : ℝ) * c := by exact_mod_cast hc
    have e : (j.factorial : ℝ) - 0 - ([(c, b, a)].map (term s)).sum = 0 := by
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [term]
      rw [hz b, hz a, hcR, hδ]
      push_cast
      ring
    rw [e, abs_zero]
    exact hε

end Colour
end PVGFive
