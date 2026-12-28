import LeanCheck.PGEightBinary

/-!
# PGeight, Example `ex:dilationorder`: the order of quantifiers in test (I)

`p 0 < p 1 < ...` odd primes (for instance all of them, `oddPrimes_spec`),
`C = {± p j * p (j+1)}`, `T` = the odd integers outside `C`, `E = (2ℤ ∪ T) \ {0}`.

* `testI_dil`: test (I) holds; for `d ≠ 0` every exception `x` has `d x ∈ F` or
  `d x = ± p j p (j+1)` with `j ≤ |d|`;
* `not_uniform`: no finite set of exceptions works for all odd `d` at once;
* `no_recurring`, `holes_dil`, `testII_dil`: the holes of `E` are `C`, which has no recurring
  difference, so test (II) holds.

The step to the vicinity filter under (S) (Theorem `thm:selectivevicinity`) is not formalized.
-/

set_option autoImplicit false

namespace PG
namespace EightDilation

open PG.EightHoles PG.EightBinary

variable (p : ℕ → ℕ)

/-- `C = {± p j p (j+1)}`. -/
def Cset : Set ℤ :=
  {z : ℤ | ∃ j, z = ((p j * p (j + 1) : ℕ) : ℤ) ∨ z = -((p j * p (j + 1) : ℕ) : ℤ)}

/-- `T`: the odd integers outside `C`. -/
def Tset : Set ℤ := {z : ℤ | Odd z ∧ z ∉ Cset p}

/-- `E = (2ℤ ∪ T) \ {0}`. -/
def Eset : Set ℤ := ({z : ℤ | Even z} ∪ Tset p) \ {0}

/-- The elements `± p j p (j+1)` with `j ≤ N`. -/
noncomputable def Cfin (N : ℕ) : Finset ℤ :=
  (Finset.range (N + 1)).image (fun j => ((p j * p (j + 1) : ℕ) : ℤ)) ∪
    (Finset.range (N + 1)).image (fun j => -((p j * p (j + 1) : ℕ) : ℤ))

theorem mem_Cfin {N j : ℕ} (hj : j ≤ N) {z : ℤ}
    (hz : z = ((p j * p (j + 1) : ℕ) : ℤ) ∨ z = -((p j * p (j + 1) : ℕ) : ℤ)) :
    z ∈ Cfin p N := by
  unfold Cfin
  rcases hz with rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simpa using Nat.lt_succ_of_le hj, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simpa using Nat.lt_succ_of_le hj, rfl⟩)

theorem insert_Eset : insert (0 : ℤ) (Eset p) = {z : ℤ | Even z} ∪ Tset p := by
  ext z
  by_cases hz : z = 0
  · subst hz; simp [Eset]
  · simp [Eset, hz]

variable {p}
variable (hp : ∀ j, (p j).Prime ∧ p j ≠ 2) (hmono : StrictMono p)
include hp hmono

theorem neg_mem_C {z : ℤ} (hz : z ∈ Cset p) : -z ∈ Cset p := by
  obtain ⟨j, h | h⟩ := hz
  · exact ⟨j, Or.inr (by rw [h])⟩
  · exact ⟨j, Or.inl (by rw [h, neg_neg])⟩

theorem odd_of_mem_C {z : ℤ} (hz : z ∈ Cset p) : Odd z := by
  have hodd : ∀ j, Odd (((p j * p (j + 1) : ℕ) : ℤ)) := fun j =>
    (((hp j).1.odd_of_ne_two (hp j).2).mul ((hp (j + 1)).1.odd_of_ne_two (hp (j + 1)).2)).natCast
  obtain ⟨j, h | h⟩ := hz
  · rw [h]; exact hodd j
  · rw [h]; exact (hodd j).neg

theorem holes_dil : holes (Eset p) = Cset p := by
  ext z
  simp only [holes, insert_Eset, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, Tset,
    not_or, not_and, not_not]
  constructor
  · rintro ⟨hev, hT⟩
    exact hT (Int.not_even_iff_odd.mp hev)
  · intro hz
    exact ⟨Int.not_even_iff_odd.mpr (odd_of_mem_C hp hmono hz), fun _ => hz⟩

/-- For `k < j`: `p k p (k+1) + p j ≤ p j p (j+1)`. -/
theorem gapN {k j : ℕ} (h : k < j) : p k * p (k + 1) + p j ≤ p j * p (j + 1) := by
  have h1 : p (k + 1) ≤ p j := hmono.monotone (by omega)
  have h2 : p k + 1 ≤ p (j + 1) := by
    have := hmono h; have := hmono (show j < j + 1 by omega); omega
  calc p k * p (k + 1) + p j ≤ p k * p j + p j := by
        have := Nat.mul_le_mul_left (p k) h1; omega
    _ = p j * (p k + 1) := by ring
    _ ≤ p j * p (j + 1) := Nat.mul_le_mul_left _ h2

theorem gapZ {j k : ℕ} (h : j ≠ k) :
    (j : ℤ) ≤ |((p k * p (k + 1) : ℕ) : ℤ) - ((p j * p (j + 1) : ℕ) : ℤ)| := by
  have hj : j ≤ p j := hmono.id_le j
  rcases Nat.lt_or_gt_of_ne h with hjk | hkj
  · have g := gapN hp hmono hjk
    have hle : p j ≤ p k := hmono.monotone hjk.le
    have : ((p j * p (j + 1) : ℕ) : ℤ) + (j : ℤ) ≤ ((p k * p (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast (by linarith : p j * p (j + 1) + j ≤ p k * p (k + 1))
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have g := gapN hp hmono hkj
    have : ((p k * p (k + 1) : ℕ) : ℤ) + (j : ℤ) ≤ ((p j * p (j + 1) : ℕ) : ℤ) := by
      exact_mod_cast (by linarith : p k * p (k + 1) + j ≤ p j * p (j + 1))
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem index_le_of_mem_C {j : ℕ} : (j : ℤ) ≤ ((p j * p (j + 1) : ℕ) : ℤ) := by
  have hj : j ≤ p j := hmono.id_le j
  have h1 : 1 ≤ p (j + 1) := (hp (j + 1)).1.one_lt.le
  have : j ≤ p j * p (j + 1) := le_trans hj (Nat.le_mul_of_pos_right _ h1)
  exact_mod_cast this

/-- `C` has no recurring difference. -/
theorem no_recurring (δ : ℤ) : ¬ Recurring (Cset p) δ := by
  rintro ⟨hδ, hinf⟩
  apply hinf
  apply (Cfin p δ.natAbs).finite_toSet.subset
  rintro b ⟨⟨j, hb⟩, ⟨k, hk⟩⟩
  apply mem_Cfin p _ hb
  have hjZ : (j : ℤ) ≤ |δ| := by
    have hpos1 : (0 : ℤ) ≤ ((p k * p (k + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
    have hI := index_le_of_mem_C hp hmono (j := j)
    by_cases hjk : j = k
    · subst hjk
      rcases hb with rfl | rfl <;> rcases hk with h | h
      · exact absurd (by linarith) hδ
      · rw [show δ = -2 * ((p j * p (j + 1) : ℕ) : ℤ) by linarith, abs_of_nonpos (by linarith)]
        linarith
      · rw [show δ = 2 * ((p j * p (j + 1) : ℕ) : ℤ) by linarith, abs_of_nonneg (by linarith)]
        linarith
      · exact absurd (by linarith) hδ
    · have g := gapZ hp hmono hjk
      rcases hb with rfl | rfl <;> rcases hk with h | h
      · rwa [show δ = ((p k * p (k + 1) : ℕ) : ℤ) - ((p j * p (j + 1) : ℕ) : ℤ) by linarith]
      · rw [show δ = -(((p k * p (k + 1) : ℕ) : ℤ) + ((p j * p (j + 1) : ℕ) : ℤ)) by linarith,
          abs_neg, abs_of_nonneg (by linarith)]; linarith
      · rw [show δ = ((p k * p (k + 1) : ℕ) : ℤ) + ((p j * p (j + 1) : ℕ) : ℤ) by linarith,
          abs_of_nonneg (by linarith)]; linarith
      · rw [show δ = -(((p k * p (k + 1) : ℕ) : ℤ) - ((p j * p (j + 1) : ℕ) : ℤ)) by linarith,
          abs_neg]; exact g
  have : (j : ℤ) ≤ (δ.natAbs : ℤ) := by rwa [Int.natCast_natAbs]
  exact_mod_cast this

/-- Example `ex:dilationorder` (3): test (II). -/
theorem testII_dil : TestII (Eset p) :=
  testII_of_no_clique (fun _ _ => ⟨0, 1, by norm_num, by
    rw [holes_dil hp hmono]; exact no_recurring hp hmono _⟩)

/-- Example `ex:dilationorder` (1): test (I). -/
theorem testI_dil : TestI (Eset p) := by
  intro d F hF
  by_cases hd : d = 0
  · subst hd
    apply Set.Finite.subset Set.finite_empty
    rintro x ⟨-, hx⟩
    apply hx
    rw [zero_smul]
    exact ⟨Set.mem_insert _ _, fun h0F => (hF h0F).2 rfl⟩
  · apply Set.Finite.subset ((F ∪ Cfin p d.natAbs).finite_toSet.preimage
      (f := fun x : ℤ => d • x) (fun a _ b _ h => by simpa [hd] using h))
    rintro x ⟨hxE, hx⟩
    simp only [Set.mem_preimage, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    by_cases hF' : d • x ∈ F
    · exact Or.inl hF'
    right
    have hA : d * x ∉ {z : ℤ | Even z} ∪ Tset p := by
      rw [← insert_Eset, ← smul_eq_mul]
      exact fun h => hx ⟨h, hF'⟩
    simp only [Set.mem_union, Set.mem_setOf_eq, Tset, not_or, not_and, not_not] at hA
    have hdxodd : Odd (d * x) := Int.not_even_iff_odd.mp hA.1
    have hdxC : d * x ∈ Cset p := hA.2 hdxodd
    have hxodd : Odd x := (Int.odd_mul.mp hdxodd).2
    have hxT : x ∈ Tset p := by
      rcases hxE.1 with h | h
      · exact absurd h (Int.not_even_iff_odd.mpr hxodd)
      · exact h
    obtain ⟨j, hj⟩ := hdxC
    rw [smul_eq_mul]
    apply mem_Cfin p _ hj
    by_cases h1 : d.natAbs = 1
    · exfalso
      rcases Int.natAbs_eq_iff.mp h1 with h | h
      · subst h; exact hxT.2 ⟨j, by simpa using hj⟩
      · subst h
        apply hxT.2
        have : -x ∈ Cset p := ⟨j, by simpa using hj⟩
        simpa using neg_mem_C hp hmono this
    · have hd2 : 2 ≤ d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
      set q := d.natAbs.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ d.natAbs := Nat.minFac_dvd _
      have hqle : q ≤ d.natAbs := Nat.minFac_le (by omega)
      have hdvd : d.natAbs ∣ p j * p (j + 1) := by
        have : (d * x).natAbs = p j * p (j + 1) := by
          rcases hj with h | h <;> rw [h] <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
        rw [← this, Int.natAbs_mul]; exact Dvd.intro _ rfl
      rcases (Nat.Prime.dvd_mul hq).mp (hqd.trans hdvd) with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hq (hp j).1).mp h
        have hjj : j ≤ p j := hmono.id_le j; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq (hp (j + 1)).1).mp h
        have hjj : j ≤ p j := hmono.id_le j
        have := hmono (show j < j + 1 by omega); omega

/-- Example `ex:dilationorder` (2): no finite exceptional set serves all odd `d`. -/
theorem not_uniform (F : Finset ℤ) :
    ∃ t ∈ Tset p, t ∉ F ∧ ∃ d : ℤ, Odd d ∧ d • t ∉ insert (0 : ℤ) (Eset p) := by
  classical
  have hinj : Function.Injective (fun j => ((p j : ℕ) : ℤ)) :=
    fun a b h => hmono.injective (by simpa using h)
  obtain ⟨j, hj⟩ : ∃ j, ((p j : ℕ) : ℤ) ∉ F := by
    by_contra hall
    push_neg at hall
    exact (Set.infinite_range_of_injective hinj)
      (F.finite_toSet.subset (by rintro z ⟨j, rfl⟩; exact hall j))
  have hoddj : Odd ((p j : ℕ) : ℤ) := ((hp j).1.odd_of_ne_two (hp j).2).natCast
  have hT : ((p j : ℕ) : ℤ) ∉ Cset p := by
    rintro ⟨k, h | h⟩
    · have h' : p j = p k * p (k + 1) := by exact_mod_cast h
      have := (hp j).1
      rw [h', Nat.prime_mul_iff] at this
      rcases this with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact absurd h1 (hp (k + 1)).1.one_lt.ne'
      · exact absurd h1 (hp k).1.one_lt.ne'
    · have h0 : (0 : ℤ) ≤ ((p k * p (k + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
      have : (0 : ℤ) < (p j : ℤ) := by exact_mod_cast (hp j).1.pos
      linarith
  refine ⟨(p j : ℤ), ⟨hoddj, hT⟩, hj, (p (j + 1) : ℤ),
    ((hp (j + 1)).1.odd_of_ne_two (hp (j + 1)).2).natCast, ?_⟩
  · have hC : (p (j + 1) : ℤ) • (p j : ℤ) ∈ Cset p :=
      ⟨j, Or.inl (by rw [smul_eq_mul]; push_cast; ring)⟩
    rw [insert_Eset]
    rintro (hev | ⟨-, hT⟩)
    · exact Int.not_even_iff_odd.mpr (odd_of_mem_C hp hmono hC) hev
    · exact hT hC

omit hp hmono in
/-- The odd primes in increasing order satisfy the hypotheses. -/
theorem oddPrimes_spec :
    (∀ j, (Nat.nth (fun n => n.Prime ∧ n ≠ 2) j).Prime ∧ Nat.nth (fun n => n.Prime ∧ n ≠ 2) j ≠ 2) ∧
      StrictMono (Nat.nth (fun n => n.Prime ∧ n ≠ 2)) := by
  have hinf : (setOf fun n => n.Prime ∧ n ≠ 2).Infinite := by
    have := Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    convert this using 1
    ext n; simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]; exact Iff.rfl
  exact ⟨fun j => Nat.nth_mem_of_infinite hinf j, Nat.nth_strictMono hinf⟩

end EightDilation
end PG
