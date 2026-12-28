import LeanCheck.PGEightBinaryNec
import LeanCheck.PGEightGapGraph

/-!
# PGeight, Corollary `cor:TPhalfgraph`: the sets `T_P`

`P` a set of odd primes, `T_P` the odd integers with a prime factor outside `P`,
`E = (2ℤ ∪ T_P) \ {0}`. We prove:

* `holes_ETP`: the holes of `E` are exactly `C(P)` (the nonzero integers with all prime factors in `P`);
* `testI_ETP`: test (I) holds for `E`;
* `testII_ETP_iff`: test (II) holds iff there are no injective `x i, y j ∈ E` with
  `x i + y j ∈ C(P)` for all `i ≤ j`;
* `testII_ETP_of_U`: property (U) (no recurring difference of `C(P)`) gives test (II);
* `testII_ETP_of_clique_bound`, `testII_ETP_of_mod`: Corollary `cor:gapgraph` (2), (3) for `C(P)`
  itself, as stated in the article.

The step from the tests to the vicinity filter (Theorem `thm:selectivevicinity`, under (S)) is not
formalized here.
-/

set_option autoImplicit false

namespace PG
namespace EightHoles

open PG.EightBinary

/-- `T_P`: the odd integers with a prime factor outside `P`. -/
def TP (P : Set ℕ) : Set ℤ :=
  {z : ℤ | Odd z ∧ ∃ q : ℕ, q.Prime ∧ q ∉ P ∧ (q : ℤ) ∣ z}

/-- `E = (2ℤ ∪ T_P) \ {0}`. -/
def ETP (P : Set ℕ) : Set ℤ := ({z : ℤ | Even z} ∪ TP P) \ {0}

theorem insert_ETP (P : Set ℕ) : insert (0 : ℤ) (ETP P) = {z : ℤ | Even z} ∪ TP P := by
  ext z
  by_cases hz : z = 0
  · subst hz; simp [ETP]
  · simp [ETP, hz]

theorem holes_ETP (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) : holes (ETP P) = CP P := by
  ext z
  simp only [holes, insert_ETP, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, TP, CP,
    not_or, not_and, not_exists]
  constructor
  · rintro ⟨hev, hT⟩
    have hodd : Odd z := Int.not_even_iff_odd.mp hev
    refine ⟨fun h0 => hev (h0 ▸ ⟨0, by simp⟩), fun q hq hdvd => ?_⟩
    by_contra hqP
    exact hT hodd q hq hqP hdvd
  · rintro ⟨hz0, hall⟩
    have hodd : ¬ Even z := by
      rintro ⟨r, hr⟩
      have h2 : ((2 : ℕ) : ℤ) ∣ z := ⟨r, by push_cast; omega⟩
      exact (hP 2 (hall 2 Nat.prime_two h2)).2 rfl
    exact ⟨hodd, fun _ q hq hqP hdvd => hqP (hall q hq hdvd)⟩

/-- Corollary `cor:TPhalfgraph`: test (I). -/
theorem testI_ETP (P : Set ℕ) : TestI (ETP P) := by
  intro d F _
  by_cases hd : d = 0
  · subst hd
    apply Set.Finite.subset (Set.finite_empty)
    rintro x ⟨hxE, hx⟩
    apply hx
    rw [zero_smul]
    refine ⟨Set.mem_insert _ _, fun h0F => ?_⟩
    exact (Set.mem_of_subset_of_mem ‹↑F ⊆ ETP P› h0F).2 rfl
  · apply Set.Finite.subset ((F.finite_toSet).preimage (f := fun x : ℤ => d • x)
      (fun a _ b _ h => by simpa [hd] using h))
    rintro x ⟨hxE, hx⟩
    simp only [Set.mem_preimage]
    by_contra hF
    apply hx
    refine ⟨?_, hF⟩
    rw [insert_ETP]
    rcases Int.even_or_odd x with hxe | hxo
    · left; simpa [smul_eq_mul] using hxe.mul_left d
    · rcases Int.even_or_odd d with hde | hdo
      · left; simpa [smul_eq_mul] using hde.mul_right x
      · right
        have hxT : x ∈ TP P := by
          rcases hxE.1 with h | h
          · exact absurd h (Int.not_even_iff_odd.mpr hxo)
          · exact h
        obtain ⟨-, q, hq, hqP, hdvd⟩ := hxT
        exact ⟨by simpa [smul_eq_mul] using hdo.mul hxo, q, hq, hqP,
          by simpa [smul_eq_mul] using Dvd.dvd.mul_left hdvd d⟩

/-- Corollary `cor:TPhalfgraph`: the test (II) criterion. -/
theorem testII_ETP_iff (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    TestII (ETP P) ↔ ¬ ∃ x y : ℕ → ℤ, Function.Injective x ∧ Function.Injective y ∧
      (∀ i, x i ∈ ETP P) ∧ (∀ j, y j ∈ ETP P) ∧ ∀ i j, i ≤ j → x i + y j ∈ CP P := by
  rw [← holes_ETP P hP]
  rfl

/-- Corollary `cor:TPhalfgraph`: property (U) gives test (II). -/
theorem testII_ETP_of_U (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hU : ∀ δ, ¬ Recurring (CP P) δ) : TestII (ETP P) := by
  by_contra hII
  obtain ⟨x, hx, -, hrec, -⟩ := recurring_of_not_testII hII
  rw [holes_ETP P hP] at hrec
  exact hU _ (hrec 0 1 (by norm_num))

/-- Corollary `cor:gapgraph` (2) with (1) of Proposition `prop:holesgeneral`, for `C(P)`. -/
theorem testII_ETP_of_clique_bound (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (k : ℕ)
    (h : ∀ S : Finset ℤ, IsClique (CP P) S → S.card < k) : TestII (ETP P) :=
  testII_of_clique_bound k (by rwa [holes_ETP P hP])

/-- Corollary `cor:gapgraph` (3), for `C(P)`. -/
theorem testII_ETP_of_mod (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) {n : ℕ} (hn : 0 < n)
    (h : ∀ δ, Recurring (CP P) δ → ¬ (n : ℤ) ∣ δ) : TestII (ETP P) :=
  testII_of_mod hn (by rwa [holes_ETP P hP])

end EightHoles
end PG
