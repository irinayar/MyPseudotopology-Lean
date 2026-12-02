import Mathlib

/-!
# PVGthree, Section 6.4: `𝒢_q = 𝒢_{q^r}`

For a real `q` let `G_q = {0} ∪ {±q^n : n ≥ 0}`, and let `𝒢_q` be the family of the subsets of the pieces
`[-m, m] + a_1 G_q + ⋯ + a_k G_q` (`m`, `k` natural numbers, `a_i` real).

* `InIdeal q A` says that `A ∈ 𝒢_q`.
* `ideal_pow_iff`: for a positive integer `r`, `A ∈ 𝒢_q ↔ A ∈ 𝒢_{q^r}`. This is part (c) of Theorem 6.6
  of the article (there `q > 1`; the formal statement does not need it).
* `ideal_pow_iff_gt`: the same, with the hypothesis `1 < q` of the article.
* `Icc_inIdeal`: the family is not empty of sets: every bounded interval belongs to it.

Not formalized: parts (a) and (b) of Theorem 6.6.
-/

namespace PVG
namespace Three

/-- `G_q = {0} ∪ {±q^n : n ≥ 0}`. -/
def Gq (q : ℝ) : Set ℝ := {x | x = 0 ∨ ∃ n : ℕ, x = q ^ n ∨ x = -(q ^ n)}

/-- `A ∈ 𝒢_q`: `A ⊆ [-m, m] + a_1 G_q + ⋯ + a_k G_q` for some `m`, `k` and real `a_i`. -/
def InIdeal (q : ℝ) (A : Set ℝ) : Prop :=
  ∃ (m k : ℕ) (a : Fin k → ℝ), ∀ x ∈ A, ∃ (y : ℝ) (g : Fin k → ℝ),
    |y| ≤ m ∧ (∀ i, g i ∈ Gq q) ∧ x = y + ∑ i, a i * g i

lemma Gq_pow_subset {q : ℝ} {r : ℕ} {g : ℝ} (hg : g ∈ Gq (q ^ r)) : g ∈ Gq q := by
  rcases hg with h | ⟨n, h | h⟩
  · exact Or.inl h
  · exact Or.inr ⟨r * n, Or.inl (by rw [h, pow_mul])⟩
  · exact Or.inr ⟨r * n, Or.inr (by rw [h, pow_mul])⟩

lemma Gq_decomp {q : ℝ} {r : ℕ} (hr : 1 ≤ r) {g : ℝ} (hg : g ∈ Gq q) :
    ∃ j : ℕ, j < r ∧ ∃ s : ℝ, s ∈ Gq (q ^ r) ∧ g = q ^ j * s := by
  rcases hg with h | ⟨n, h | h⟩
  · exact ⟨0, by omega, 0, Or.inl rfl, by rw [h]; simp⟩
  · refine ⟨n % r, Nat.mod_lt _ (by omega), (q ^ r) ^ (n / r), Or.inr ⟨n / r, Or.inl rfl⟩, ?_⟩
    rw [h, ← pow_mul, ← pow_add, Nat.mod_add_div]
  · refine ⟨n % r, Nat.mod_lt _ (by omega), -((q ^ r) ^ (n / r)),
      Or.inr ⟨n / r, Or.inr rfl⟩, ?_⟩
    rw [h, ← pow_mul, mul_neg, ← pow_add, Nat.mod_add_div]

theorem ideal_pow_iff {q : ℝ} {r : ℕ} (hr : 1 ≤ r) (A : Set ℝ) :
    InIdeal q A ↔ InIdeal (q ^ r) A := by
  constructor
  · rintro ⟨m, k, a, h⟩
    refine ⟨m, k * r, fun p => a (finProdFinEquiv.symm p).1 * q ^ ((finProdFinEquiv.symm p).2 : ℕ), ?_⟩
    intro x hx
    obtain ⟨y, g, hy, hg, rfl⟩ := h x hx
    have hd : ∀ i, ∃ j : ℕ, j < r ∧ ∃ s : ℝ, s ∈ Gq (q ^ r) ∧ g i = q ^ j * s :=
      fun i => Gq_decomp hr (hg i)
    choose J hJ S hS hgS using hd
    refine ⟨y, fun p => if ((finProdFinEquiv.symm p).2 : ℕ) = J (finProdFinEquiv.symm p).1
        then S (finProdFinEquiv.symm p).1 else 0, hy, ?_, ?_⟩
    · intro p
      dsimp only
      split_ifs
      · exact hS _
      · exact Or.inl rfl
    · congr 1
      have e1 : ∑ p : Fin (k * r),
            a (finProdFinEquiv.symm p).1 * q ^ ((finProdFinEquiv.symm p).2 : ℕ) *
              (if ((finProdFinEquiv.symm p).2 : ℕ) = J (finProdFinEquiv.symm p).1
                then S (finProdFinEquiv.symm p).1 else 0)
          = ∑ z : Fin k × Fin r, a z.1 * q ^ (z.2 : ℕ) *
              (if (z.2 : ℕ) = J z.1 then S z.1 else 0) :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun p => rfl)
      rw [e1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single (⟨J i, hJ i⟩ : Fin r)]
      · simp [hgS i, mul_assoc]
      · intro j _ hj
        have : (j : ℕ) ≠ J i := fun h' => hj (Fin.ext h')
        simp [this]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
  · rintro ⟨m, k, a, h⟩
    refine ⟨m, k, a, fun x hx => ?_⟩
    obtain ⟨y, g, hy, hg, hx'⟩ := h x hx
    exact ⟨y, g, hy, fun i => Gq_pow_subset (hg i), hx'⟩

/-- Theorem 6.6(c) of the article, with its hypothesis `1 < q`: `𝒢_q = 𝒢_{q^r}`. -/
theorem ideal_pow_iff_gt {q : ℝ} (_hq : 1 < q) {r : ℕ} (hr : 1 ≤ r) :
    {A : Set ℝ | InIdeal q A} = {A : Set ℝ | InIdeal (q ^ r) A} := by
  ext A
  exact ideal_pow_iff hr A

/-- Every bounded interval belongs to `𝒢_q`, so the equivalence above is not about an empty family. -/
lemma Icc_inIdeal (q : ℝ) (m : ℕ) : InIdeal q (Set.Icc (-(m : ℝ)) m) := by
  refine ⟨m, 0, fun i => i.elim0, fun x hx => ⟨x, fun i => i.elim0, ?_, fun i => i.elim0, by simp⟩⟩
  rw [abs_le]
  exact ⟨by linarith [hx.1], hx.2⟩

end Three
end PVG
