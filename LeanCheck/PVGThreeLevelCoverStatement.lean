import LeanCheck.PVGThreeLevelCover

/-!
# Theorem 4.21 with the article's block hypotheses

This entry point derives the eventual escape of the finite blocks from their
nonemptiness and separation of consecutive blocks. The obstruction itself
works for arbitrary natural widths, so the article's monotonicity and
positivity restrictions on the widths need not be imposed here.
-/

open Filter Topology Set

namespace PVG.Three
open Two Q95 Lac

/-- **Theorem 4.21**, with nonempty successive blocks as in the article. -/
theorem theorem_4_21 (L : ℕ → ℕ) (hL : StrictMono L)
    (h : ℕ → ℕ) (P : ℕ → Finset ℕ)
    (hne : ∀ c, 1 ≤ c → (P c).Nonempty)
    (hpositive : ∀ c : ℕ, ∀ p ∈ P c, 1 ≤ p)
    (hsep : ∀ c c' : ℕ, ∀ p ∈ P c, ∀ q ∈ P c', p < q → p + 2 ≤ q)
    (hnext : ∀ c : ℕ, ∀ p ∈ P c, ∀ q ∈ P (c + 1), p < q)
    (hout : ∀ g : ℕ, ∀ᶠ c in atTop, ∀ p ∈ P c, Out L g p)
    (hcov : ∀ᶠ c in atTop,
      ¬ LevelCov (fun i => GoodC L (h i) c) 0 c (P c)) :
    ¬ Rig (dyseq L) := by
  have hinc : ∀ c c' : ℕ, c < c' → ∀ p ∈ P c, ∀ q ∈ P c', p < q := by
    intro c c'
    induction c' with
    | zero => intro hc; omega
    | succ d ih =>
      intro hc p hp q hq
      by_cases he : c = d
      · subst c
        exact hnext d p hp q hq
      · obtain ⟨t, ht⟩ := hne d (by omega)
        exact (ih (by omega) p hp t ht).trans (hnext d t ht q hq)
  have hlower : ∀ c : ℕ, ∀ p ∈ P c, c ≤ p := by
    intro c
    induction c with
    | zero => intro p hp; omega
    | succ d ih =>
      intro p hp
      by_cases hd : d = 0
      · subst d
        exact hpositive 1 p hp
      · obtain ⟨q, hq⟩ := hne d (by omega)
        have hqlo := ih q hq
        have hqp := hnext d q hq p hp
        omega
  have hfar : ∀ B : ℕ, ∀ᶠ c in atTop, ∀ p ∈ P c, B ≤ p := by
    intro B
    exact eventually_atTop.2 ⟨B, fun c hc p hp => hc.trans (hlower c p hp)⟩
  exact not_rig_of_level_covers L hL h P hsep hinc hfar hout hcov

end PVG.Three
