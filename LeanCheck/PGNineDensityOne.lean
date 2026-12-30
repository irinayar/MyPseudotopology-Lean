import Mathlib

/-!
# PGnine, Theorem `thm:densityone`: the arithmetic steps

The sets `E_j` require `0 ≤ j - v_q(z) ≤ v_r(z) - p`, where `p` counts the auxiliary factors.
* `prime_step`: a prime operation raises `j`, `v_q` by one and `v_r`, `p` by the same `e`;
* `aux_step`: an auxiliary operation keeps `v_q`, does not lower `v_r`, lowers `p` by one;
* `depth_window`: the invariant gives `v_q ≤ j ≤ v_q + v_r`;
* `finite_base`: if the gaps of a strictly increasing `n` tend to infinity, then for a fixed `d`
  only finitely many `i` have `n h - n i = d` for some `h > i`;
* `deleted_count`: the intervals `[2^i - i, 2^i + i]`, `1 ≤ i ≤ k`, contain at most `k (k+2)` integers.
-/

namespace PG
namespace NineDensityOne

theorem prime_step (j vq vr p e : ℤ)
    (h1 : 0 ≤ j - vq) (h2 : j - vq ≤ vr - p) :
    0 ≤ (j + 1) - (vq + 1) ∧ (j + 1) - (vq + 1) ≤ (vr + e) - (p + e) := by
  constructor <;> linarith

theorem aux_step (j vq vr vr' p : ℤ) (hr : vr + 0 ≤ vr')
    (h1 : 0 ≤ j - vq) (h2 : j - vq ≤ vr - p) :
    0 ≤ (j + 1) - vq ∧ (j + 1) - vq ≤ vr' - (p - 1) := by
  constructor <;> linarith

theorem depth_window (j vq vr p : ℤ) (hp : 0 ≤ p)
    (h1 : 0 ≤ j - vq) (h2 : j - vq ≤ vr - p) : vq ≤ j ∧ j ≤ vq + vr := by
  constructor <;> linarith

theorem finite_base (n : ℕ → ℕ) (hmono : StrictMono n)
    (hgap : ∀ M, ∃ I, ∀ i ≥ I, M < n (i + 1) - n i) (d : ℕ) :
    {i : ℕ | ∃ h, i < h ∧ n h - n i = d}.Finite := by
  obtain ⟨I, hI⟩ := hgap d
  apply (Set.finite_lt_nat I).subset
  intro i ⟨h, hih, hd⟩
  by_contra hc
  simp only [Set.mem_ofPred_eq, not_lt] at hc
  have h1 := hI i hc
  have h2 : n (i + 1) ≤ n h := hmono.monotone (by omega)
  omega

theorem deleted_count (k : ℕ) :
    ((Finset.Icc 1 k).biUnion (fun i => Finset.Icc (2 ^ i - i) (2 ^ i + i))).card ≤ k * (k + 2) := by
  calc ((Finset.Icc 1 k).biUnion (fun i => Finset.Icc (2 ^ i - i) (2 ^ i + i))).card
      ≤ ∑ i ∈ Finset.Icc 1 k, (Finset.Icc (2 ^ i - i) (2 ^ i + i)).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.Icc 1 k, (2 * i + 1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.card_Icc]
        omega
    _ = k * (k + 2) := by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          ring

end NineDensityOne
end PG
