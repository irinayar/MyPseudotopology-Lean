import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

/-!
# Repeated blocks of every finite size

The article numbers blocks from one. Here block `b` is its block `b+1`, and
positive construction indices are retained without shifting. The structure
records exactly `2 ≤ N_b ≤ b+1` and infinitely many blocks of each size.
-/

namespace PVG.Three.LevelExample

structure BlockLayout where
  size : ℕ → ℕ
  two : ∀ b, 2 ≤ size b
  small : ∀ b, size b ≤ b + 2
  repeats : ∀ N, 2 ≤ N → ∀ b0, ∃ b, b0 ≤ b ∧ size b = N

namespace BlockLayout

variable (B : BlockLayout)

def start (b : ℕ) : ℕ := 1 + ∑ j ∈ Finset.range b, B.size j

@[simp] lemma start_zero : B.start 0 = 1 := by simp [start]

lemma start_succ (b : ℕ) : B.start (b + 1) = B.start b + B.size b := by
  simp only [start, Finset.sum_range_succ]
  omega

lemma start_lower (b : ℕ) : 2 * b + 1 ≤ B.start b := by
  induction b with
  | zero => simp
  | succ b hb =>
      rw [start_succ]
      have := B.two b
      omega

lemma start_strictMono : StrictMono B.start := by
  apply strictMono_nat_of_lt_succ
  intro b
  rw [start_succ]
  have := B.two b
  omega

lemma covered (i : ℕ) : ∃ b, i < B.start (b + 1) :=
  ⟨i, by have := B.start_lower (i + 1); omega⟩

noncomputable def block (i : ℕ) : ℕ := Nat.find (B.covered i)

lemma block_upper (i : ℕ) : i < B.start (B.block i + 1) :=
  Nat.find_spec (B.covered i)

lemma block_lower (i : ℕ) (hi : 1 ≤ i) : B.start (B.block i) ≤ i := by
  by_cases hz : B.block i = 0
  · simp only [hz, start_zero]
    exact hi
  · have hp : B.block i - 1 < B.block i := by omega
    have hn := Nat.find_min (B.covered i) hp
    change ¬ i < B.start (B.block i - 1 + 1) at hn
    have he : B.block i - 1 + 1 = B.block i := by omega
    rw [he] at hn
    omega

lemma block_unique (i a b : ℕ)
    (ha : B.start a ≤ i) (ha' : i < B.start (a + 1))
    (hb : B.start b ≤ i) (hb' : i < B.start (b + 1)) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := B.start_strictMono.monotone (show a + 1 ≤ b by omega)
    omega
  · exact h
  · have := B.start_strictMono.monotone (show b + 1 ≤ a by omega)
    omega

lemma block_at (b j : ℕ) (hj : j < B.size b) : B.block (B.start b + j) = b := by
  have hi : 1 ≤ B.start b + j := by have := B.start_lower b; omega
  apply B.block_unique (B.start b + j) (B.block (B.start b + j)) b
  · exact B.block_lower _ hi
  · exact B.block_upper _
  · omega
  · rw [B.start_succ]
    omega

noncomputable def modulus (i : ℕ) : ℕ := B.size (B.block i)
noncomputable def omitted (i : ℕ) : ℕ := i - B.start (B.block i)

lemma modulus_two (i : ℕ) : 2 ≤ B.modulus i := B.two _

lemma modulus_small (i : ℕ) (hi : 1 ≤ i) : B.modulus i ≤ i + 1 := by
  have h1 := B.small (B.block i)
  have h2 := B.start_lower (B.block i)
  have h3 := B.block_lower i hi
  change B.size (B.block i) ≤ i + 1
  omega

lemma omitted_lt (i : ℕ) : B.omitted i < B.modulus i := by
  by_cases hi : i = 0
  · subst i
    have := B.modulus_two 0
    simp only [omitted, Nat.zero_sub]
    omega
  · have hl := B.block_lower i (by omega)
    have hu := B.block_upper i
    rw [B.start_succ] at hu
    dsimp [omitted, modulus]
    omega

lemma modulus_at (b j : ℕ) (hj : j < B.size b) : B.modulus (B.start b + j) = B.size b := by
  unfold modulus
  rw [B.block_at b j hj]

lemma omitted_at (b j : ℕ) (hj : j < B.size b) : B.omitted (B.start b + j) = j := by
  unfold omitted
  rw [B.block_at b j hj]
  omega

theorem far_blocks (N : ℕ) (hN : 2 ≤ N) (i0 : ℕ) :
    ∃ f : Fin N → ℕ, ∀ j, i0 ≤ f j ∧ B.modulus (f j) = N ∧ B.omitted (f j) = j.val := by
  obtain ⟨b, hb, hsize⟩ := B.repeats N hN i0
  refine ⟨fun j => B.start b + j.val, fun j => ?_⟩
  change i0 ≤ B.start b + j.val ∧ B.modulus (B.start b + j.val) = N ∧
    B.omitted (B.start b + j.val) = j.val
  have hj : j.val < B.size b := by rw [hsize]; exact j.isLt
  refine ⟨by have := B.start_lower b; omega, ?_, B.omitted_at b j.val hj⟩
  rw [B.modulus_at b j.val hj, hsize]

/-- A concrete admissible layout, so the repeated-block hypotheses are inhabited. -/
def standard : BlockLayout where
  size := fun b => 2 + (Nat.unpair b).1
  two := fun b => by omega
  small := fun b => by have := Nat.unpair_left_le b; omega
  repeats := by
    intro N hN b0
    refine ⟨Nat.pair (N - 2) b0, Nat.right_le_pair _ _, ?_⟩
    rw [Nat.unpair_pair]
    simp only
    omega

/-- Infinite repetitions in the article imply the unbounded formulation above. -/
def ofInfinite (size : ℕ → ℕ) (htwo : ∀ b, 2 ≤ size b)
    (hsmall : ∀ b, size b ≤ b + 2)
    (hinf : ∀ N, 2 ≤ N → Set.Infinite {b | size b = N}) : BlockLayout where
  size := size
  two := htwo
  small := hsmall
  repeats := by
    intro N hN b0
    obtain ⟨b, hb, hbig⟩ := (hinf N hN).exists_gt b0
    exact ⟨b, hbig.le, hb⟩

end BlockLayout
end PVG.Three.LevelExample
