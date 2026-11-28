import Mathlib.Data.Nat.Basic
import Mathlib.Order.Monotone.Basic
import Lean.Elab.Tactic.Omega

/-! # The shifted construction: exact source hypotheses and elementary data -/

namespace PVG
namespace Three
namespace LevelExample

def r (i : ℕ) : ℕ := 4 ^ i

def Mx (i : ℕ) : ℕ := r i * (r i + 1)

class Md where
  nu : ℕ → ℕ
  two : ∀ i, 2 ≤ nu i
  omitted : ℕ → ℕ
  omitted_lt : ∀ i, omitted i < nu i
  small : ∀ i, 1 ≤ i → nu i ≤ i + 1

variable [S0 : Md]

class Choices where
  ix : ℕ → ℕ
  root : ℕ → ℕ
  height : ℕ → ℕ
  positive : ∀ k, 1 ≤ ix k
  above : ∀ k, r (ix k) < root k
  kept : ∀ k, root k % Md.nu (ix k) ≠ Md.omitted (ix k)
  injective : Function.Injective (fun k => (ix k, root k))
  surjective : ∀ i n, 1 ≤ i → r i < n → n % Md.nu i ≠ Md.omitted i →
    ∃ k, ix k = i ∧ root k = n
  ordered : Monotone (fun k => root k ^ 2 - Mx (ix k) + root k % Md.nu (ix k))
  large : ∀ k, 8 * (root k ^ 2 - Mx (ix k) + root k % Md.nu (ix k)) + 2 ^ (k + 1) + 15 ≤ height k
  step : ∀ k, 2 * height k + 16 ≤ height (k + 1)

variable [C0 : Choices]

abbrev I (k : ℕ) : ℕ := Choices.ix k
abbrev nn (k : ℕ) : ℕ := Choices.root k
abbrev m (k : ℕ) : ℕ := Choices.height k

def rho (k : ℕ) : ℕ := nn k % Md.nu (I k)
def D (k : ℕ) : ℕ := nn k ^ 2 - Mx (I k) + rho k
def e (k : ℕ) : ℕ := D k ^ 2 + I k

omit S0 C0 in
lemma r_gt (i : ℕ) : i < r i := Nat.lt_pow_self (by decide)

omit S0 C0 in
lemma r_mono : StrictMono r := fun _ _ h => Nat.pow_lt_pow_right (by decide) h

omit S0 C0 in
lemma Mx_mono : StrictMono Mx := fun a b h => by
  have h1 := r_mono h
  exact Nat.mul_lt_mul_of_lt_of_lt h1 (by omega)

omit S0 C0 in
lemma D_ge {i n : ℕ} (h : r i < n) : Mx i + r i + 1 ≤ n ^ 2 := by
  have h1 : (r i + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : (r i + 1) ^ 2 = Mx i + r i + 1 := by
    simp only [Mx, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_add, Nat.add_mul]
    omega
  omega


end LevelExample
end Three
end PVG
