import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Int.Basic

/-!
# ThreePrimesCoprimeGenM84: the generalized common-prime obstruction

Claude, Sunday 2026-12-20 (Phoenix).  The elementary divisibility core behind the generalization
(ChatGPT's finding, Hourly2305R09, 18 December 2026) of the last assertion of Proposition
`dd:prop:coprime` of `ThreePrimesIIIJournal.tex` from the special case `a - b = 1` to arbitrary
`a ≠ b`: if a common prime power `ℓ^h` divides both `Q` and `Q'`, but not `a - b`, then no integer
`k` can have `Q ∣ (k - a)` and `Q' ∣ (k - b)` at once.

In the article, `Q = p ^ n_p^2`, `Q' = q ^ n_q^2`, `h = 1 + v_ℓ(a - b)`, and `n_p, n_q` are chosen
least with `n_p^2 * v_ℓ(p) ≥ h`, `n_q^2 * v_ℓ(q) ≥ h`, so that `ℓ^h ∣ Q` and `ℓ^h ∣ Q'` hold; that
choice, the passage from `P_p(k - a) < 1/Q` to `Q ∣ (k - a)`, and the case `a - b = 1` recovering
the original bound `1 / max(p, q)`, are arithmetic and not formalised, exactly as the passage
to actual square-power levels is left unformalised in the other modules of this chain.

No `sorry`, no new axiom.
-/

namespace ThreePrimesCoprimeGenM84

/-- If `ℓ ^ h` divides both `Q` and `Q'` but not `a - b`, no integer `k` can have both
`Q ∣ (k - a)` and `Q' ∣ (k - b)`. -/
theorem not_both (ℓ h : ℕ) (Q Q' a b k : ℤ)
    (hQ : (ℓ : ℤ) ^ h ∣ Q) (hQ' : (ℓ : ℤ) ^ h ∣ Q')
    (hab : ¬ (ℓ : ℤ) ^ h ∣ (a - b)) :
    ¬ (Q ∣ (k - a) ∧ Q' ∣ (k - b)) := by
  rintro ⟨hka, hkb⟩
  apply hab
  have h1 : (ℓ : ℤ) ^ h ∣ (k - a) := hQ.trans hka
  have h2 : (ℓ : ℤ) ^ h ∣ (k - b) := hQ'.trans hkb
  have hdiff : (ℓ : ℤ) ^ h ∣ ((k - a) - (k - b)) := h1.sub h2
  have heq : (k - a) - (k - b) = -(a - b) := by ring
  rw [heq] at hdiff
  exact (dvd_neg).mp hdiff

/-- The special case `a - b = 1`: with a common prime `ℓ` of `p` and `q`, `h = 1` already
satisfies `ℓ ^ h ∣ p` and `ℓ ^ h ∣ q` (so `n_p = n_q = 1` suffices in the article's notation),
and `ℓ ∤ 1`, recovering the original bound via `not_both` with `Q = p`, `Q' = q`. -/
theorem not_both_consecutive (ℓ : ℕ) (p q a b k : ℤ) (hℓ : Prime ℓ)
    (hp : (ℓ : ℤ) ∣ p) (hq : (ℓ : ℤ) ∣ q) (hab : a - b = 1) :
    ¬ (p ∣ (k - a) ∧ q ∣ (k - b)) := by
  have hab1 : ¬ (ℓ : ℤ) ^ 1 ∣ (a - b) := by
    rw [hab, pow_one]
    intro hdvd
    exact hℓ.not_dvd_one (Int.ofNat_dvd.mp (by exact_mod_cast hdvd))
  simpa using not_both ℓ 1 p q a b k (by simpa using hp) (by simpa using hq) hab1

end ThreePrimesCoprimeGenM84
