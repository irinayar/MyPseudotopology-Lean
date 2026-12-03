import LeanCheck.TwoPrimesTwoWindow

/-!
# TwoPrimes: the truncations of the idempotent do not stay in a short arc

With the notation of `TwoPrimesTwoWindow`: let `n = Nat.log p V`, `m = Nat.log q V` and
`u q ^ m = 1` modulo `p ^ n`.

* `two_points_not_in_arc`: if `p ^ a q ^ b ≥ 2` and `M` is large for `d (p ^ a q ^ b - 1)`, then at
  some `V` between `N` and `M` the two numbers `d u / p ^ n` and `d p ^ a q ^ b u / p ^ n` do not
  both lie, modulo 1, in one arc of length `L < 1 / (q + 1)`.

The second number is `d` times the truncation at the pair `(n - a, m - b)`.
-/

namespace TwoPrimesTwoSpread

theorem two_points_not_in_arc (p q N M d a b : ℕ) (hp : 2 ≤ p) (hpq : p < q)
    (hco : Nat.Coprime p q) (hN : 1 ≤ N) (hM : N * N ≤ M) (hd : 1 ≤ d)
    (hab : 2 ≤ p ^ a * q ^ b) (hdM : p * (d * (p ^ a * q ^ b - 1)) ≤ M)
    (c L : ℝ) (hL : L * ((q : ℝ) + 1) < 1) :
    ∃ V, N ≤ V ∧ V ≤ M ∧ (∃ u : ℤ, (p : ℤ) ^ Nat.log p V ∣ u * (q : ℤ) ^ Nat.log q V - 1) ∧
      ∀ u : ℤ, (p : ℤ) ^ Nat.log p V ∣ u * (q : ℤ) ^ Nat.log q V - 1 →
        ¬ ∃ k₁ k₂ : ℤ,
          (c ≤ (d : ℝ) * u / (p : ℝ) ^ Nat.log p V - k₁ ∧
            (d : ℝ) * u / (p : ℝ) ^ Nat.log p V - k₁ ≤ c + L) ∧
          (c ≤ (d : ℝ) * ((p : ℝ) ^ a * (q : ℝ) ^ b * u) / (p : ℝ) ^ Nat.log p V - k₂ ∧
            (d : ℝ) * ((p : ℝ) ^ a * (q : ℝ) ^ b * u) / (p : ℝ) ^ Nat.log p V - k₂ ≤ c + L) := by
  have hd' : 1 ≤ d * (p ^ a * q ^ b - 1) :=
    Nat.mul_pos (by omega : 0 < d) (by omega : 0 < p ^ a * q ^ b - 1)
  obtain ⟨V, hNV, hVM, hu, hfar⟩ :=
    TwoPrimesTwoWindow.window_denominator p q N M (d * (p ^ a * q ^ b - 1)) hp hpq hco hN hM hd' hdM
  refine ⟨V, hNV, hVM, hu, ?_⟩
  rintro u hinv ⟨k₁, k₂, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have key := hfar u (k₂ - k₁) hinv
  set n := Nat.log p V with hn
  have hP : (0 : ℝ) < (p : ℝ) ^ n := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    exact pow_pos this _
  have keyR : (p : ℝ) ^ n ≤ ((q : ℝ) + 1) *
      |((d * (p ^ a * q ^ b - 1) : ℕ) : ℝ) * (u : ℝ) - ((k₂ : ℝ) - k₁) * (p : ℝ) ^ n| := by
    have := (Int.cast_le (R := ℝ)).mpr key
    push_cast at this ⊢
    exact this
  have hcast : ((d * (p ^ a * q ^ b - 1) : ℕ) : ℝ) = (d : ℝ) * ((p : ℝ) ^ a * (q : ℝ) ^ b - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p ^ a * q ^ b)]
    push_cast
    ring
  have hdiff : ((d * (p ^ a * q ^ b - 1) : ℕ) : ℝ) * (u : ℝ) - ((k₂ : ℝ) - k₁) * (p : ℝ) ^ n
      = (((d : ℝ) * ((p : ℝ) ^ a * (q : ℝ) ^ b * u) / (p : ℝ) ^ n - k₂)
          - ((d : ℝ) * u / (p : ℝ) ^ n - k₁)) * (p : ℝ) ^ n := by
    rw [hcast]
    field_simp
    ring
  have habs : |((d : ℝ) * ((p : ℝ) ^ a * (q : ℝ) ^ b * u) / (p : ℝ) ^ n - k₂)
      - ((d : ℝ) * u / (p : ℝ) ^ n - k₁)| ≤ L := by
    rw [abs_le]
    constructor <;> linarith
  rw [hdiff, abs_mul, abs_of_pos hP] at keyR
  have hq0 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
  have step := le_trans keyR
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right habs hP.le) hq0)
  have : ((q : ℝ) + 1) * (L * (p : ℝ) ^ n) < (p : ℝ) ^ n := by
    have := mul_lt_mul_of_pos_right hL hP
    rw [one_mul] at this
    calc ((q : ℝ) + 1) * (L * (p : ℝ) ^ n) = L * ((q : ℝ) + 1) * (p : ℝ) ^ n := by ring
      _ < (p : ℝ) ^ n := this
  exact absurd (lt_of_le_of_lt step this) (lt_irrefl _)

end TwoPrimesTwoSpread
