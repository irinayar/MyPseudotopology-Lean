import LeanCheck.TwoPrimesEffective

/-!
# ThreePrimesMultiplesM50: witnesses divisible by a given integer

`Small p ε k` says that every `k / p ^ n ^ 2` is within less than `ε` of an integer.

`multiples_M50`: let `q > 0` and `J` be natural numbers, `m ≥ 2`, and let `L i` be the largest
`n` with `p i ^ n ^ 2 ≤ m * (q * J)`.  If `m ^ (∑ L i) ≤ J` then there is `v` with `0 < v`,
`v ≤ q * J` and `q ∣ v` which is within less than `1 / m` for every chain.  The bases are any
integers `≥ 2`.  `L i` is written `Nat.sqrt (Nat.log (p i) (m * (q * J)))`.
-/

namespace ThreePrimesMultiplesM50

open Finset TwoPrimesEffective

theorem multiples_M50 {s : ℕ} (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i) (m J q : ℕ) (hm : 2 ≤ m)
    (hq : 0 < q)
    (hcount : m ^ (∑ i, Nat.sqrt (Nat.log (p i) (m * (q * J)))) ≤ J) :
    ∃ v : ℕ, 0 < v ∧ v ≤ q * J ∧ q ∣ v ∧ ∀ i, Small (p i) (1 / m) (v : ℤ) := by
  classical
  have hm0 : 0 < m := by omega
  set X : ℕ := q * J with hX
  set L : Fin s → ℕ := fun i => Nat.sqrt (Nat.log (p i) (m * X)) with hL
  set C := (i : Fin s) × Fin (L i) with hC
  have hCcard : Fintype.card C = ∑ i, L i := by
    simp [hC]
  set Q' : C → ℕ := fun c => p c.1 ^ ((c.2.val + 1) ^ 2) with hQ'
  have hQ'0 : ∀ c, 0 < Q' c := fun c => Nat.pow_pos (by have := hp c.1; omega)
  have hbox : ∀ (j : ℕ) (c : C), m * ((j * q) % Q' c) / Q' c < m := by
    intro j c
    rw [Nat.div_lt_iff_lt_mul (hQ'0 c)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (hQ'0 c)) hm0
  set f : Fin (J + 1) → (C → Fin m) := fun j =>
    (fun c => ⟨m * ((j.val * q) % Q' c) / Q' c, hbox j.val c⟩) with hf
  have hcard : Fintype.card (C → Fin m) < Fintype.card (Fin (J + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hCcard]
    exact Nat.lt_succ_of_le hcount
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨j, k, hjk, hfjk⟩ : ∃ j k : Fin (J + 1), j.val < k.val ∧ f j = f k := by
    rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with h | h
    · exact ⟨x, y, h, hfxy⟩
    · exact ⟨y, x, h, hfxy.symm⟩
  have h2 : ∀ c : C, m * ((j.val * q) % Q' c) / Q' c = m * ((k.val * q) % Q' c) / Q' c := by
    intro c
    have := congrArg (fun z => (z c).val) hfjk
    simpa [hf] using this
  set d : ℕ := k.val - j.val with hd
  have hd0 : 0 < d := by omega
  have hdJ : d ≤ J := by
    have := k.isLt
    omega
  refine ⟨d * q, Nat.mul_pos hd0 hq, ?_, Dvd.intro_left _ rfl, ?_⟩
  · calc d * q ≤ J * q := Nat.mul_le_mul_right _ hdJ
      _ = q * J := Nat.mul_comm _ _
  · intro i n
    have hpi : 0 < p i := by have := hp i; omega
    set Q : ℕ := p i ^ (n ^ 2) with hQ
    have hQ0 : 0 < Q := Nat.pow_pos hpi
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
    have hcast : (((d * q : ℕ) : ℤ) : ℝ) / (p i : ℝ) ^ (n ^ 2) = ((d : ℝ) * q) / Q := by
      rw [hQ]; push_cast; ring
    rw [hcast]
    have hm0R : (0 : ℝ) < m := by exact_mod_cast hm0
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · have hQ1 : Q = 1 := by rw [hQ, hn0]; simp
      have e : ((d : ℝ) * q) / Q = ((d * q : ℕ) : ℝ) := by
        rw [hQ1]; push_cast; simp
      rw [e, round_natCast]
      simpa using div_pos one_pos hm0R
    rcases le_or_gt n (L i) with hnL | hnL
    · set c : C := ⟨i, ⟨n - 1, by omega⟩⟩ with hc
      have hqc : Q' c = Q := by
        rw [hQ', hQ, hc]
        simp only
        have : n - 1 + 1 = n := by omega
        rw [this]
      have hb := h2 c
      rw [hqc] at hb
      set r1 : ℕ := (j.val * q) % Q with hr1
      set r2 : ℕ := (k.val * q) % Q with hr2
      have hclose : |(m : ℝ) * r2 - m * r1| < Q := by
        have e1 := Nat.div_add_mod (m * r1) Q
        have e2 := Nat.div_add_mod (m * r2) Q
        have f1 := Nat.mod_lt (m * r1) hQ0
        have f2 := Nat.mod_lt (m * r2) hQ0
        rw [← hb] at e2
        set w : ℕ := Q * (m * r1 / Q) with hw
        have A : m * r2 < m * r1 + Q := by omega
        have B : m * r1 < m * r2 + Q := by omega
        have A' : (m : ℝ) * r2 < m * r1 + Q := by exact_mod_cast A
        have B' : (m : ℝ) * r1 < m * r2 + Q := by exact_mod_cast B
        rw [abs_lt]
        constructor <;> linarith
      set z : ℤ := ((k.val * q / Q : ℕ) : ℤ) - ((j.val * q / Q : ℕ) : ℤ) with hz
      have hdec : (d : ℝ) * q = (Q : ℝ) * (z : ℝ) + ((r2 : ℝ) - r1) := by
        have e1 : ((j.val : ℝ)) * q = (Q : ℝ) * ((j.val * q / Q : ℕ) : ℝ) + r1 := by
          exact_mod_cast (Nat.div_add_mod (j.val * q) Q).symm
        have e2 : ((k.val : ℝ)) * q = (Q : ℝ) * ((k.val * q / Q : ℕ) : ℝ) + r2 := by
          exact_mod_cast (Nat.div_add_mod (k.val * q) Q).symm
        have e3 : (d : ℝ) = (k.val : ℝ) - (j.val : ℝ) := by
          rw [hd, Nat.cast_sub hjk.le]
        have e4 : (z : ℝ) = ((k.val * q / Q : ℕ) : ℝ) - ((j.val * q / Q : ℕ) : ℝ) := by
          rw [hz, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        rw [e3, e4]
        linear_combination e2 - e1
      have hx : ((d : ℝ) * q) / Q - (z : ℝ) = ((r2 : ℝ) - r1) / Q := by
        rw [hdec]; field_simp; ring
      refine lt_of_le_of_lt (round_le _ z) ?_
      rw [hx, abs_div, abs_of_pos hQR, div_lt_div_iff₀ hQR hm0R, one_mul]
      have : |(r2 : ℝ) - r1| * m = |(m : ℝ) * r2 - m * r1| := by
        rw [← mul_sub, abs_mul, abs_of_pos hm0R, mul_comm]
      rw [this]
      exact hclose
    · have hbig : m * X < Q := by
        rw [hQ]
        refine Nat.lt_pow_of_log_lt (by have := hp i; omega) ?_
        have h' : Nat.sqrt (Nat.log (p i) (m * X)) < n := hnL
        rw [Nat.sqrt_lt'] at h'
        exact h'
      have hv : d * q ≤ X := by
        calc d * q ≤ J * q := Nat.mul_le_mul_right _ hdJ
          _ = q * J := Nat.mul_comm _ _
      have h0 : (0 : ℝ) ≤ ((d : ℝ) * q) / Q := by positivity
      have hr : |((d : ℝ) * q) / Q - round (((d : ℝ) * q) / Q)| ≤ |((d : ℝ) * q) / Q| := by
        have := round_le (((d : ℝ) * q) / Q) 0
        simpa using this
      refine lt_of_le_of_lt hr ?_
      rw [abs_of_nonneg h0, div_lt_div_iff₀ hQR hm0R, one_mul]
      have : d * q * m < Q := by
        calc d * q * m ≤ X * m := Nat.mul_le_mul_right _ hv
          _ = m * X := Nat.mul_comm _ _
          _ < Q := hbig
      exact_mod_cast this

end ThreePrimesMultiplesM50
