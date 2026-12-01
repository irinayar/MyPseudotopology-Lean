import LeanCheck.TwoPrimesEffective

/-!
# ThreePrimesPositiveM47: positive witnesses by the box principle

`Small p ε k` says that every `k / p ^ n ^ 2` is within less than `ε` of an integer.

`positive_M47`: let `D = ∏ p i ^ (a i) ^ 2` divide `X > 0`, and let `L i` be the largest `n`
with `p i ^ n ^ 2 ≤ m * X`.  If `(H / D + 1) * m ^ (∑ (L i - a i)) ≤ X / D` then there is
`v` with `H < v ≤ X` which is within less than `1 / m` for every chain.  The bases are any
integers `≥ 2`; no coprimality is used.  `L i` is written `Nat.sqrt (Nat.log (p i) (m * X))`.
-/

namespace ThreePrimesPositiveM47

open Finset TwoPrimesEffective

theorem positive_M47 {s : ℕ} (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i) (m H X : ℕ) (hm : 2 ≤ m)
    (a : Fin s → ℕ) (D : ℕ) (hD : D = ∏ i, p i ^ (a i) ^ 2) (hDX : D ∣ X) (hX : 0 < X)
    (hcount : (H / D + 1) * m ^ (∑ i, (Nat.sqrt (Nat.log (p i) (m * X)) - a i)) ≤ X / D) :
    ∃ v : ℕ, H < v ∧ v ≤ X ∧ ∀ i, Small (p i) (1 / m) (v : ℤ) := by
  classical
  have hm0 : 0 < m := by omega
  have hD0 : 0 < D := by
    rw [hD]
    exact prod_pos (fun i _ => Nat.pow_pos (by have := hp i; omega))
  set L : Fin s → ℕ := fun i => Nat.sqrt (Nat.log (p i) (m * X)) with hL
  set M : ℕ := H / D + 1 with hM
  set N : ℕ := X / D with hN
  have hMD : H < M * D := by
    rw [hM]
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add hD0
  have hM0 : 0 < M := by rw [hM]; exact Nat.succ_pos _
  set C := (i : Fin s) × Fin (L i - a i) with hC
  have hCcard : Fintype.card C = ∑ i, (L i - a i) := by
    simp [hC]
  set q : C → ℕ := fun c => p c.1 ^ ((a c.1 + c.2.val + 1) ^ 2) with hq
  have hq0 : ∀ c, 0 < q c := fun c => Nat.pow_pos (by have := hp c.1; omega)
  have hbox : ∀ (j : ℕ) (c : C), m * ((j * D) % q c) / q c < m := by
    intro j c
    rw [Nat.div_lt_iff_lt_mul (hq0 c)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (hq0 c)) hm0
  set f : Fin (N + 1) → Fin M × (C → Fin m) := fun j =>
    (⟨j.val % M, Nat.mod_lt _ hM0⟩, fun c => ⟨m * ((j.val * D) % q c) / q c, hbox j.val c⟩) with hf
  have hcard : Fintype.card (Fin M × (C → Fin m)) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, hCcard]
    exact Nat.lt_succ_of_le hcount
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  -- order the two points
  obtain ⟨j, k, hjk, hfjk⟩ : ∃ j k : Fin (N + 1), j.val < k.val ∧ f j = f k := by
    rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with h | h
    · exact ⟨x, y, h, hfxy⟩
    · exact ⟨y, x, h, hfxy.symm⟩
  have h1 : j.val % M = k.val % M := by
    have := congrArg (fun z => (Prod.fst z).val) hfjk
    simpa [hf] using this
  have h2 : ∀ c : C, m * ((j.val * D) % q c) / q c = m * ((k.val * D) % q c) / q c := by
    intro c
    have := congrArg (fun z => (Prod.snd z c).val) hfjk
    simpa [hf] using this
  set d : ℕ := k.val - j.val with hd
  have hd0 : 0 < d := by omega
  have hMd : M ∣ d := (Nat.modEq_iff_dvd' hjk.le).1 h1
  have hMd' : M ≤ d := Nat.le_of_dvd hd0 hMd
  refine ⟨d * D, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hMD (Nat.mul_le_mul_right _ hMd')
  · have : d ≤ N := by
      have := k.isLt
      omega
    calc d * D ≤ N * D := Nat.mul_le_mul_right _ this
      _ ≤ X := Nat.div_mul_le_self _ _
  · intro i n
    have hpi : 0 < p i := by have := hp i; omega
    set Q : ℕ := p i ^ (n ^ 2) with hQ
    have hQ0 : 0 < Q := Nat.pow_pos hpi
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
    have hcast : (((d * D : ℕ) : ℤ) : ℝ) / (p i : ℝ) ^ (n ^ 2) = ((d : ℝ) * D) / Q := by
      rw [hQ]; push_cast; ring
    rw [hcast]
    have hm0R : (0 : ℝ) < m := by exact_mod_cast hm0
    rcases le_or_gt n (a i) with hn | hn
    · have hdvd : Q ∣ d * D := by
        refine Dvd.dvd.mul_left ?_ d
        rw [hD]
        refine dvd_trans (pow_dvd_pow _ (Nat.pow_le_pow_left hn 2)) ?_
        exact dvd_prod_of_mem (fun i => p i ^ (a i) ^ 2) (mem_univ i)
      obtain ⟨t, ht⟩ := hdvd
      have e : ((d : ℝ) * D) / Q = (t : ℝ) := by
        have : (d : ℝ) * D = (Q : ℝ) * t := by exact_mod_cast ht
        rw [this]; field_simp
      rw [e, round_natCast]
      simpa using div_pos one_pos hm0R
    rcases le_or_gt n (L i) with hnL | hnL
    · set c : C := ⟨i, ⟨n - a i - 1, by omega⟩⟩ with hc
      have hqc : q c = Q := by
        rw [hq, hQ, hc]
        simp only
        have : a i + (n - a i - 1) + 1 = n := by omega
        rw [this]
      have hb := h2 c
      rw [hqc] at hb
      set r1 : ℕ := (j.val * D) % Q with hr1
      set r2 : ℕ := (k.val * D) % Q with hr2
      -- the two residues are close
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
      set z : ℤ := ((k.val * D / Q : ℕ) : ℤ) - ((j.val * D / Q : ℕ) : ℤ) with hz
      have hdec : (d : ℝ) * D = (Q : ℝ) * (z : ℝ) + ((r2 : ℝ) - r1) := by
        have e1 : ((j.val : ℝ)) * D = (Q : ℝ) * ((j.val * D / Q : ℕ) : ℝ) + r1 := by
          exact_mod_cast (Nat.div_add_mod (j.val * D) Q).symm
        have e2 : ((k.val : ℝ)) * D = (Q : ℝ) * ((k.val * D / Q : ℕ) : ℝ) + r2 := by
          exact_mod_cast (Nat.div_add_mod (k.val * D) Q).symm
        have e3 : (d : ℝ) = (k.val : ℝ) - (j.val : ℝ) := by
          rw [hd, Nat.cast_sub hjk.le]
        have e4 : (z : ℝ) = ((k.val * D / Q : ℕ) : ℝ) - ((j.val * D / Q : ℕ) : ℝ) := by
          rw [hz, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        rw [e3, e4]
        linear_combination e2 - e1
      have hx : ((d : ℝ) * D) / Q - (z : ℝ) = ((r2 : ℝ) - r1) / Q := by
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
      have hv : d * D ≤ X := by
        have : d ≤ N := by
          have := k.isLt
          omega
        calc d * D ≤ N * D := Nat.mul_le_mul_right _ this
          _ ≤ X := Nat.div_mul_le_self _ _
      have h0 : (0 : ℝ) ≤ ((d : ℝ) * D) / Q := by positivity
      have hr : |((d : ℝ) * D) / Q - round (((d : ℝ) * D) / Q)| ≤ |((d : ℝ) * D) / Q| := by
        have := round_le (((d : ℝ) * D) / Q) 0
        simpa using this
      refine lt_of_le_of_lt hr ?_
      rw [abs_of_nonneg h0, div_lt_div_iff₀ hQR hm0R, one_mul]
      have : d * D * m < Q := by
        calc d * D * m ≤ X * m := Nat.mul_le_mul_right _ hv
          _ = m * X := Nat.mul_comm _ _
          _ < Q := hbig
      exact_mod_cast this

end ThreePrimesPositiveM47
