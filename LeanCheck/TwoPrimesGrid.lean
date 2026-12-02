import Mathlib

/-!
# TwoPrimes: the smaller set of fractions

For pairwise coprime bases `p i ≥ 2`, at least two of them, put `G = ∏ (p i - 1)` and
`gridGcd p n = gcd_i ((p i - 1) * (p i) ^ (n i))`.

* `gridGcd_dvd`: `gridGcd p n` divides `G`.
* `gridGcd_stable`: if `2 * G ≤ 2 ^ L` and every `n i ≥ L`, then `gridGcd p n = gridGcd p (fun _ => L)`.
  The common value is the number `D_*`.
* `digit_eq_of_int`: if `(ℓ - 1) * ℓ ^ L * x` is an integer, the digits of `x` in the base `ℓ` at the
  places `k` and `k + 1` agree for every `k ≥ L + 1`.
* `no_change_of_mem_grid`: for `x = j / D_*` and every base, there is no digit change at a place `k`
  with `k * log (p i) > L * log P`, where `P` bounds the bases.

This is the statement of part (a) on the number `D_*` and the first sentence of part (b) of the
proposition on the smaller set of fractions (`prop:grid`).  The statement that the approximation
theorem holds with `D_*⁻¹ ℤ`, and that every closed set which can take its place contains it, are not
formalized here.
-/

namespace TwoPrimesGrid

open Finset

variable {s : ℕ}

/-- `G`, the product of the numbers `p i - 1`. -/
def bigG (p : Fin s → ℕ) : ℕ := ∏ i, (p i - 1)

/-- The greatest common divisor of the numbers `(p i - 1) * (p i) ^ (n i)`. -/
def gridGcd (p n : Fin s → ℕ) : ℕ := univ.gcd fun i => (p i - 1) * p i ^ n i

/-- A divisor of a power of `p` which is smaller than `2 ^ L` divides `p ^ L`. -/
lemma dvd_pow_of_dvd_pow_of_lt {g p n L : ℕ} (hg : g ∣ p ^ n) (hlt : g < 2 ^ L) (hp : p ≠ 0) :
    g ∣ p ^ L := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero n hp) hg
  rw [← Nat.factorization_le_iff_dvd hg0 (pow_ne_zero L hp)]
  intro q
  by_cases h0 : g.factorization q = 0
  · simp [h0]
  have hmem : q ∈ g.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.2 h0
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hmem
  have hqg : q ∣ g := Nat.dvd_of_mem_primeFactors hmem
  have hq_p : q ∣ p := hqp.dvd_of_dvd_pow (hqg.trans hg)
  have h1 : 1 ≤ p.factorization q := hqp.factorization_pos_of_dvd hp hq_p
  have hpow : q ^ g.factorization q ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) (Nat.ordProj_dvd g q)
  have hlt' : q ^ g.factorization q < q ^ L :=
    lt_of_le_of_lt hpow (lt_of_lt_of_le hlt (Nat.pow_le_pow_left hqp.two_le L))
  have hexp : g.factorization q < L := (Nat.pow_lt_pow_iff_right hqp.one_lt).1 hlt'
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  calc g.factorization q ≤ L * 1 := by omega
    _ ≤ L * p.factorization q := Nat.mul_le_mul_left L h1

/-- If `d` divides `a * x` and `b * y` with `x`, `y` coprime, then `d` divides `a * b`. -/
lemma dvd_mul_of_coprime {d a b x y : ℕ} (h1 : d ∣ a * x) (h2 : d ∣ b * y) (h : Nat.Coprime x y) :
    d ∣ a * b := by
  have e1 : d ∣ (a * b) * x := by
    have : (a * b) * x = (a * x) * b := by ring
    rw [this]; exact h1.mul_right b
  have e2 : d ∣ (a * b) * y := by
    have : (a * b) * y = (b * y) * a := by ring
    rw [this]; exact h2.mul_right a
  have := Nat.dvd_gcd e1 e2
  rwa [Nat.gcd_mul_left, h.gcd_eq_one, mul_one] at this

/-- The greatest common divisor divides `G`. -/
theorem gridGcd_dvd (p n : Fin s → ℕ) (hs : 2 ≤ s) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) :
    gridGcd p n ∣ bigG p := by
  set i0 : Fin s := ⟨0, by omega⟩ with hi0
  set i1 : Fin s := ⟨1, by omega⟩ with hi1
  have hne : i0 ≠ i1 := by
    simp [hi0, hi1, Fin.ext_iff]
  have h0 : gridGcd p n ∣ (p i0 - 1) * p i0 ^ n i0 := Finset.gcd_dvd (mem_univ i0)
  have h1 : gridGcd p n ∣ (p i1 - 1) * p i1 ^ n i1 := Finset.gcd_dvd (mem_univ i1)
  have h2 : gridGcd p n ∣ (p i0 - 1) * (p i1 - 1) :=
    dvd_mul_of_coprime h0 h1 ((hco i0 i1 hne).pow _ _)
  have h3 : (p i0 - 1) * (p i1 - 1) ∣ bigG p := by
    have := Finset.prod_dvd_prod_of_subset ({i0, i1} : Finset (Fin s)) univ (fun i => p i - 1)
      (subset_univ _)
    rwa [Finset.prod_pair hne] at this
  exact h2.trans h3

/-- The greatest common divisor is the same for all exponents `n i ≥ L`, when `2 * G ≤ 2 ^ L`. -/
theorem gridGcd_stable (p n : Fin s → ℕ) (L : ℕ) (hs : 2 ≤ s) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : 2 * bigG p ≤ 2 ^ L) (hn : ∀ i, L ≤ n i) :
    gridGcd p n = gridGcd p (fun _ => L) := by
  have hG : 0 < bigG p := Finset.prod_pos fun i _ => by have := hp i; omega
  have hGlt : bigG p < 2 ^ L := by omega
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun i _ => ?_
    have h1 : gridGcd p n ∣ (p i - 1) * p i ^ n i := Finset.gcd_dvd (mem_univ i)
    have h2 : gridGcd p n ∣ (p i - 1) * bigG p := (gridGcd_dvd p n hs hco).mul_left _
    have h3 : gridGcd p n ∣ (p i - 1) * Nat.gcd (p i ^ n i) (bigG p) := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd h1 h2
    have h4 : Nat.gcd (p i ^ n i) (bigG p) ∣ p i ^ L := by
      refine dvd_pow_of_dvd_pow_of_lt (Nat.gcd_dvd_left _ _) ?_ (by have := hp i; omega)
      exact lt_of_le_of_lt (Nat.le_of_dvd hG (Nat.gcd_dvd_right _ _)) hGlt
    exact h3.trans (mul_dvd_mul_left _ h4)
  · refine Finset.dvd_gcd fun i _ => ?_
    have h1 : gridGcd p (fun _ => L) ∣ (p i - 1) * p i ^ L := Finset.gcd_dvd (mem_univ i)
    exact h1.trans (mul_dvd_mul_left _ (pow_dvd_pow _ (hn i)))

/-- The digit of `x` at the place `k` in the base `ℓ`. -/
noncomputable def digit (ℓ : ℕ) (x : ℝ) (k : ℕ) : ℤ :=
  ⌊(ℓ : ℝ) ^ k * x⌋ - (ℓ : ℤ) * ⌊(ℓ : ℝ) ^ (k - 1) * x⌋

/-- If `(ℓ - 1) ℓ ^ L x` is an integer, then all digits after the place `L` are equal. -/
theorem digit_eq_of_int (ℓ L : ℕ) (x : ℝ) (z : ℤ) (hz : ((ℓ : ℝ) - 1) * (ℓ : ℝ) ^ L * x = z)
    (k : ℕ) (hk : L + 1 ≤ k) : digit ℓ x k = digit ℓ x (k + 1) := by
  -- the fractional part of `ℓ ^ m x` is the same for all `m ≥ L`
  have hstep : ∀ t : ℕ, Int.fract ((ℓ : ℝ) ^ (L + t) * x) = Int.fract ((ℓ : ℝ) ^ L * x) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have e : (ℓ : ℝ) ^ (L + (t + 1)) * x
          = (ℓ : ℝ) ^ (L + t) * x + ((z * (ℓ : ℤ) ^ t : ℤ) : ℝ) := by
        push_cast
        rw [← hz]
        ring
      rw [e, Int.fract_add_intCast, ih]
  have hfr : ∀ m, L ≤ m → Int.fract ((ℓ : ℝ) ^ m * x) = Int.fract ((ℓ : ℝ) ^ L * x) := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hstep t
  have hdig : ∀ m, L + 1 ≤ m →
      ((digit ℓ x m : ℤ) : ℝ) = ((ℓ : ℝ) - 1) * Int.fract ((ℓ : ℝ) ^ L * x) := by
    intro m hm
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    have f1 := hfr (t + 1) (by omega)
    have f0 := hfr t (by omega)
    rw [Int.fract] at f1 f0
    have g1 : ((⌊(ℓ : ℝ) ^ (t + 1) * x⌋ : ℤ) : ℝ)
        = (ℓ : ℝ) ^ (t + 1) * x - Int.fract ((ℓ : ℝ) ^ L * x) := by linarith
    have g0 : ((⌊(ℓ : ℝ) ^ t * x⌋ : ℤ) : ℝ)
        = (ℓ : ℝ) ^ t * x - Int.fract ((ℓ : ℝ) ^ L * x) := by linarith
    unfold digit
    rw [Nat.add_sub_cancel]
    push_cast
    rw [g1, g0]
    ring
  have a := hdig k hk
  have b := hdig (k + 1) (by omega)
  exact_mod_cast a.trans b.symm

/-- No number of `D_*⁻¹ ℤ` has a digit change at a position beyond `L * log P`, in any of the
bases. -/
theorem no_change_of_mem_grid (p : Fin s → ℕ) (L P : ℕ) (hs : 2 ≤ s) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ P) (j : ℤ) (i : Fin s) (k : ℕ)
    (hk : (L : ℝ) * Real.log P < (k : ℝ) * Real.log (p i)) :
    digit (p i) ((j : ℝ) / (gridGcd p (fun _ => L) : ℝ)) k
      = digit (p i) ((j : ℝ) / (gridGcd p (fun _ => L) : ℝ)) (k + 1) := by
  have hG : 0 < bigG p := Finset.prod_pos fun i _ => by have := hp i; omega
  have hD0 : gridGcd p (fun _ => L) ≠ 0 :=
    ne_zero_of_dvd_ne_zero hG.ne' (gridGcd_dvd p _ hs hco)
  have hDR : (gridGcd p (fun _ => L) : ℝ) ≠ 0 := by exact_mod_cast hD0
  obtain ⟨c, hc⟩ : gridGcd p (fun _ => L) ∣ (p i - 1) * p i ^ L := Finset.gcd_dvd (mem_univ i)
  have h1 : 1 ≤ p i := by have := hp i; omega
  have hcR : ((p i : ℝ) - 1) * (p i : ℝ) ^ L = (gridGcd p (fun _ => L) : ℝ) * (c : ℝ) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) hc
    simpa [Nat.cast_sub h1] using this
  have hz : ((p i : ℝ) - 1) * (p i : ℝ) ^ L * ((j : ℝ) / (gridGcd p (fun _ => L) : ℝ))
      = (((c : ℤ) * j : ℤ) : ℝ) := by
    rw [hcR]
    push_cast
    field_simp
  have hLk : L + 1 ≤ k := by
    have hlogpos : 0 < Real.log (p i) := by
      apply Real.log_pos
      have := hp i
      exact_mod_cast this
    have hle : Real.log (p i) ≤ Real.log P := by
      apply Real.log_le_log
      · exact_mod_cast h1
      · exact_mod_cast hP i
    have hlt : (L : ℝ) * Real.log (p i) < (k : ℝ) * Real.log (p i) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg L)) hk
    have : (L : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right hlt hlogpos.le
    have : L < k := by exact_mod_cast this
    omega
  exact digit_eq_of_int (p i) L _ _ hz k hLk

end TwoPrimesGrid
