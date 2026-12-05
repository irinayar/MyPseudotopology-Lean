import LeanCheck.TwoPrimesCountPoint
import LeanCheck.TwoPrimesCountPointB
import LeanCheck.TwoPrimesCountNumber

/-!
# TwoPrimes: the heights outside the intervals
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- the construction of the data at one height, and the descent
lemma outside_K {s : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs0 : 0 < s) (L : ℕ) (hL : L ≠ 0)
    (R β P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) (hP0 : 0 ≤ P) (δ0 ρ C0 lc C2 C9 Kc : ℝ)
    (hδ0pos : 0 < δ0) (hδ2 : δ0 ≤ R - β) (hδ3 : δ0 ≤ (R - 1) / 4) (hR : 1 < R)
    (K En : ℕ) (hEn : En = ∑ i, (l i - 1) ^ 2) (hρ : ρ = δ0 / ((K : ℝ) + 1))
    (hne : (univ : Finset (Fin s)).Nonempty) (hlc : lc = lam l univ hne)
    (hC0 : ∀ Y : ℝ, 0 ≤ Y → lam l univ hne * Y - C0 ≤ log (gcdA l univ Y) ∧
      log (gcdA l univ Y) ≤ lam l univ hne * Y)
    (hC2 : C2 = exp C0 + 2 * P) (hC9def : C9 = (s : ℝ) * R + R + 1)
    (hKc : Kc = (L : ℝ) * (C2 + 2 * P + 2)) (hKc1 : 1 ≤ Kc) (i0 : Fin s)
    (hsR : (2 : ℝ) ≤ s) (p N Bc B0 Bk : ℕ) (μ k2 a1 cΩ cT Cf : ℝ) (hk2 : k2 = (K : ℝ) + 2)
    (hN : N = s + K) (hB0 : B0 = Bc * (K + 2)) (hB02 : 2 ≤ B0)
    (hcT : cT = 200 + 5 * ((s : ℝ) + 1) + ((s : ℝ) + 1) * ((p : ℝ) + 3) * s
      + (4 * ((s : ℝ) + 1) ^ 2 + 16 * s) * s + 1 / δ0 + 1 + (Bc : ℝ) + 1)
    (ha1 : a1 = 16 * s * (C9 + 1) * ((p : ℝ) + 1) / δ0) (hcΩ : cΩ = 3 * s * ((p : ℝ) + 2) * a1)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hC90 : 0 ≤ C9) (hBk : Bk = ⌈(C9 + 1) / μ⌉₊)
    (hCfpos : 0 < Cf) (hcTCf : cT ≤ Cf) (hKcCf : Kc ≤ Cf) (hcΩCf : cΩ ≤ Cf) (ys : Finset ℝ)
    (seqf : (d : TData l K En Bk) → ℕ → Finset (Fin (s + (d.1.1 : ℕ)) → ℤ))
    (zsf : TData l K En Bk → ℕ → Finset ℝ) (h0 : ∀ d, seqf d 0 = ∅)
    (hsub : ∀ d n, n ≤ N → ∀ y ∈ zsf d n, y ∈ ys)
    (hz0 : ∀ d n, ∀ y ∈ zsf d n, (0 : ℝ) ≤ y)
    (hrun : ∀ (d : TData l K En Bk) (n : ℕ) (Y : ℝ),
      Thr N p ρ * log ((B0 ^ Gexp N ^ n : ℕ) : ℝ) ≤ Y →
      (∀ y ∈ zsf d n, ¬(y ≤ Y ∧ Y < Omg N p ρ C9 * y)) →
      ∀ H : Point l L P C2 lc R δ0 ρ (fun t => (d.1.2 t).1)
          (fun t => (((d.1.2 t).2.1 : ℤ) : ℚ) / ((l (d.1.2 t).1 : ℚ) - 1)) i0 Y,
        HasType (primes l) (fun t => (d.1.2 t).1)
          (fun t => (((d.1.2 t).2.1 : ℤ) : ℚ) / ((l (d.1.2 t).1 : ℚ) - 1)) μ C9 Y
          (toKS (primes l) d.2) H.v →
        (fun j => (H.v j : ℚ)) ∈ sol (seqf d n) →
        (fun j => (H.v j : ℚ)) ∈ sol (seqf d (n + 1)) ∧
          Module.finrank ℚ (sol (seqf d (n + 1))) < Module.finrank ℚ (sol (seqf d n)))
    (Y : ℝ) (hY : exp (Cf * k2 ^ 2) ≤ Y) (hout : ∀ y ∈ ys, ¬(y ≤ Y ∧ Y < Cf * k2 ^ 3 * y))
    (ξ : ℝ) (α : Fin s → ℕ → ℚ) (hApp : ∀ i, Approx (l i) ξ (α i))
    (hLat : ∀ i n, InLat (L * l i ^ n) (α i n)) (F : Finset (Fin s × ℕ)) (hF : F.card ≤ K)
    (hFm : ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
      α i j - α i (j - 1) ≠ 0 → (i, j) ∈ F) :
    ∃ c : ℝ, Y ≤ c ∧ c ≤ R * Y ∧
      (∀ i, α i ⌊c / log (l i)⌋₊ = α i0 ⌊c / log (l i0)⌋₊) ∧
      |ξ - (α i0 ⌊c / log (l i0)⌋₊ : ℝ)| ≤ P * exp (-(β * Y)) := by
  classical
  by_contra hcon
  have hfar : ∀ c : ℝ, Y ≤ c → c ≤ R * Y →
      (∀ i, α i ⌊c / log (l i)⌋₊ = α i0 ⌊c / log (l i0)⌋₊) →
      ¬ |ξ - (α i0 ⌊c / log (l i0)⌋₊ : ℝ)| ≤ P * exp (-(β * Y)) :=
    fun c h1 h2 h3 h4 => hcon ⟨c, h1, h2, h3, h4⟩
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hk21 : 1 ≤ k2 := by rw [hk2]; linarith
  -- sizes of `Y`
  have hCfk : Cf ≤ Y := by
    refine le_trans ?_ hY
    refine le_trans ?_ (le_exp_self _)
    exact le_mul_of_one_le_right hCfpos.le (one_le_pow₀ hk21)
  have hY0 : 0 < Y := lt_of_lt_of_le hCfpos hCfk
  have hYKc : log Kc ≤ Y :=
    (log_le_self (le_trans zero_le_one hKc1)).trans (hKcCf.trans hCfk)
  have hThr : ∀ n, n ≤ N → Thr N p ρ * log ((B0 ^ Gexp N ^ n : ℕ) : ℝ) ≤ Y := by
    intro n hn
    refine le_trans ?_ hY
    exact (thr_le (p := p) s K N Bc B0 δ0 ρ k2 cT hsR hδ0pos hρ hk2 hN hB0 hB02 hcT n hn).trans
      (exp_le_exp.2 (mul_le_mul_of_nonneg_right hcTCf (sq_nonneg k2)))
  obtain ⟨hh, g', pt, hint, hsize⟩ :=
    mkPoint l hl hs0 L hL R β P hP hP0 δ0 ρ C0 lc C2 C9 Kc hδ0pos hδ2 hδ3 hR K En hEn hρ hne
      hlc hC0 hC2 hC9def hKc hKc1 i0 Y hY0 hYKc ξ α hApp hLat F hF hFm hfar
  obtain ⟨tv, htype⟩ := mkType l (fun t => (g' t).1)
    (fun t => (((g' t).2.1 : ℤ) : ℚ) / ((l (g' t).1 : ℚ) - 1)) μ C9 Y hY0 hμ0 hμ1 hC90 Bk hBk
    pt.v hint hsize
  obtain ⟨dat, hdat⟩ : ∃ dat : TData l K En Bk, dat = ⟨⟨hh, g'⟩, tv⟩ := ⟨_, rfl⟩
  -- the descent
  have key : ∀ d : TData l K En Bk, d = ⟨⟨hh, g'⟩, tv⟩ → False := by
    intro d hd
    subst d
    have hhK : (hh : ℕ) ≤ K := Nat.le_of_lt_succ hh.2
    refine descent_contra (seqf ⟨⟨hh, g'⟩, tv⟩) N (by omega) (h0 _)
      (fun j => (pt.v j : ℚ)) fun n hnN hmemv => ?_
    have hout' : ∀ y ∈ zsf ⟨⟨hh, g'⟩, tv⟩ n, ¬(y ≤ Y ∧ Y < Omg N p ρ C9 * y) := by
      intro z hz hcon2
      have hzpos : 0 ≤ z := hz0 _ n z hz
      have hzys : z ∈ ys := hsub _ n hnN z hz
      have hOm : Omg N p ρ C9 ≤ Cf * k2 ^ 3 :=
        (omg_le s p K N δ0 C9 ρ k2 a1 cΩ hsR hδ0pos hC90 hρ hk2 hN ha1 hcΩ).trans
          (mul_le_mul_of_nonneg_right hcΩCf (pow_nonneg (by linarith) _))
      exact hout z hzys ⟨hcon2.1, lt_of_lt_of_le hcon2.2 (mul_le_mul_of_nonneg_right hOm hzpos)⟩
    exact hrun ⟨⟨hh, g'⟩, tv⟩ n Y (hThr n hnN) hout' pt htype hmemv
  exact key dat hdat

end TwoPrimesFlag
