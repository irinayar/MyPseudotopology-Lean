import LeanCheck.TwoPrimesCountSizes

/-!
# TwoPrimes: the whole descent for one choice of the data
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- the descent for fixed data, at all depths
lemma data_run {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (L : ℕ) (hL : L ≠ 0)
    (P : ℝ) (hP0 : 0 ≤ P) (C2 lc : ℝ) (hC20 : 0 < C2) (hlcAll : lamAll l = lc)
    (R T δ0 : ℝ) (hR : 1 < R) (hT1 : 1 ≤ T) (hT2 : T ≤ 2) (hTR : T < R)
    (hTb : ∀ (k : ℕ), 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - lamAll l ≤ ((k : ℝ) - 1) * T)
    (hδ0pos : 0 < δ0) (hδ1 : δ0 ≤ (R - T) / 4)
    (K : ℕ) (ρ μ C9 : ℝ) (hρ : ρ = δ0 / ((K : ℝ) + 1)) (hμ0 : 0 < μ)
    (hμ : ((s + K : ℕ) : ℝ) * ((primes l).card + 1) * μ ≤ ρ / 4) (hC9 : R ≤ C9)
    (hK : h ≤ K) (bs : Fin h → Fin s) (θ : Fin h → ℚ) (E : ℕ) (e : Fin h → ℤ)
    (he : ∀ t, |e t| ≤ (E : ℤ)) (hθ : ∀ t, θ t = (e t : ℚ) / ((l (bs t) : ℚ) - 1)) (i0 : Fin s)
    (hIT : IntervalThm (primes l))
    (B : ℕ) (hBN : s + K + 2 ≤ B) (hBLg : (s + K + 2) * (Lg l * (E + 2)) ≤ B) (hBL : L ≤ B)
    (hBC : C2 ≤ (B : ℝ)) (hBP : 4 * (P + 1) * ((s : ℝ) + K + 2) ≤ (B : ℝ)) (hB2 : 2 ≤ B)
    (κ : Idx s h → Option ℕ → Option ℤ) (N p : ℕ) (hN : N = s + K) (hp : p = (primes l).card) :
    ∃ (seq : ℕ → Finset (Fin (s + h) → ℤ)) (zs : ℕ → Finset ℝ), seq 0 = ∅ ∧
      (∀ n, ((zs n).card : ℝ) ≤ mmax N p (dmin N p ρ C9)) ∧
      (∀ n, ∀ y ∈ zs n, (0 : ℝ) ≤ y) ∧
      ∀ (n : ℕ) (Y : ℝ), Thr N p ρ * log ((B ^ Gexp N ^ n : ℕ) : ℝ) ≤ Y →
        (∀ y ∈ zs n, ¬(y ≤ Y ∧ Y < Omg N p ρ C9 * y)) →
        ∀ H : Point l L P C2 lc R δ0 ρ bs θ i0 Y, HasType (primes l) bs θ μ C9 Y κ H.v →
          (fun j => (H.v j : ℚ)) ∈ sol (seq n) →
          (fun j => (H.v j : ℚ)) ∈ sol (seq (n + 1)) ∧
            Module.finrank ℚ (sol (seq (n + 1))) < Module.finrank ℚ (sol (seq n)) := by
  classical
  subst N p
  have hG1 : 1 ≤ Gexp (s + K) := by
    rw [Gexp]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (pow_ne_zero _ (by norm_num)))
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℕ → ℕ, ∀ n, Bd n = B ^ Gexp (s + K) ^ n := ⟨_, fun _ => rfl⟩
  have hBdB : ∀ n, B ≤ Bd n := fun n => by
    rw [hBd]
    exact Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 (Nat.one_le_pow _ _ hG1)) B
  have hBdsucc : ∀ n, Bd n ^ Gexp (s + K) = Bd (n + 1) := fun n => by
    rw [hBd, hBd, ← pow_mul, ← pow_succ]
  have hstep : ∀ (n : ℕ) (Rel : {Rel : Finset (Fin (s + h) → ℤ) //
        ∀ σ ∈ Rel, ∀ j, |σ j| ≤ (Bd n : ℤ)}),
      ∃ (Rel' : {Rel' : Finset (Fin (s + h) → ℤ) // ∀ σ ∈ Rel', ∀ j, |σ j| ≤ (Bd (n + 1) : ℤ)})
        (ys : Finset ℝ),
        (ys.card : ℝ) ≤ mmax (s + K) (primes l).card (dmin (s + K) (primes l).card ρ C9) ∧
        (∀ y ∈ ys, (0 : ℝ) ≤ y) ∧
        ∀ Y : ℝ, Thr (s + K) (primes l).card ρ * log (Bd n) ≤ Y →
          (∀ y ∈ ys, ¬(y ≤ Y ∧ Y < Omg (s + K) (primes l).card ρ C9 * y)) →
          ∀ H : Point l L P C2 lc R δ0 ρ bs θ i0 Y, HasType (primes l) bs θ μ C9 Y κ H.v →
            (fun j => (H.v j : ℚ)) ∈ sol Rel.1 →
            (fun j => (H.v j : ℚ)) ∈ sol Rel'.1 ∧
              Module.finrank ℚ (sol Rel'.1) < Module.finrank ℚ (sol Rel.1) := by
    intro n Rel
    obtain ⟨Rel', ys, _, hsize, hcard, hys0, hmain⟩ :=
      step l hl hs L hL P hP0 C2 lc hC20 hlcAll R T δ0 hR hT1 hT2 hTR hTb hδ0pos hδ1 K ρ μ C9
        hρ hμ0 hμ hC9 hK bs θ E e he hθ i0 hIT (Bd n)
        (hBN.trans (hBdB n)) (hBLg.trans (hBdB n)) (hBL.trans (hBdB n))
        (hBC.trans (by exact_mod_cast hBdB n)) (hBP.trans (by exact_mod_cast hBdB n))
        Rel.1 Rel.2 κ
    refine ⟨⟨Rel', fun σ hσ j => ?_⟩, ys, hcard, hys0, hmain⟩
    rw [← hBdsucc]
    exact hsize σ hσ j
  choose nxt ysf hcardf hys0f hmainf using hstep
  let seq : (n : ℕ) → {Rel : Finset (Fin (s + h) → ℤ) // ∀ σ ∈ Rel, ∀ j, |σ j| ≤ (Bd n : ℤ)} :=
    fun n => Nat.rec (motive := fun n => {Rel : Finset (Fin (s + h) → ℤ) //
        ∀ σ ∈ Rel, ∀ j, |σ j| ≤ (Bd n : ℤ)})
      ⟨∅, fun σ hσ => absurd hσ (notMem_empty σ)⟩ (fun n prev => nxt n prev) n
  have hseqs : ∀ n, seq (n + 1) = nxt n (seq n) := fun n => rfl
  refine ⟨fun n => (seq n).1, fun n => ysf n (seq n), rfl, fun n => hcardf n (seq n),
    fun n => hys0f n (seq n), fun n Y hY hout H htype hmemv => ?_⟩
  rw [← hBd] at hY
  have h5 := hmainf n (seq n) Y hY hout H htype hmemv
  rw [← hseqs] at h5
  exact h5

end TwoPrimesFlag
