import LeanCheck.TwoPrimesReachedUpper

/-!
# TwoPrimes: the solutions of targets which can be reached again and again

Theorem 6.39 of the article.  Let `E` be the largest of the numbers
`∑ λ(blocks) - (number of blocks - 1) R` over the divisions of the bases into blocks, let `θ` be
any targets, and suppose that for arbitrarily large heights some number solves the inequalities
with half of the constant `C`.  Then the numbers which solve them with `C` for arbitrarily large
heights have Hausdorff dimension exactly `E / R`, and if `E > 0` they form a residual set.

The subspace theorem is the **hypothesis** `SubspaceThm`, and the mass transference principle the
**hypothesis** `MassTransference`.
-/

namespace TwoPrimesFlag

open Finset Real Filter MeasureTheory TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio
open scoped ENNReal NNReal Topology

variable {s : ℕ}

theorem reached_dim (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hMT : MassTransference) (θ : Fin s → ℕ → ℝ) (C : ℝ)
    (hC : 0 < C) (R : ℝ) (hR : 1 < R)
    (hsolv : ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∃ x, Sol l θ (C / 2) R Y x)
    (E : ℝ) (hEmem : E ∈ valuesE l R) (hEmax : ∀ x ∈ valuesE l R, x ≤ E) :
    dimH (Wset l θ C R) = ENNReal.ofReal (E / R) ∧ (0 < E → Wset l θ C R ∈ residual ℝ) := by
  classical
  have hs0 : 0 < s := by omega
  have hR0 : 0 < R := by linarith
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  have hlamE : lamAll l ≤ E := by
    refine hEmax _ ⟨1, le_rfl, fun _ => 0, fun y => ⟨⟨0, hs0⟩, Subsingleton.elim _ _⟩, ?_⟩
    simp only [Fin.sum_univ_one, lamB_one l hs0, Nat.cast_one, sub_self, zero_mul, sub_zero]
  have hE1 : E ≤ 1 := by
    obtain ⟨k, hk, f, _, rfl⟩ := hEmem
    have h1 : ∑ t, lamB l f t ≤ (k : ℝ) := by
      have h2 : ∑ t, lamB l f t ≤ ∑ _t : Fin k, (1 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        rw [lamB]
        split_ifs with h
        · exact lam_le_one hl _ h
        · exact zero_le_one
      simpa using h2
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : ((k : ℝ) - 1) * 1 ≤ ((k : ℝ) - 1) * R :=
      mul_le_mul_of_nonneg_left hR.le (by linarith)
    linarith
  have hE0 : 0 ≤ E := le_trans hlc0 hlamE
  have hup : dimH (Wset l θ C R) ≤ ENNReal.ofReal (E / R) :=
    reached_upper l hl hs hST θ C hC.le R hR E hlamE hE1 fun k hk f hf =>
      hEmax _ ⟨k, by omega, f, hf, rfl⟩
  -- the balls, for every `d` below `E / R`
  have data : ∀ d : ℝ, 0 < d → d < E / R →
      ∃ (Y : ℕ → ℝ) (c : ℕ → ℝ → ℝ) (w ρ : ℕ → ℝ), (∀ k : ℕ, (k : ℝ) ≤ Y k) ∧ (∀ k, 0 < w k) ∧
        Tendsto w atTop (𝓝 0) ∧ (∀ k, 0 < ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
        (∀ᶠ k in atTop, ∀ z : ℝ, |z - c k z| ≤ w k) ∧
        (∀ᶠ k in atTop, ∀ z t : ℝ, |t - c k z| < ρ k → Sol l θ C R (Y k) t) ∧
        (∀ᶠ k in atTop, 2 * w k < ρ k ^ d) := by
    intro d hd0 hd
    rcases lt_or_eq_of_le hlamE with h | h
    · exact cover_data l hl hs hST θ C hC R hR hsolv E hEmem h d hd0 hd
    · have hEpos : 0 < E := by
        by_contra hc
        have : E / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hR0.le
        linarith
      exact grid_data l hl hs0 θ C hC R hR hsolv (h ▸ hEpos) d hd0 (h.symm ▸ hd)
  have hd1 : ∀ d : ℝ, d < E / R → d < 1 := by
    intro d hd
    refine lt_of_lt_of_le hd ?_
    rw [div_le_one hR0]; linarith
  refine ⟨le_antisymm hup ?_, fun hEpos => ?_⟩
  · rcases lt_or_eq_of_le hE0 with hEpos | hEz
    · have key : ∀ d : ℝ, 0 < d → d < E / R → ENNReal.ofReal d ≤ dimH (Wset l θ C R) := by
        intro d hd0 hd
        obtain ⟨Y, c, w, ρ, hY, hw, hwt, hρ, hρt, hnear, hsol, hwr⟩ := data d hd0 hd
        exact (engine_dim hMT l θ C R Y hY c w ρ hw hwt hρ hρt hnear hsol d hd0 (hd1 d hd)
          hwr).trans (dimH_mono Set.inter_subset_left)
      have hER : 0 < E / R := div_pos hEpos hR0
      have hlim : Tendsto (fun d : ℝ => ENNReal.ofReal d) (𝓝[<] (E / R))
          (𝓝 (ENNReal.ofReal (E / R))) :=
        (ENNReal.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hER)]
        with d h1 h2
      exact key d h2 h1
    · rw [← hEz, zero_div, ENNReal.ofReal_zero]
      exact zero_le
  · have hER : 0 < E / R := div_pos hEpos hR0
    obtain ⟨Y, c, w, ρ, hY, _, hwt, hρ, _, hnear, hsol, _⟩ :=
      data (E / R / 2) (by linarith) (by linarith)
    exact engine_residual l θ C R Y hY c w ρ hwt hρ hnear hsol

end TwoPrimesFlag
