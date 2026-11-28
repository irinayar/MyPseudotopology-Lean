import LeanCheck.PVGThreeConstruction
import LeanCheck.PVGThreeComparisons

/-!
# The constant-modulus example lies beyond the variable-window criterion

Every admissible positive-index construction with constant modulus is rigid,
yet no window-width sequence tending to infinity can satisfy window avoidance.
-/

open Filter Topology Set
namespace PVG.Three
open Two Q95 Lac
namespace Construction

variable [S0 : Md] [C0 : Choices]

theorem not_window_avoidance_const (N : ℕ) (hN : ∀ i, 1 ≤ i → Md.nu i = N)
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop) : ¬ WindowAvoidance L w := by
  intro ha
  have hN2 : 2 ≤ N := by simpa only [hN 1 (by omega)] using Md.two 1
  have hres : 1 % N ≠ 2 % N := by
    by_cases he : N = 2
    · subst N
      norm_num
    · have h2 : 2 < N := by omega
      rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt h2]
      omega
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hw.eventually (eventually_ge_atTop 1))
  obtain ⟨n, hn, hav⟩ := ha (Mx 2 + 1) (L K + r 2 + 2)
  have hchoose : ∃ i : ℕ, (i = 1 ∨ i = 2) ∧ n % N ≠ i % N := by
    by_cases hn1 : n % N = 1 % N
    · refine ⟨2, Or.inr rfl, ?_⟩
      rwa [hn1]
    · exact ⟨1, Or.inl rfl, hn1⟩
  obtain ⟨i, hi12, hkeep⟩ := hchoose
  have hi : 1 ≤ i := by rcases hi12 with rfl | rfl <;> omega
  have hi2 : i ≤ 2 := by rcases hi12 with rfl | rfl <;> omega
  have hr : r i ≤ r 2 := r_mono.monotone hi2
  have hn1 : n - 1 + 1 = n := by omega
  obtain ⟨k, m', q, hnm, he, hlo, hhi⟩ := window_of_kept i (n - 1) hi
    (by rw [hn1]; omega) (by rw [hn1, hN i hi]; exact hkeep)
  rw [hn1] at he
  have hp : Mx i - 1 < Mx 2 + 1 := by have := Mx_mono.monotone hi2; omega
  have hnm' : n < m' + 1 := by omega
  have hqbig : n ≤ q := by
    have hsq : (n + 1) ^ 2 ≤ (m' + 1) ^ 2 := Nat.pow_le_pow_left hnm' 2
    nlinarith
  have hk : K ≤ k := by
    by_contra hc
    have hL : L k ≤ L K := L_mono.monotone (by omega)
    omega
  have hwk := hK k hk
  exact hav k (m' + 1) (Mx i - 1) q hp hnm' he (by omega) hhi

theorem constant_construction_strict_comparison (N : ℕ) (hN : ∀ i, Md.nu i = N) :
    Rig (dyseq L) ∧ ∀ w : ℕ → ℕ, Tendsto w atTop atTop → ¬ WindowAvoidance L w :=
  ⟨rig_const N hN, not_window_avoidance_const N (fun i _ => hN i)⟩

end Construction
end PVG.Three
