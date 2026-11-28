import LeanCheck.PVGThreeShadow
import LeanCheck.PVGThreeEnumerationRate

/-! The general full-enumeration limit specialized to the published shadow sequence. -/

open Filter Topology
namespace PVG.Three.Shadow

lemma full_pair_surjective (i n : ℕ) (hn : r i < n) :
    ∃ k, I k = i ∧ nn k = n := by
  obtain ⟨k, hk⟩ := e_surj (show (n ^ 2 - Mx i) ^ 2 + i ∈ S from ⟨i, n, hn, rfl⟩)
  have hD : D k = n ^ 2 - Mx i := by
    unfold D
    rw [hk]
    exact code_sqrt hn
  have hI : I k = i := by
    unfold I
    rw [hk, hD]
    omega
  have hge := D_ge hn
  refine ⟨k, hI, ?_⟩
  unfold nn
  rw [hI, hD, Nat.sub_add_cancel (by omega : Mx i ≤ n ^ 2), Nat.sqrt_eq']

theorem tendsto_D_div_index_sq :
    Tendsto (fun k => (D k : ℝ) / (k + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
  have he : EnumerationRate.gap r I nn = D := by
    funext k
    have := spec k
    dsimp [EnumerationRate.gap, Mx] at *
    omega
  have h : EnumerationRate.Full r I nn := {
    above := fun k => (spec k).1
    surjective := full_pair_surjective
    ordered := by rw [he]; exact D_mono }
  simpa only [he] using EnumerationRate.tendsto_gap_div_index_sq h

end PVG.Three.Shadow
