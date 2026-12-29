import Mathlib
import LeanCheck.PGNineTFIdeal
import LeanCheck.PGNineUnions
import LeanCheck.PGNineTFInvariance

/-!
# PGnine, Theorem `thm:mixedunions`: the abstract steps

`U B J` is the union of the iterates `R^j(B)`, `j ∈ J`.
* `U_succ_subset_gaps`: `U_{J+1}(B) ⊆ R(U_J(B))`;
* `depth_ideal`: if all iterates and `U_H(B)` are translation-finite and `U_I(B)` fails for every
  infinite `I ⊆ D`, then for `J ⊆ H ∪ D`, `U_J(B)` is translation-finite iff `J ∩ D` is finite;
* `gaps_U_not_tf`: then `R(U_H(B))` is not translation-finite (index exactly one);
* `two_rows`: two distinct rows cannot both be divisible by a large power of `2` after the same shift;
* `depth_bound`: the final contradiction `j' ≤ v + 4lc ≤ r(1+4c) < h_r ≤ j'`.
-/

namespace PG
namespace NineMixedUnions
open PG.EightIterFail PG.NineTFValues PG.NineTFIdeal PG.NineUnions PG.NineTFInvariance

def U (B : Set ℤ) (J : Set ℕ) : Set ℤ := ⋃ j ∈ J, gaps^[j] B

theorem U_mono {B : Set ℤ} {J J' : Set ℕ} (h : J ⊆ J') : U B J ⊆ U B J' := by
  intro z hz
  simp only [U, Set.mem_iUnion] at hz ⊢
  obtain ⟨j, hj, hz⟩ := hz
  exact ⟨j, h hj, hz⟩

theorem U_succ_subset_gaps (B : Set ℤ) (J : Set ℕ) :
    U B ((· + 1) '' J) ⊆ gaps (U B J) := by
  intro z hz
  simp only [U, Set.mem_iUnion, Set.mem_image] at hz
  obtain ⟨_, ⟨j, hj, rfl⟩, hz⟩ := hz
  rw [Function.iterate_succ_apply'] at hz
  have hsub : gaps^[j] B ⊆ U B J := by
    intro w hw
    simp only [U, Set.mem_iUnion]
    exact ⟨j, hj, hw⟩
  exact iter_mono 1 hsub hz

theorem tf_U_finite (B : Set ℤ) (hfin : ∀ j, TF (gaps^[j] B)) {I : Set ℕ} (hI : I.Finite) :
    TF (U B I) := by
  obtain ⟨m, hm⟩ := hI.bddAbove
  refine tf_subset ?_ (tf_biUnion (fun j => gaps^[j] B) m (fun j _ => hfin j))
  intro z hz
  simp only [U, Set.mem_iUnion] at hz
  obtain ⟨j, hj, hz⟩ := hz
  simp only [Set.mem_iUnion, Finset.mem_range]
  exact ⟨j, Nat.lt_succ_of_le (hm hj), hz⟩

theorem depth_ideal (B : Set ℤ) (H D J : Set ℕ)
    (hfin : ∀ j, TF (gaps^[j] B)) (hH : TF (U B H))
    (hD : ∀ I ⊆ D, I.Infinite → ¬ TF (U B I)) (hJ : J ⊆ H ∪ D) :
    TF (U B J) ↔ (J ∩ D).Finite := by
  constructor
  · intro hT
    by_contra hinf
    exact hD (J ∩ D) Set.inter_subset_right hinf
      (tf_subset (U_mono Set.inter_subset_left) hT)
  · intro hF
    refine tf_subset ?_ (tf_union hH (tf_U_finite B hfin hF))
    intro z hz
    simp only [U, Set.mem_iUnion] at hz
    obtain ⟨j, hj, hz⟩ := hz
    rcases hJ hj with h | h
    · left; simp only [U, Set.mem_iUnion]; exact ⟨j, h, hz⟩
    · right; simp only [U, Set.mem_iUnion]; exact ⟨j, ⟨hj, h⟩, hz⟩

theorem gaps_U_not_tf (B : Set ℤ) (H G : Set ℕ) (hG : G ⊆ H)
    (hfail : ¬ TF (U B ((· + 1) '' G))) : ¬ TF (gaps (U B H)) := by
  intro hT
  exact hfail (tf_subset ((U_mono (Set.image_mono hG)).trans (U_succ_subset_gaps B H)) hT)

theorem two_rows (x x' y : ℤ) (m : ℕ) (hne : x ≠ x') (h1 : (2 : ℤ) ^ m ∣ x + y)
    (h2 : (2 : ℤ) ^ m ∣ x' + y) : (2 : ℤ) ^ m ≤ |x - x'| := by
  have hd : (2 : ℤ) ^ m ∣ x - x' := by
    have := dvd_sub h1 h2
    rwa [show x + y - (x' + y) = x - x' by ring] at this
  exact Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hne)) ((dvd_abs _ _).2 hd)

theorem depth_bound (j' v l c r h : ℕ) (hj : j' ≤ v + 4 * l * c) (hl : l ≤ v) (hr : v ≤ r)
    (hh : r * (1 + 4 * c) < h) (hjh : h ≤ j') : False := by
  have h1 : 4 * l * c ≤ 4 * v * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 4 hl)
  have h2 : v * (1 + 4 * c) ≤ r * (1 + 4 * c) := Nat.mul_le_mul_right _ hr
  have h3 : v + 4 * v * c = v * (1 + 4 * c) := by ring
  omega

end NineMixedUnions
end PG
