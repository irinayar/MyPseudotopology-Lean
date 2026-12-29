import Mathlib
import LeanCheck.PGNineTFValues

/-!
# PGnine, Proposition `prop:tfinvariance`, part (3): dilations

For `k ≠ 0`: `R(kS) = kR(S)` (`gaps_dil`), `R^j(kB) = kR^j(B)` (`iter_dil`), and `kS` is
translation-finite exactly when `S` is (`tf_dil_iff`, `tf_iter_dil_iff`).
-/

namespace PG
namespace NineTFDilation
open PG.EightIterFail PG.NineTFValues

theorem gaps_dil {k : ℤ} (hk : k ≠ 0) (S : Set ℤ) :
    gaps ((fun x => k * x) '' S) = (fun x => k * x) '' gaps S := by
  ext d
  constructor
  · rintro ⟨hd, hinf⟩
    obtain ⟨t, ⟨s, hs, rfl⟩, ⟨s', hs', hs'e⟩⟩ := hinf.nonempty
    have h1 : k * s' = k * s + d := hs'e
    have hdk : d = k * (s' - s) := by rw [mul_sub]; linarith
    subst hdk
    refine ⟨s' - s, ⟨?_, ?_⟩, rfl⟩
    · intro h; apply hd; rw [h, mul_zero]
    · have key : {t | t ∈ (fun x => k * x) '' S ∧ t + k * (s' - s) ∈ (fun x => k * x) '' S} ⊆
          (fun u => k * u) '' {u | u ∈ S ∧ u + (s' - s) ∈ S} := by
        rintro t ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbe⟩⟩
        have hbe' : k * b = k * a + k * (s' - s) := hbe
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        have : b = a + (s' - s) := by
          apply mul_left_cancel₀ hk; rw [hbe', mul_add]
        rw [← this]; exact hb
      exact Set.Infinite.of_image (fun u => k * u) (hinf.mono key)
  · rintro ⟨e, ⟨he, hinf⟩, rfl⟩
    refine ⟨mul_ne_zero hk he, ?_⟩
    refine (Set.Infinite.image (mul_right_injective₀ hk).injOn hinf).mono ?_
    rintro t ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨⟨u, hu1, rfl⟩, ⟨u + e, hu2, by show k * (u + e) = k * u + k * e; ring⟩⟩

theorem tf_dil {k : ℤ} (hk : k ≠ 0) (S : Set ℤ) (hS : TF S) : TF ((fun x => k * x) '' S) := by
  intro X hX
  by_cases hres : ∃ x ∈ X, ∃ x' ∈ X, ¬ k ∣ x' - x
  · obtain ⟨x, hx, x', hx', hnd⟩ := hres
    refine ⟨{x, x'}, ?_, ?_⟩
    · intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    · refine Set.Finite.subset Set.finite_empty ?_
      intro t h
      exfalso
      obtain ⟨a, -, ha⟩ := h x (by simp)
      obtain ⟨b, -, hb⟩ := h x' (by simp)
      have ha' : k * a = x + t := ha
      have hb' : k * b = x' + t := hb
      exact hnd ⟨b - a, by rw [mul_sub]; linarith⟩
  · push Not at hres
    obtain ⟨x0, hx0⟩ := hX.nonempty
    have hX'X : X ⊆ (fun u => x0 + k * u) '' {u : ℤ | x0 + k * u ∈ X} := by
      intro x hx
      obtain ⟨u, hu⟩ := hres x0 hx0 x hx
      have e : x0 + k * u = x := by linarith
      exact ⟨u, by show x0 + k * u ∈ X; rw [e]; exact hx, e⟩
    have hX' : {u : ℤ | x0 + k * u ∈ X}.Infinite :=
      Set.Infinite.of_image (fun u => x0 + k * u) (hX.mono hX'X)
    obtain ⟨G, hG, hfin⟩ := hS _ hX'
    refine ⟨G.image (fun u => x0 + k * u), ?_, ?_⟩
    · intro z hz
      rw [Finset.coe_image] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      exact hG hu
    · have hGne : G.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        exact Set.infinite_univ (hfin.subset (fun t _ => by simp))
      obtain ⟨g, hg⟩ := hGne
      refine (hfin.image (fun t' => k * t' - x0)).subset ?_
      intro t ht
      obtain ⟨a, -, ha⟩ := ht (x0 + k * g) (Finset.mem_image_of_mem _ hg)
      have ha' : k * a = x0 + k * g + t := ha
      refine ⟨a - g, ?_, by show k * (a - g) - x0 = t; rw [mul_sub]; linarith⟩
      intro u hu
      obtain ⟨b, hb, hbe⟩ := ht (x0 + k * u) (Finset.mem_image_of_mem _ hu)
      have hbe' : k * b = x0 + k * u + t := hbe
      have : b = u + (a - g) := by
        apply mul_left_cancel₀ hk; rw [hbe', mul_add, mul_sub]; linarith
      rw [← this]; exact hb

theorem tf_of_dil {k : ℤ} (hk : k ≠ 0) (S : Set ℤ) (h : TF ((fun x => k * x) '' S)) : TF S := by
  intro X hX
  obtain ⟨F, hF, hfin⟩ := h _ (Set.Infinite.image (mul_right_injective₀ hk).injOn hX)
  refine ⟨F.preimage (fun x => k * x) ((mul_right_injective₀ hk).injOn), ?_, ?_⟩
  · intro g hg
    rw [Finset.mem_coe, Finset.mem_preimage] at hg
    obtain ⟨x, hx, hxe⟩ := hF hg
    rw [← mul_right_injective₀ hk hxe]; exact hx
  · refine (hfin.preimage (mul_right_injective₀ hk).injOn).subset ?_
    intro t ht x hx
    obtain ⟨g, -, rfl⟩ := hF hx
    have hg : g ∈ F.preimage (fun x => k * x) ((mul_right_injective₀ hk).injOn) := by
      rw [Finset.mem_preimage]; exact hx
    exact ⟨g + t, ht g hg, by show k * (g + t) = k * g + k * t; ring⟩

theorem tf_dil_iff {k : ℤ} (hk : k ≠ 0) (S : Set ℤ) : TF ((fun x => k * x) '' S) ↔ TF S :=
  ⟨tf_of_dil hk S, tf_dil hk S⟩

theorem iter_dil {k : ℤ} (hk : k ≠ 0) (B : Set ℤ) (j : ℕ) :
    gaps^[j] ((fun x => k * x) '' B) = (fun x => k * x) '' (gaps^[j] B) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, gaps_dil hk]

theorem tf_iter_dil_iff {k : ℤ} (hk : k ≠ 0) (B : Set ℤ) (j : ℕ) :
    TF (gaps^[j] ((fun x => k * x) '' B)) ↔ TF (gaps^[j] B) := by
  rw [iter_dil hk]; exact tf_dil_iff hk _

end NineTFDilation
end PG
