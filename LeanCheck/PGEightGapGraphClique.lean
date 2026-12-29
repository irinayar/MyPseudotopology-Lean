import Mathlib

/-!
# PGeight, Theorem `thm:gapgraphclique`: elementary steps

* `recurrent`: a finite set `S ⊆ ℤ` is recurrent in `B` if `S + t ⊆ B` for infinitely many `t`.
* `clique_recurrent`: if every difference of distinct points of an infinite set `X` lies in a
  set `R`, then every finite subset of `X` is recurrent in `R` (part (3)).
* `mul_gap`: if `B` is closed under multiplication, `{0, d}` is recurrent in `B` and `0 ≠ c ∈ B`,
  then `{0, c * d}` is recurrent in `B` (the inclusion `d B ⊆ R(B)` of part (2)).
* `scale_recurrent`: if `S` is recurrent in `B` and `d * B ⊆ R`, then `d • S` is recurrent in `R`
  (with `d ≠ 0`).
* `one_exception`: if the points of `S` are pairwise incongruent modulo `M`, then for each `t`
  at most one `x ∈ S` has `M ∣ x + t` (part (2)).
-/

namespace PG
namespace EightGapGraphClique

/-- `S` is recurrent in `B`: infinitely many integer translates of `S` lie in `B`. -/
def recurrent (S : Finset ℤ) (B : Set ℤ) : Prop :=
  {t : ℤ | ∀ x ∈ S, x + t ∈ B}.Infinite

theorem clique_recurrent (R X : Set ℤ) (hX : X.Infinite)
    (hcl : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → y - x ∈ R) (F : Finset ℤ) (hF : ↑F ⊆ X) :
    recurrent F R := by
  have hinf : (X \ ↑F).Infinite := hX.sdiff (Finset.finite_toSet F)
  have himg : ((fun x : ℤ => -x) '' (X \ ↑F)).Infinite :=
    hinf.image (fun a _ b _ h => neg_injective h)
  refine himg.mono ?_
  rintro _ ⟨x, ⟨hxX, hxF⟩, rfl⟩ f hf
  have hne : x ≠ f := fun h => hxF (h ▸ hf)
  simpa [sub_eq_add_neg] using hcl x hxX f (hF hf) hne

theorem mul_gap (B : Set ℤ) (hB : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) (d c : ℤ)
    (hd : recurrent {0, d} B) (hc : c ∈ B) (hc0 : c ≠ 0) : recurrent {0, c * d} B := by
  unfold recurrent at *
  have himg : ((fun t => c * t) '' {t : ℤ | ∀ x ∈ ({0, d} : Finset ℤ), x + t ∈ B}).Infinite :=
    hd.image (fun a _ b _ h => mul_left_cancel₀ hc0 h)
  refine himg.mono ?_
  rintro _ ⟨t, ht, rfl⟩ x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · have := hB c hc _ (ht 0 (by simp))
    simpa using this
  · have := hB c hc _ (ht d (by simp))
    simpa [mul_add] using this

theorem scale_recurrent (B R : Set ℤ) (d : ℤ) (hd0 : d ≠ 0) (hdR : ∀ b ∈ B, d * b ∈ R)
    (S : Finset ℤ) (hS : recurrent S B) : recurrent (S.image fun x => d * x) R := by
  unfold recurrent at *
  have himg : ((fun t => d * t) '' {t : ℤ | ∀ x ∈ S, x + t ∈ B}).Infinite :=
    hS.image (fun a _ b _ h => mul_left_cancel₀ hd0 h)
  refine himg.mono ?_
  rintro _ ⟨t, ht, rfl⟩ y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have := hdR _ (ht x hx)
  simpa [mul_add] using this

theorem one_exception (M : ℤ) (S : Finset ℤ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ M ∣ x - y) (t : ℤ) (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S)
    (hxt : M ∣ x + t) (hyt : M ∣ y + t) : x = y := by
  by_contra hne
  apply hS x hx y hy hne
  have := dvd_sub hxt hyt
  simpa using this

end EightGapGraphClique
end PG
