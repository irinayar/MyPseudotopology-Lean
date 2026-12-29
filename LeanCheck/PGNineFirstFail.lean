import Mathlib
import LeanCheck.PGEightIterFail

/-!
# PGnine, Theorem `thm:firstfail`: the combinatorial steps

* `digits_unique`: two digit vectors with digits at most `n` and the same value in base `n + 1`
  are equal (the step that forces degree `l = 1` in the weight bound).
* `multiplier_step`: if at infinitely many visits `T` every entry `T + g h * d` (`h ≤ M`) of a group
  has a multiplier `c ∈ [1, M]` with `c * (T + g h * d) ∈ S`, then for some `h < k ≤ M` and
  `c ∈ [1, M]` the number `c * (g k - g h) * d` is a recurring gap of `S` (the induction step of
  the failure at the prescribed step).
-/

namespace PG
namespace NineFirstFail
open PG.EightIterFail

theorem digits_expand (n b : ℕ) (g : ℕ → ℕ) :
    ∑ h ∈ Finset.range (b + 1), g h * (n + 1) ^ h =
      g 0 + (n + 1) * ∑ i ∈ Finset.range b, g (i + 1) * (n + 1) ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [pow_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem digits_unique (n : ℕ) :
    ∀ (b : ℕ) (e f : ℕ → ℕ), (∀ h, e h ≤ n) → (∀ h, f h ≤ n) →
      ∑ h ∈ Finset.range b, e h * (n + 1) ^ h = ∑ h ∈ Finset.range b, f h * (n + 1) ^ h →
      ∀ h < b, e h = f h := by
  intro b
  induction b with
  | zero => intro e f _ _ _ h hh; omega
  | succ b ih =>
    intro e f he hf hsum h hh
    rw [digits_expand, digits_expand] at hsum
    have h0 : e 0 = f 0 := by
      have := congrArg (· % (n + 1)) hsum
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (he 0)),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hf 0))] using this
    rcases h with _ | h
    · exact h0
    · rw [h0] at hsum
      have hrest := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (Nat.add_left_cancel hsum)
      exact ih (fun i => e (i + 1)) (fun i => f (i + 1)) (fun i => he _) (fun i => hf _)
        hrest h (by omega)

theorem multiplier_step (S : Set ℤ) (M : ℕ) (g : ℕ → ℤ) (hg : StrictMono g) (d : ℤ)
    (hd : d ≠ 0) (V : Set ℤ) (hV : V.Infinite)
    (hmult : ∀ T ∈ V, ∀ h ≤ M, ∃ c ∈ Finset.Icc (1 : ℤ) M, c * (T + g h * d) ∈ S) :
    ∃ c ∈ Finset.Icc (1 : ℤ) M, ∃ h k : ℕ, h < k ∧ k ≤ M ∧
      c * (g k - g h) * d ∈ gaps S := by
  classical
  choose! cT hcT hcS using hmult
  have hpair : ∀ T ∈ V, ∃ h k : ℕ, h < k ∧ k ≤ M ∧ cT T h = cT T k := by
    intro T hT
    have hcard : (Finset.Icc (1 : ℤ) M).card < (Finset.range (M + 1)).card := by simp
    obtain ⟨x, hx, y, hy, hxy, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := fun h : ℕ => cT T h)
        (fun h hh => hcT T hT h (by simpa [Nat.lt_succ_iff] using hh))
    simp only [Finset.mem_range] at hx hy
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · exact ⟨x, y, h1, by omega, heq⟩
    · exact ⟨y, x, h1, by omega, heq.symm⟩
  choose! hT kT hhk hkM hceq using hpair
  let Fs : Finset (ℕ × ℕ × ℤ) :=
    Finset.range (M + 1) ×ˢ (Finset.range (M + 1) ×ˢ Finset.Icc (1 : ℤ) M)
  have hτ : ∀ T : V, (hT T, kT T, cT T (hT T)) ∈ Fs := by
    intro T
    have a1 := hhk T T.2
    have a2 := hkM T T.2
    simp only [Fs, Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega, hcT T T.2 _ (by omega)⟩
  let f : V → Fs := fun T => ⟨(hT T, kT T, cT T (hT T)), hτ T⟩
  haveI : Infinite V := hV.to_subtype
  obtain ⟨⟨⟨h, k, c⟩, hy⟩, hinf⟩ := Finite.exists_infinite_fiber f
  have hfib : ∀ T : V, T ∈ f ⁻¹' {⟨(h, k, c), hy⟩} →
      hT T = h ∧ kT T = k ∧ cT T (hT T) = c := by
    intro T hT'
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hT'
    have := congrArg Subtype.val hT'
    simp only [f, Prod.mk.injEq] at this
    exact this
  obtain ⟨⟨T0, hT0⟩⟩ := hinf.nonempty
  obtain ⟨e1, e2, e3⟩ := hfib T0 hT0
  have hhk0 : h < k := by have := hhk T0 T0.2; omega
  have hkM0 : k ≤ M := by have := hkM T0 T0.2; omega
  have hc : c ∈ Finset.Icc (1 : ℤ) M := by
    simp only [Fs, Finset.mem_product] at hy; exact hy.2.2
  have hc0 : c ≠ 0 := by have := (Finset.mem_Icc.1 hc).1; omega
  refine ⟨c, hc, h, k, hhk0, hkM0, ?_, ?_⟩
  · have : g h < g k := hg hhk0
    exact mul_ne_zero (mul_ne_zero hc0 (by omega)) hd
  · let φ : (f ⁻¹' {⟨(h, k, c), hy⟩}) → ℤ := fun T => c * (((T : V) : ℤ) + g h * d)
    have hinj : Function.Injective φ := by
      intro a b hab
      have h1 := mul_left_cancel₀ hc0 hab
      have h2 : ((a : V) : ℤ) = ((b : V) : ℤ) := by linarith
      exact Subtype.ext (Subtype.ext h2)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨⟨T, hTF⟩, rfl⟩
    obtain ⟨f1, f2, f3⟩ := hfib T hTF
    have hkT := hkM T T.2
    have hhT := hhk T T.2
    refine ⟨?_, ?_⟩
    · have := hcS T T.2 (hT T) (by omega)
      rw [f3, f1] at this
      exact this
    · have := hcS T T.2 (kT T) hkT
      rw [← hceq T T.2, f3, f2] at this
      have e : c * ((T : ℤ) + g h * d) + c * (g k - g h) * d = c * ((T : ℤ) + g k * d) := by ring
      show c * ((T : ℤ) + g h * d) + c * (g k - g h) * d ∈ S
      rw [e]; exact this

end NineFirstFail
end PG
