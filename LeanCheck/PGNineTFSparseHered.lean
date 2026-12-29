import Mathlib
import LeanCheck.PGNineTFSparse

/-!
# PGnine, Proposition `prop:tfdensity` (3), second half

No `2`-element subset of `{3·4^j}` is recurrent in `Bsp = {2^k + 4^n : k ≤ n}` (`no_rec_pair`).
So `Bsp`, which is not translation-finite, is not hereditarily so.
-/

namespace PG
namespace NineTFSparseHered
open PG.NineTFValues PG.NineTFSparse

theorem odd_pow_sub_one {m : ℕ} (hm : 1 ≤ m) (b : ℕ) (hb : 2 ≤ b) (hbe : Even b) :
    Odd (b ^ m - 1) := by
  have h1 : 1 ≤ b ^ m := Nat.one_le_pow _ _ (by omega)
  have : Even (b ^ m) := (Nat.even_pow' (by omega)).2 hbe
  exact Nat.Even.sub_odd h1 this odd_one

theorem two_pow_odd_inj {i j u v : ℕ} (hu : Odd u) (hv : Odd v) (h : 2 ^ i * u = 2 ^ j * v) :
    i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exfalso
    have e : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [e, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have : Even (2 ^ (j - i) * v) := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right v
    rw [← h2] at this
    exact (Nat.not_even_iff_odd.2 hu) this
  · exact hij
  · exfalso
    have e : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← pow_add]; congr 1; omega
    rw [e, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have : Even (2 ^ (i - j) * u) := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right u
    rw [h2] at this
    exact (Nat.not_even_iff_odd.2 hv) this

/-- the same-block case: `2^k' = 2^k + (3·4^b - 3·4^a)` is impossible for `a < b` -/
theorem same_block (a b k k' : ℕ) (hab : a < b)
    (h : 2 ^ k' = 2 ^ k + (3 * 4 ^ b - 3 * 4 ^ a)) : False := by
  set c := b - a with hc
  have h4b : 4 ^ b = 4 ^ a * 4 ^ c := by rw [← pow_add]; congr 1; omega
  have hc1 : 1 ≤ c := by omega
  have h4c : 4 ≤ 4 ^ c := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
  have hpa : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hD : 3 * 4 ^ b - 3 * 4 ^ a = 4 ^ a * (3 * (4 ^ c - 1)) := by
    obtain ⟨e, he⟩ : ∃ e, 4 ^ c = e + 1 := ⟨4 ^ c - 1, by omega⟩
    have h3 : 3 * (4 ^ a * (e + 1)) = 4 ^ a * (3 * e) + 3 * 4 ^ a := by ring
    rw [h4b, he, h3, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hkk : k < k' := by
    have : 2 ^ k < 2 ^ k' := by
      rw [h]
      have : 0 < 4 ^ a * (3 * (4 ^ c - 1)) := Nat.mul_pos (by positivity) (by omega)
      omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  set m := k' - k with hm
  have h2k : 2 ^ k' = 2 ^ k * 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hm1 : 1 ≤ m := by omega
  have hpm : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have e1 : 2 ^ k * (2 ^ m - 1) = 2 ^ (2 * a) * (3 * (4 ^ c - 1)) := by
    have : (2 : ℕ) ^ (2 * a) = 4 ^ a := by rw [pow_mul]; norm_num
    rw [this, ← hD, Nat.mul_sub, Nat.mul_one, ← h2k, h]
    omega
  have hodd1 : Odd (2 ^ m - 1) := odd_pow_sub_one hm1 2 le_rfl even_two
  have hodd2 : Odd (3 * (4 ^ c - 1)) :=
    (by decide : Odd 3).mul (odd_pow_sub_one hc1 4 (by norm_num) (by decide))
  have hk := two_pow_odd_inj hodd1 hodd2 e1
  rw [hk] at e1
  have e2 := Nat.eq_of_mul_eq_mul_left (by positivity) e1
  -- 2^m - 1 = 3 (4^c - 1) with c ≥ 1
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have : m = 1 := by omega
    rw [this] at e2
    omega
  · have e3 : 2 ^ m = 4 * 2 ^ (m - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have e4 : 4 ^ c = 4 * 4 ^ (c - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e3, e4] at e2
    omega

theorem no_rec_pair (a b : ℕ) (hab : a < b) :
    {t : ℤ | ((3 * 4 ^ a : ℕ) : ℤ) + t ∈ Bsp ∧ ((3 * 4 ^ b : ℕ) : ℤ) + t ∈ Bsp}.Finite := by
  set D : ℕ := 3 * 4 ^ b - 3 * 4 ^ a with hDdef
  have hab' : 3 * 4 ^ a < 3 * 4 ^ b := by
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 4) hab
    omega
  let S : Finset (ℕ × ℕ) := Finset.range (D + 1) ×ˢ Finset.range (D + 1)
  refine ((S : Set (ℕ × ℕ)).toFinite.image
    (fun p : ℕ × ℕ => ((2 ^ p.2 : ℕ) : ℤ) + ((4 ^ p.1 : ℕ) : ℤ) - ((3 * 4 ^ a : ℕ) : ℤ))).subset ?_
  rintro t ⟨⟨n, k, hk, e1⟩, ⟨n', k', hk', e2⟩⟩
  have E : 2 ^ k' + 4 ^ n' = 2 ^ k + 4 ^ n + D := by
    have : ((2 ^ k' + 4 ^ n' : ℕ) : ℤ) = ((2 ^ k + 4 ^ n + D : ℕ) : ℤ) := by
      push_cast
      rw [hDdef, Nat.cast_sub hab'.le]
      push_cast at e1 e2 ⊢
      linarith
    exact_mod_cast this
  have hkn : 2 ^ k ≤ 4 ^ n := (Nat.pow_le_pow_right (by norm_num) hk).trans
    (Nat.pow_le_pow_left (by norm_num) n)
  have hkn' : 2 ^ k' ≤ 4 ^ n' := (Nat.pow_le_pow_right (by norm_num) hk').trans
    (Nat.pow_le_pow_left (by norm_num) n')
  have hnP : n < 4 ^ n := Nat.lt_pow_self (by norm_num)
  have hnD : n ≤ D := by
    rcases lt_trichotomy n' n with h | h | h
    · have : 4 * 4 ^ n' ≤ 4 ^ n := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h
      clear e1 e2
      generalize (2:ℕ) ^ k = P at *
      generalize (2:ℕ) ^ k' = P' at *
      omega
    · subst h
      exact absurd (by omega : 2 ^ k' = 2 ^ k + (3 * 4 ^ b - 3 * 4 ^ a))
        (fun h' => same_block a b k k' hab h')
    · have : 4 * 4 ^ n ≤ 4 ^ n' := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h
      clear e1 e2
      generalize (2:ℕ) ^ k = P at *
      generalize (2:ℕ) ^ k' = P' at *
      omega
  refine ⟨(n, k), ?_, ?_⟩
  · simp only [S, Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
    omega
  · simp only
    push_cast at e1 ⊢
    linarith

end NineTFSparseHered
end PG
