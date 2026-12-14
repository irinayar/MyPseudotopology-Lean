import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.Parity

/-!
# TwoPrimesCollatz: the dual theorem for the maps `T_q`

For an odd integer `q` let `T_q n = n/2` (`n` even), `(q n + 1)/2` (`n` odd).  A parity word `u` is a list of booleans (`true` = odd step).
`Path q u n y` says: starting from `n`, the parities of `n, T_q n, ...` are the letters of `u`, and the end point is `y`.
`ones u` is the number of odd steps and `cval q u = ∑ q^(b-i) 2^(a_i)` (`a_1 < ... < a_b` the positions of the ones), defined by the recursion
`cval [] = 0`, `cval (false :: u) = 2 cval u`, `cval (true :: u) = q^(ones u) + 2 cval u`.

* `path_iff`: for odd `q`, `Path q u n y ↔ q^(ones u) * n + cval q u = 2^(length u) * y` (the identity `2^l T^l(n) = q^b n + c_u` together with its converse: an integer `n`
  with `q^b n = 2^l y - c_u` has the word `u` and `T^l n = y`).
* `dual`: `(∃ n, Path q u n y) ↔ q^(ones u) ∣ 2^(length u) * y - cval q u` (the dual theorem of the subsection on the inverse side of `T_q`:
  `y` is reached along `u` iff `2^l y ≡ c_u (mod q^b)`).

No cited theorem is used.
-/

namespace TwoPrimesTqQ

/-- number of odd steps of a parity word -/
def ones : List Bool → ℕ
  | [] => 0
  | false :: u => ones u
  | true :: u => ones u + 1

/-- `c_u`, by recursion on the word (the first letter is the first step) -/
def cval (q : ℤ) : List Bool → ℤ
  | [] => 0
  | false :: u => 2 * cval q u
  | true :: u => q ^ (ones u) + 2 * cval q u

/-- `Path q u n y`: from `n` the word `u` is read and the end point is `y`. -/
def Path (q : ℤ) : List Bool → ℤ → ℤ → Prop
  | [], n, y => y = n
  | false :: u, n, y => Even n ∧ Path q u (n / 2) y
  | true :: u, n, y => Odd n ∧ Path q u ((q * n + 1) / 2) y

theorem path_iff (q : ℤ) (hq : Odd q) :
    ∀ (u : List Bool) (n y : ℤ), Path q u n y ↔ q ^ (ones u) * n + cval q u = 2 ^ u.length * y := by
  intro u
  induction u with
  | nil =>
    intro n y
    simp only [Path, ones, cval, List.length_nil, pow_zero, one_mul, add_zero]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | cons e u ih =>
    intro n y
    cases e with
    | false =>
      simp only [Path, ones, cval, List.length_cons]
      rw [ih]
      constructor
      · rintro ⟨⟨k, hk⟩, h⟩
        have hn2 : n / 2 = k := by omega
        rw [hn2] at h
        have : n = 2 * k := by omega
        subst this
        rw [pow_succ]
        linarith
      · intro h
        have hodd : Odd (q ^ (ones u)) := hq.pow
        have heven : Even n := by
          by_contra hne
          have hn : Odd n := Int.not_even_iff_odd.mp hne
          have h1 : Odd (q ^ (ones u) * n) := hodd.mul hn
          have h2 : Even (2 ^ (u.length + 1) * y - 2 * cval q u) := by
            refine ⟨2 ^ u.length * y - cval q u, ?_⟩
            rw [pow_succ]; ring
          have h3 : q ^ (ones u) * n = 2 ^ (u.length + 1) * y - 2 * cval q u := by linarith
          rw [h3] at h1
          exact (Int.not_even_iff_odd.mpr h1) h2
        obtain ⟨k, hk⟩ := heven
        refine ⟨⟨k, hk⟩, ?_⟩
        have hn2 : n / 2 = k := by omega
        rw [hn2]
        subst hk
        rw [pow_succ] at h
        nlinarith [h]
    | true =>
      simp only [Path, ones, cval, List.length_cons]
      constructor
      · rintro ⟨hn, hp⟩
        obtain ⟨k, hk⟩ := hn
        obtain ⟨j, hj⟩ := hq
        have hev : (q * n + 1) % 2 = 0 := by
          subst hk; subst hj; ring_nf; omega
        have hm : 2 * ((q * n + 1) / 2) = q * n + 1 := by omega
        have h := (ih ((q * n + 1) / 2) y).mp hp
        calc q ^ (ones u + 1) * n + (q ^ ones u + 2 * cval q u)
            = q ^ ones u * (q * n + 1) + 2 * cval q u := by ring
          _ = q ^ ones u * (2 * ((q * n + 1) / 2)) + 2 * cval q u := by rw [hm]
          _ = 2 * (q ^ ones u * ((q * n + 1) / 2) + cval q u) := by ring
          _ = 2 * (2 ^ u.length * y) := by rw [h]
          _ = 2 ^ (u.length + 1) * y := by ring
      · intro h
        have hodd : Odd (q ^ (ones u)) := hq.pow
        have h2 : Even (2 ^ (u.length + 1) * y - 2 * cval q u) := by
          refine ⟨2 ^ u.length * y - cval q u, ?_⟩
          rw [pow_succ]; ring
        have h3 : q ^ (ones u) * (q * n + 1) = 2 ^ (u.length + 1) * y - 2 * cval q u := by
          have : q ^ (ones u + 1) * n + (q ^ ones u + 2 * cval q u) = q ^ (ones u) * (q * n + 1) + 2 * cval q u := by ring
          linarith
        have hev : Even (q * n + 1) := by
          by_contra hne
          have hodd2 : Odd (q * n + 1) := Int.not_even_iff_odd.mp hne
          have : Odd (q ^ (ones u) * (q * n + 1)) := hodd.mul hodd2
          rw [h3] at this
          exact (Int.not_even_iff_odd.mpr this) h2
        have hn : Odd n := by
          by_contra hne
          have hne' : Even n := Int.not_odd_iff_even.mp hne
          have : Even (q * n) := hne'.mul_left q
          have h4 : Odd (q * n + 1) := this.add_one
          exact (Int.not_even_iff_odd.mpr h4) hev
        refine ⟨hn, ?_⟩
        rw [ih]
        obtain ⟨m, hm⟩ := hev
        have hm2 : (q * n + 1) / 2 = m := by omega
        rw [hm2]
        have key : q ^ (ones u) * (m + m) + 2 * cval q u = 2 ^ (u.length + 1) * y := by
          rw [← hm]; linarith [h3]
        have e : 2 ^ (u.length + 1) * y = 2 * (2 ^ u.length * y) := by ring
        have : 2 * (q ^ (ones u) * m + cval q u) = 2 * (2 ^ u.length * y) := by linarith [key, e]
        linarith

theorem dual (q : ℤ) (hq : Odd q) (u : List Bool) (y : ℤ) :
    (∃ n, Path q u n y) ↔ q ^ (ones u) ∣ 2 ^ u.length * y - cval q u := by
  constructor
  · rintro ⟨n, hn⟩
    have := (path_iff q hq u n y).mp hn
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (path_iff q hq u n y).mpr (by linarith)⟩

/-! Concrete cycles of the draft: the cycles of `T_5` through `13` and `17` and the cycle `1 → 2` of `T_3`, with the value of `c_u` and the identity `2^l n = q^b n + c_u`. -/

theorem cycle13 : Path 5 [true, true, true, false, false, false, false] 13 13 := by
  simp [Path]; decide

theorem cycle13_id : ones [true, true, true, false, false, false, false] = 3 ∧
    cval 5 [true, true, true, false, false, false, false] = 39 ∧ 2 ^ 7 * (13 : ℤ) = 5 ^ 3 * 13 + 39 := by
  refine ⟨by decide, by simp [cval, ones], by norm_num⟩

theorem cycle17 : Path 5 [true, true, false, false, true, false, false] 17 17 := by
  simp [Path]; decide

theorem cycle17_id : ones [true, true, false, false, true, false, false] = 3 ∧
    cval 5 [true, true, false, false, true, false, false] = 51 ∧ 2 ^ 7 * (17 : ℤ) = 5 ^ 3 * 17 + 51 := by
  refine ⟨by decide, by simp [cval, ones], by norm_num⟩

theorem cycle_T3 : Path 3 [true, false] 1 1 := by
  simp [Path]

end TwoPrimesTqQ
