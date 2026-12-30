import Mathlib

/-!
# PGnine, Question `q9:depths`: a prime set whose levels are all bad

For `P` = all primes larger than `3`, every `1 + 6n` has all prime factors larger than `3`,
and every nonzero multiple `6k` is the difference of `1 + 6(n+k)` and `1 + 6n` for every `n`.
-/

namespace PG
namespace NineSixProgression

theorem prime_factor_gt_three (n p : ℕ) (hp : p.Prime) (hd : p ∣ 1 + 6 * n) : 3 < p := by
  have h2 : p ≠ 2 := by
    rintro rfl
    omega
  have h3 : p ≠ 3 := by
    rintro rfl
    omega
  have := hp.two_le
  omega

theorem diff_eq (n k : ℕ) : (1 + 6 * (n + k) : ℤ) - (1 + 6 * n) = 6 * k := by
  ring

theorem diff_injective (k : ℕ) :
    Function.Injective (fun n : ℕ => ((1 + 6 * (n + k) : ℤ), (1 + 6 * n : ℤ))) := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  omega

end NineSixProgression
end PG
