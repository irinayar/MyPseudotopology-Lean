import Mathlib

/-!
# PGseven, Proposition 3.9: a sparse set `Q` that meets every class `C(N;u,v)` infinitely

`inC N u v p` : `p` is an odd prime not dividing `u v` for which `u t^N ≡ -v (mod p)` is solvable.

* `inC_exists` : every `C(N;u,v)` (with `N ≥ 1`, `u ≠ 0`, `v ≠ 0`) has a member above any bound
  (an elementary proof: no theorem of Schur is used).
* `sparse_Q` : there is a strictly increasing sequence `q` of odd primes with `2^k < q k` (so the set of its values
  has fewer than `log₂ x` elements below `x`, density `0`) meeting every class `C(N;u,v)`, `N ≥ 1`, `u` and `v`
  coprime, `u ≠ 0`, `v` odd, in infinitely many primes.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

namespace PG
namespace SevenSparse

/-- The class `C(N;u,v)`: odd primes `p ∤ uv` with `u t^N ≡ -v (mod p)` solvable. -/
def inC (N : ℕ) (u v : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ u * v ∧ ∃ t : ℤ, (p : ℤ) ∣ u * t ^ N + v

theorem inC_exists (N : ℕ) (hN : 1 ≤ N) (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (b : ℕ) :
    ∃ p, b < p ∧ inC N u v p := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set M : ℤ := 4 * |u| * |v| * (b.factorial : ℤ) with hM
  have hfac : (0 : ℤ) < (b.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos b
  have hu' : 0 < |u| := abs_pos.2 hu
  have hv' : 0 < |v| := abs_pos.2 hv
  have hM4 : 4 ≤ M := by
    have h1 : (1 : ℤ) ≤ |u| := hu'
    have h2 : (1 : ℤ) ≤ |v| := hv'
    have h3 : (1 : ℤ) ≤ (b.factorial : ℤ) := hfac
    have : (1 : ℤ) ≤ |u| * |v| * (b.factorial : ℤ) := by
      calc (1 : ℤ) = 1 * 1 * 1 := by norm_num
        _ ≤ |u| * |v| * (b.factorial : ℤ) := by gcongr
    rw [hM]; nlinarith
  have hM0 : M ≠ 0 := by omega
  set g : ℤ := u * v ^ n * M ^ (n + 1) + 1 with hg
  have hMg : M ∣ g - 1 := by
    have : g - 1 = u * v ^ n * M ^ (n + 1) := by rw [hg]; ring
    rw [this]; exact Dvd.dvd.mul_left (dvd_pow_self M (by omega)) _
  have hg1 : g.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.1 h with h1 | h1
    · have : u * v ^ n * M ^ (n + 1) = 0 := by
        have : g = 1 := by exact_mod_cast h1
        rw [hg] at this; linarith
      have : u * v ^ n * M ^ (n + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ hv)) (pow_ne_zero _ hM0)
      contradiction
    · have hg' : g = -1 := by exact_mod_cast h1
      have h2 : M ∣ (2 : ℤ) := by
        have h3 : M ∣ g - 1 := hMg
        rw [hg'] at h3
        have : (-1 : ℤ) - 1 = -2 := by norm_num
        rw [this] at h3
        exact (dvd_neg).1 h3
      have := Int.le_of_dvd (by norm_num) h2
      omega
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
  have hpg' : (p : ℤ) ∣ g := Int.natCast_dvd.2 hpg
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hpM : ¬ (p : ℤ) ∣ M := by
    intro h
    have h1 : (p : ℤ) ∣ g - 1 := h.trans hMg
    have h2 : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = g - (g - 1) := by ring
      rw [this]; exact dvd_sub hpg' h1
    exact hpZ.not_dvd_one h2
  have hdvd : ∀ x : ℤ, x ∣ M → ¬ (p : ℤ) ∣ x := fun x hx h => hpM (h.trans hx)
  have hu_M : u ∣ M := by
    have h1 : u ∣ |u| := (dvd_abs u u).2 dvd_rfl
    rw [hM]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 4) _) _
  have hv_M : v ∣ M := by
    have h1 : v ∣ |v| := (dvd_abs v v).2 dvd_rfl
    rw [hM]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 (4 * |u|)) _
  have h2_M : (2 : ℤ) ∣ M := by
    have h4 : (2 : ℤ) ∣ 4 := by norm_num
    rw [hM]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4 _) _) _
  have hf_M : (b.factorial : ℤ) ∣ M := by rw [hM]; exact dvd_mul_left _ _
  have hp2 : p ≠ 2 := by
    intro h
    apply hpM
    rw [h]; exact_mod_cast h2_M
  have hbp : b < p := by
    by_contra hle
    have h1 : p ∣ b.factorial := Nat.dvd_factorial hp.pos (Nat.le_of_not_lt hle)
    have h2 : (p : ℤ) ∣ (b.factorial : ℤ) := Int.natCast_dvd_natCast.2 h1
    exact hpM (h2.trans hf_M)
  have hpuv : ¬ (p : ℤ) ∣ u * v := by
    intro h
    rcases hpZ.dvd_or_dvd h with h1 | h1
    · exact hdvd u hu_M h1
    · exact hdvd v hv_M h1
  refine ⟨p, hbp, hp, hp2, hpuv, v * M, ?_⟩
  have : u * (v * M) ^ (n + 1) + v = v * g := by rw [hg]; ring
  rw [this]
  exact Dvd.dvd.mul_left hpg' v

/-- The hypotheses on a triple `(N, u, v)` of Proposition 3.6 of PGseven. -/
def Valid (x : ℕ × ℤ × ℤ) : Prop :=
  1 ≤ x.1 ∧ x.2.1 ≠ 0 ∧ Odd x.2.2 ∧ IsCoprime x.2.1 x.2.2

/-- **Proposition 3.9 of PGseven.** A strictly increasing sequence `q` of odd primes with `2^k < q k` (so its set of
values has fewer than `log₂ x` elements below `x`, hence density `0`) such that for every valid triple the class
`C(N;u,v)` contains `q k` for arbitrarily large `k`. -/
theorem sparse_Q :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ k, (q k).Prime ∧ q k ≠ 2) ∧ (∀ k, 2 ^ k < q k) ∧
      ∀ (N : ℕ) (u v : ℤ), Valid (N, u, v) → ∀ m : ℕ, ∃ k, m < q k ∧ inC N u v (q k) := by
  let τ : ℕ → ℕ × ℤ × ℤ := fun j => Denumerable.ofNat (ℕ × ℤ × ℤ) (Nat.unpair j).1
  have hex : ∀ (b j : ℕ), ∃ p, b < p ∧ p.Prime ∧ p ≠ 2 ∧
      (Valid (τ j) → inC (τ j).1 (τ j).2.1 (τ j).2.2 p) := by
    intro b j
    by_cases hv : Valid (τ j)
    · obtain ⟨p, hbp, hp⟩ := inC_exists (τ j).1 hv.1 (τ j).2.1 (τ j).2.2 hv.2.1
        (by rintro h0; have := hv.2.2.1; rw [h0] at this; exact absurd this (by decide)) (max b 2)
      exact ⟨p, lt_of_le_of_lt (le_max_left _ _) hbp, hp.1, hp.2.1, fun _ => hp⟩
    · obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b + 3)
      exact ⟨p, by omega, hp, by omega, fun h => absurd h hv⟩
  choose pick hpick using hex
  let q : ℕ → ℕ := fun k => Nat.rec (pick 1 0) (fun k qk => pick (max (2 ^ qk) (2 ^ (k + 1))) (k + 1)) k
  have hq0 : q 0 = pick 1 0 := rfl
  have hqs : ∀ k, q (k + 1) = pick (max (2 ^ q k) (2 ^ (k + 1))) (k + 1) := fun k => rfl
  have hlt : ∀ k, 2 ^ k < q k := by
    intro k
    induction k with
    | zero => rw [hq0]; have := (hpick 1 0).1; simpa using this
    | succ k _ =>
      rw [hqs]
      exact lt_of_le_of_lt (le_max_right _ _) (hpick _ _).1
  have hmono : StrictMono q := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rw [hqs]
    exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_two_pow_self) (le_max_left _ _)) (hpick _ _).1.le
  have hprime : ∀ k, (q k).Prime ∧ q k ≠ 2 := by
    intro k
    cases k with
    | zero => rw [hq0]; exact ⟨(hpick 1 0).2.1, (hpick 1 0).2.2.1⟩
    | succ k => rw [hqs]; exact ⟨(hpick _ _).2.1, (hpick _ _).2.2.1⟩
  refine ⟨q, hmono, hprime, hlt, ?_⟩
  have hqall : ∀ k, Valid (τ k) → inC (τ k).1 (τ k).2.1 (τ k).2.2 (q k) := by
    intro k
    cases k with
    | zero => rw [hq0]; exact (hpick 1 0).2.2.2
    | succ k => rw [hqs]; exact (hpick _ _).2.2.2
  intro N u v hvalid m
  let x : ℕ × ℤ × ℤ := (N, u, v)
  let k : ℕ := Nat.pair (Encodable.encode x) m
  have hk : τ k = x := by
    show Denumerable.ofNat (ℕ × ℤ × ℤ) (Nat.unpair (Nat.pair (Encodable.encode x) m)).1 = x
    rw [Nat.unpair_pair]
    exact Denumerable.ofNat_encode x
  have hmk : m ≤ k := Nat.right_le_pair _ _
  have hqk : inC N u v (q k) := by
    have h := hqall k
    rw [hk] at h
    exact h hvalid
  exact ⟨k, lt_of_le_of_lt hmk (lt_of_lt_of_le (Nat.lt_two_pow_self) (hlt k).le), hqk⟩

end SevenSparse
end PG
