import LeanCheck.ThreePrimesNrM9

/-!
# ThreePrimesNrCritM32: the covering criterion for a ball element not divisible by `r`

The witness lattice at height `T` is taken in integer coordinates `z : Fin (c+1) → ℤ`, where
`z 0 = s` is the multiplier and `z i.succ` the integer subtracted at the `i`-th retained modulus;
`coordM32 z` are the coordinates whose largest modulus is the box norm.

* `lattice_crit`, `nrcrit_prop`: if there are `c + 1` linearly independent lattice vectors of norm
  at most `lam < 2 / ((c+1) r)`, then some lattice vector of norm less than `1` has `s` not
  divisible by `r`, and so some ball element `D s < D T` is not divisible by `r`.
* `lattice_cor`, `nrcrit_cor`: if every `0 < s < T` is at distance at least `eps` at some prime,
  `m eps < 1`, and `T > (c+1) r eps^(-c) / 2`, the same conclusion holds, with no restriction on
  the size of `(c+1) r`. Minkowski's second theorem is a hypothesis: independent vectors whose
  norm bounds `lam k` have product at most `m^c / T`.

The modulus `r ≥ 2` need only be coprime to `D`.
-/

namespace LeanCheck
namespace TVGPlus

open MixedPrime

/-- The box coordinates of a vector of the witness lattice. -/
noncomputable def coordM32 {c : ℕ} (q : Fin c → ℤ) (D m T : ℝ) (x : Fin (c + 1) → ℝ) :
    Fin (c + 1) → ℝ :=
  Fin.cons (x 0 / T) fun i => m * (D * x 0 - x i.succ * q i) / q i

lemma coordM32_zero {c : ℕ} (q : Fin c → ℤ) (D m T : ℝ) (x : Fin (c + 1) → ℝ) :
    coordM32 q D m T x 0 = x 0 / T := rfl

lemma coordM32_succ {c : ℕ} (q : Fin c → ℤ) (D m T : ℝ) (x : Fin (c + 1) → ℝ) (i : Fin c) :
    coordM32 q D m T x i.succ = m * (D * x 0 - x i.succ * q i) / q i := by
  simp [coordM32]

/-- `coordM32` is linear. -/
lemma coordM32_sum {c : ℕ} (q : Fin c → ℤ) (D m T : ℝ) {ι : Type*} (F : Finset ι) (w : ι → ℝ)
    (v : ι → Fin (c + 1) → ℝ) (t : Fin (c + 1)) :
    coordM32 q D m T (fun u => ∑ k ∈ F, w k * v k u) t
      = ∑ k ∈ F, w k * coordM32 q D m T (v k) t := by
  refine Fin.cases ?_ ?_ t
  · simp only [coordM32_zero, Finset.sum_div, mul_div_assoc]
  · intro i
    simp only [coordM32_succ]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- **The criterion for a lattice.** -/
theorem lattice_crit {c : ℕ} (q : Fin c → ℤ) (D m T : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (b : Fin (c + 1) → Fin (c + 1) → ℤ)
    (hli : LinearIndependent ℝ (fun k => fun u => (b k u : ℝ)))
    (lam : ℝ) (hb : ∀ k t, |coordM32 q D m T (fun u => (b k u : ℝ)) t| ≤ lam)
    (hlam : lam < 2 / (((c : ℝ) + 1) * r)) :
    ∃ z : Fin (c + 1) → ℤ, (∀ t, |coordM32 q D m T (fun u => (z u : ℝ)) t| < 1) ∧
      ¬ (r : ℤ) ∣ z 0 := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr0
  obtain ⟨B, hBv⟩ : ∃ B : Module.Basis (Fin (c + 1)) ℝ (Fin (c + 1) → ℝ),
      ⇑B = fun k => fun u => (b k u : ℝ) :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp),
      coe_basisOfLinearIndependentOfCardEqFinrank _ _⟩
  set e0 : Fin (c + 1) → ℝ := Pi.single 0 1 with he0
  set t : Fin (c + 1) → ℝ := fun k => B.repr ((-(1 / (r : ℝ))) • e0) k with ht
  have hexp : ∀ u, ∑ k, t k * (b k u : ℝ) = -(1 / (r : ℝ)) * e0 u := by
    intro u
    have h := congrFun (B.sum_repr ((-(1 / (r : ℝ))) • e0)) u
    rw [Finset.sum_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul, hBv] at h
    exact h
  set z : Fin (c + 1) → ℤ :=
    fun u => (if u = 0 then 1 else 0) + (r : ℤ) * ∑ k, round (t k) * b k u with hz
  have hzR : (fun u => (z u : ℝ))
      = fun u => ∑ k, (-(r : ℝ) * (t k - round (t k))) * (b k u : ℝ) := by
    funext u
    have h1 : (z u : ℝ) = e0 u + (r : ℝ) * ∑ k, (round (t k) : ℝ) * (b k u : ℝ) := by
      have h0 : e0 u = if u = 0 then (1 : ℝ) else 0 := by rw [he0, Pi.single_apply]
      rw [h0]
      simp only [hz]
      push_cast
      rfl
    have h2 : e0 u = -(r : ℝ) * ∑ k, t k * (b k u : ℝ) := by
      rw [hexp u]; field_simp
    have h3 : ∑ k, (-(r : ℝ) * (t k - round (t k))) * (b k u : ℝ)
        = -(r : ℝ) * ∑ k, t k * (b k u : ℝ)
          + (r : ℝ) * ∑ k, (round (t k) : ℝ) * (b k u : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h3, ← h2]
  refine ⟨z, ?_, ?_⟩
  · intro u
    rw [hzR, coordM32_sum q D m T Finset.univ (fun k => -(r : ℝ) * (t k - round (t k)))
      (fun k => fun u => (b k u : ℝ)) u]
    have hlam0 : 0 ≤ lam := le_trans (abs_nonneg _) (hb 0 0)
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (c + 1))),
        |(-(r : ℝ) * (t k - round (t k))) * coordM32 q D m T (fun u => (b k u : ℝ)) u|
          ≤ (r : ℝ) * (1 / 2) * lam := by
      intro k _
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hr0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_sub_round (t k)) (le_of_lt hr0))
        (hb k u) (abs_nonneg _) (by positivity)
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hden : (0 : ℝ) < ((c : ℝ) + 1) * r := by positivity
    rw [lt_div_iff₀ hden] at hlam
    push_cast
    nlinarith
  · intro h
    have h1 : (r : ℤ) ∣ 1 := by
      have e : z 0 = 1 + (r : ℤ) * ∑ k, round (t k) * b k 0 := by simp [hz]
      rw [e] at h
      exact (Int.dvd_add_left (dvd_mul_right _ _)).mp h
    have h2 : r ∣ 1 := by exact_mod_cast h1
    have := Nat.le_of_dvd one_pos h2
    omega

/-- **The corollary for a lattice**: a lower bound `m eps` for the norm of every nonzero vector and
the product bound of Minkowski's second theorem. -/
theorem lattice_cor {c : ℕ} (q : Fin c → ℤ) (D m T eps : ℝ) (hm : 0 < m) (hT : 0 < T)
    (heps : 0 < eps) (r : ℕ) (hr : 2 ≤ r)
    (hlow : ∀ z : Fin (c + 1) → ℤ, z ≠ 0 →
      ∃ t, m * eps ≤ |coordM32 q D m T (fun u => (z u : ℝ)) t|)
    (b : Fin (c + 1) → Fin (c + 1) → ℤ)
    (hli : LinearIndependent ℝ (fun k => fun u => (b k u : ℝ)))
    (lam : Fin (c + 1) → ℝ)
    (hb : ∀ k t, |coordM32 q D m T (fun u => (b k u : ℝ)) t| ≤ lam k)
    (hMink : ∏ k, lam k ≤ m ^ c / T)
    (hcrit : ((c : ℝ) + 1) * r / 2 / eps ^ c < T) :
    ∃ z : Fin (c + 1) → ℤ, (∀ t, |coordM32 q D m T (fun u => (z u : ℝ)) t| < 1) ∧
      ¬ (r : ℤ) ∣ z 0 := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hme0 : 0 < m * eps := mul_pos hm heps
  have hlow' : ∀ k, m * eps ≤ lam k := by
    intro k
    have hbk : b k ≠ 0 := by
      intro h
      have h0 : (fun u => (b k u : ℝ)) = 0 := by
        funext u; rw [h]; simp
      exact hli.ne_zero k h0
    obtain ⟨t, ht⟩ := hlow (b k) hbk
    exact le_trans ht (hb k t)
  have hup : ∀ k, lam k ≤ 1 / (T * eps ^ c) := by
    intro k
    have hprod : (m * eps) ^ c ≤ ∏ l ∈ Finset.univ.erase k, lam l := by
      have h := Finset.prod_le_prod₀ (s := Finset.univ.erase k) (f := fun _ => m * eps)
        (g := lam) (fun _ _ => le_of_lt hme0) (fun l _ => hlow' l)
      rwa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel] at h
    have hk0 : 0 ≤ lam k := le_trans (le_of_lt hme0) (hlow' k)
    have h1 : lam k * (m * eps) ^ c ≤ m ^ c / T := by
      calc lam k * (m * eps) ^ c ≤ lam k * ∏ l ∈ Finset.univ.erase k, lam l :=
            mul_le_mul_of_nonneg_left hprod hk0
        _ = ∏ l, lam l := Finset.mul_prod_erase _ _ (Finset.mem_univ k)
        _ ≤ m ^ c / T := hMink
    rw [le_div_iff₀ (mul_pos hT (pow_pos heps c))]
    rw [le_div_iff₀ hT, mul_pow] at h1
    have h2 : m ^ c * (lam k * (T * eps ^ c)) ≤ m ^ c * 1 := by
      rw [mul_one]
      calc m ^ c * (lam k * (T * eps ^ c)) = lam k * (m ^ c * eps ^ c) * T := by ring
        _ ≤ m ^ c := h1
    exact le_of_mul_le_mul_left h2 (pow_pos hm c)
  refine lattice_crit q D m T r hr b hli (1 / (T * eps ^ c))
    (fun k t => le_trans (hb k t) (hup k)) ?_
  have hden : (0 : ℝ) < ((c : ℝ) + 1) * r := by positivity
  rw [div_lt_div_iff₀ (mul_pos hT (pow_pos heps c)) hden, one_mul]
  rw [div_div, div_lt_iff₀ (mul_pos two_pos (pow_pos heps c))] at hcrit
  linarith

/-- A lattice vector of norm less than `1` with `r ∤ s` gives a ball element. -/
lemma ball_of_short {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (a : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (T : ℝ) (hT : 0 < T) (r : ℕ) (hcop : IsCoprime (r : ℤ) (Dprod S a : ℤ))
    (h : ∃ z : Fin ((retNrM9 S a m T).card + 1) → ℤ,
      (∀ t, |coordM32 (qNrM9 (retNrM9 S a m T)) (Dprod S a : ℝ) m T
        (fun u => (z u : ℝ)) t| < 1) ∧ ¬ (r : ℤ) ∣ z 0) :
    ∃ s : ℤ, 0 < s ∧ (s : ℝ) < T ∧ ¬ (r : ℤ) ∣ (Dprod S a : ℤ) * s ∧
      InBall S (1 / (m : ℝ)) ((Dprod S a : ℤ) * s) := by
  obtain ⟨z, hsmall, hrs⟩ := h
  have hsT : |(z 0 : ℝ)| < T := by
    have h := hsmall 0
    rw [coordM32_zero, abs_div, abs_of_pos hT, div_lt_one hT] at h
    exact h
  have hbox : ∀ i : Fin (retNrM9 S a m T).card, ∃ j : ℤ,
      (m : ℝ) * |((Dprod S a : ℤ) : ℝ) * (z 0) - j * qNrM9 (retNrM9 S a m T) i|
        < qNrM9 (retNrM9 S a m T) i := by
    intro i
    refine ⟨z i.succ, ?_⟩
    have hqi : (0 : ℝ) < qNrM9 (retNrM9 S a m T) i := by
      exact_mod_cast qNrM9_pos hS a m T i
    have h := hsmall i.succ
    rw [coordM32_succ, abs_div, abs_mul, abs_of_pos hqi, Nat.abs_cast, div_lt_one hqi] at h
    simpa using h
  exact ball_of_box hS a m hm T hT r hcop
    ⟨z 0, hrs, hsT, box_of_fin (retNrM9 S a m T) (Dprod S a) m (z 0) hbox⟩

/-- **The criterion** for prime-square ball elements. -/
theorem nrcrit_prop {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (a : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (T : ℝ) (hT : 0 < T) (r : ℕ) (hr : 2 ≤ r) (hcop : IsCoprime (r : ℤ) (Dprod S a : ℤ))
    (b : Fin ((retNrM9 S a m T).card + 1) → Fin ((retNrM9 S a m T).card + 1) → ℤ)
    (hli : LinearIndependent ℝ (fun k => fun u => (b k u : ℝ)))
    (lam : ℝ)
    (hb : ∀ k t, |coordM32 (qNrM9 (retNrM9 S a m T)) (Dprod S a : ℝ) m T
      (fun u => (b k u : ℝ)) t| ≤ lam)
    (hlam : lam < 2 / ((((retNrM9 S a m T).card : ℝ) + 1) * r)) :
    ∃ s : ℤ, 0 < s ∧ (s : ℝ) < T ∧ ¬ (r : ℤ) ∣ (Dprod S a : ℤ) * s ∧
      InBall S (1 / (m : ℝ)) ((Dprod S a : ℤ) * s) :=
  ball_of_short hS a m hm T hT r hcop (lattice_crit _ _ _ _ r hr b hli lam hb hlam)

/-- A nonzero lattice vector has norm at least `m eps` when no multiplier below `T` is closer. -/
lemma nrcrit_lower {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (a : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (T : ℝ) (hT : 0 < T) (eps : ℝ) (hme : (m : ℝ) * eps < 1)
    (hsep : ∀ s : ℤ, 0 < s → (s : ℝ) < T →
      ∃ p ∈ S, eps ≤ Pn (sqScales p) ((Dprod S a : ℤ) * s))
    (z : Fin ((retNrM9 S a m T).card + 1) → ℤ) (hz : z ≠ 0) :
    ∃ t, (m : ℝ) * eps ≤ |coordM32 (qNrM9 (retNrM9 S a m T)) (Dprod S a : ℝ) m T
      (fun u => (z u : ℝ)) t| := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_contra hcon
  have hall : ∀ t, |coordM32 (qNrM9 (retNrM9 S a m T)) (Dprod S a : ℝ) m T
      (fun u => (z u : ℝ)) t| < (m : ℝ) * eps :=
    fun t => lt_of_not_ge fun h => hcon ⟨t, h⟩
  have hqpos : ∀ i : Fin (retNrM9 S a m T).card, (0 : ℝ) < qNrM9 (retNrM9 S a m T) i :=
    fun i => by exact_mod_cast qNrM9_pos hS a m T i
  have hcoordi : ∀ i : Fin (retNrM9 S a m T).card,
      (m : ℝ) * |(Dprod S a : ℝ) * (z 0) - z i.succ * qNrM9 (retNrM9 S a m T) i|
        < (m : ℝ) * eps * qNrM9 (retNrM9 S a m T) i := by
    intro i
    have h := hall i.succ
    rw [coordM32_succ, abs_div, abs_mul, abs_of_pos (hqpos i), Nat.abs_cast,
      div_lt_iff₀ (hqpos i)] at h
    exact h
  have h0 := hall 0
  rw [coordM32_zero, abs_div, abs_of_pos hT, div_lt_iff₀ hT] at h0
  by_cases hs0 : z 0 = 0
  · obtain ⟨u, hu⟩ := Function.ne_iff.mp hz
    have hu0 : u ≠ 0 := by
      intro h
      subst h
      exact hu (by simpa using hs0)
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hu0
    have h := hcoordi i
    rw [hs0, Int.cast_zero, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (hqpos i)] at h
    have hj : (1 : ℝ) ≤ |(z i.succ : ℝ)| := by
      have : z i.succ ≠ 0 := by simpa using hu
      exact_mod_cast Int.one_le_abs this
    have h2 : (1 : ℝ) * qNrM9 (retNrM9 S a m T) i
        ≤ (m : ℝ) * (|(z i.succ : ℝ)| * qNrM9 (retNrM9 S a m T) i) := by
      have h3 : (qNrM9 (retNrM9 S a m T) i : ℝ)
          ≤ |(z i.succ : ℝ)| * qNrM9 (retNrM9 S a m T) i :=
        le_mul_of_one_le_left (le_of_lt (hqpos i)) hj
      rw [one_mul]
      exact le_trans h3 (le_mul_of_one_le_left
        (mul_nonneg (abs_nonneg _) (le_of_lt (hqpos i))) hm1)
    have h4 : (m : ℝ) * eps * qNrM9 (retNrM9 S a m T) i < 1 * qNrM9 (retNrM9 S a m T) i :=
      mul_lt_mul_of_pos_right hme (hqpos i)
    linarith
  · have hsT : |(z 0 : ℝ)| < T := by
      have : (m : ℝ) * eps * T < 1 * T := mul_lt_mul_of_pos_right hme hT
      linarith
    have hs' : 0 < |z 0| := abs_pos.mpr hs0
    have hcast : ((|z 0| : ℤ) : ℝ) = |(z 0 : ℝ)| := Int.cast_abs
    obtain ⟨p, hp, hP⟩ := hsep |z 0| hs' (by rw [hcast]; exact hsT)
    have htail : ((|z 0| : ℤ) : ℝ) / (m * T) < eps := by
      rw [hcast, div_lt_iff₀ (mul_pos hm0 hT)]
      nlinarith
    have hret : ∀ x ∈ retNrM9 S a m T,
        nrm (((Dprod S a : ℤ) * |z 0| : ℤ) / ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ)) < eps := by
      intro x hx
      obtain ⟨i, hqx⟩ : ∃ i : Fin (retNrM9 S a m T).card,
          (qNrM9 (retNrM9 S a m T) i : ℝ) = ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ) :=
        ⟨(retNrM9 S a m T).equivFin ⟨x, hx⟩, by rw [qNrM9_cast, Equiv.symm_apply_apply]⟩
      have hqx0 : (0 : ℝ) < ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ) := hqx ▸ hqpos i
      have h := hcoordi i
      rw [mul_assoc] at h
      have h' := lt_of_mul_lt_mul_left h (le_of_lt hm0)
      rw [hqx] at h'
      have key : ∀ j : ℤ,
          |((Dprod S a : ℝ) * |(z 0 : ℝ)|) - j * ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ)|
            < eps * ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ) →
          nrm (((Dprod S a : ℤ) * |z 0| : ℤ) / ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ)) < eps := by
        intro j hj
        refine lt_of_le_of_lt (nrm_le_sub_int _ j) ?_
        have e : (((Dprod S a : ℤ) * |z 0| : ℤ) : ℝ) / ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ) - j
            = ((Dprod S a : ℝ) * |(z 0 : ℝ)| - j * ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ))
              / ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ) := by
          rw [Int.cast_mul, hcast, Int.cast_natCast, sub_div, mul_div_assoc (j : ℝ),
            div_self (ne_of_gt hqx0), mul_one]
        rw [e, abs_div, abs_of_pos hqx0, div_lt_iff₀ hqx0]
        exact hj
      rcases le_or_gt 0 (z 0 : ℝ) with hsign | hsign
      · refine key (z i.succ) ?_
        rw [abs_of_nonneg hsign]
        exact h'
      · refine key (-z i.succ) ?_
        rw [abs_of_neg hsign]
        have e : (Dprod S a : ℝ) * -(z 0 : ℝ)
              - ((-z i.succ : ℤ) : ℝ) * ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ)
            = -((Dprod S a : ℝ) * (z 0 : ℝ)
              - (z i.succ : ℝ) * ((x.1 ^ (x.2 ^ 2) : ℕ) : ℝ)) := by
          rw [Int.cast_neg]; ring
        rw [e, abs_neg]
        exact h'
    have := pn_lt_of_retained hS a m hm T hT |z 0| (le_of_lt hs') eps htail hret p hp
    linarith

/-- **The corollary** for prime-square ball elements. -/
theorem nrcrit_cor {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (a : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (T : ℝ) (hT : 0 < T) (r : ℕ) (hr : 2 ≤ r) (hcop : IsCoprime (r : ℤ) (Dprod S a : ℤ))
    (eps : ℝ) (heps : 0 < eps) (hme : (m : ℝ) * eps < 1)
    (hsep : ∀ s : ℤ, 0 < s → (s : ℝ) < T →
      ∃ p ∈ S, eps ≤ Pn (sqScales p) ((Dprod S a : ℤ) * s))
    (b : Fin ((retNrM9 S a m T).card + 1) → Fin ((retNrM9 S a m T).card + 1) → ℤ)
    (hli : LinearIndependent ℝ (fun k => fun u => (b k u : ℝ)))
    (lam : Fin ((retNrM9 S a m T).card + 1) → ℝ)
    (hb : ∀ k t, |coordM32 (qNrM9 (retNrM9 S a m T)) (Dprod S a : ℝ) m T
      (fun u => (b k u : ℝ)) t| ≤ lam k)
    (hMink : ∏ k, lam k ≤ (m : ℝ) ^ (retNrM9 S a m T).card / T)
    (hcrit : (((retNrM9 S a m T).card : ℝ) + 1) * r / 2 / eps ^ (retNrM9 S a m T).card < T) :
    ∃ s : ℤ, 0 < s ∧ (s : ℝ) < T ∧ ¬ (r : ℤ) ∣ (Dprod S a : ℤ) * s ∧
      InBall S (1 / (m : ℝ)) ((Dprod S a : ℤ) * s) :=
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  ball_of_short hS a m hm T hT r hcop
    (lattice_cor _ _ _ _ eps hm0 hT heps r hr
      (fun z hz => nrcrit_lower hS a m hm T hT eps hme hsep z hz) b hli lam hb hMink hcrit)

end TVGPlus
end LeanCheck
