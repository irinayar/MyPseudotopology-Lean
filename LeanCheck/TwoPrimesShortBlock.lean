import Mathlib
import LeanCheck.TwoPrimesBlockRelation
import LeanCheck.TwoPrimesTwoGap

/-!
# TwoPrimes: no very small solutions, and shorter blocks

Let `p i`, `i < s`, `s ≥ 2`, be bases `2 ≤ p i ≤ Pm`, and `P_i(Y) = p_i ^ ⌊Y / log p_i⌋`.
The theorem of Evertse on sums of `S`-units is assumed, in the form `EvertseUpTo`.

* `no_small_solution`: for `D ≠ 0` and `η > 0` and all large `Y` there are no integers `t i` with
  `∑ t i * P_i(Y) = D` and `|t i| ≤ exp ((1/(s-1) - η) Y)`.  The bases need not be coprime.
* `short_relation_in_short_block`: for pairwise coprime bases, `D ≠ 0`, `L ≥ 0`, `θ > 0` and all large `A`, if for every `Y` in
  `[A, (1+θ) A]` there are `t` with `∑ t i * P_i(Y) = D` and `|t i| ≤ L * exp (Y/(s-1))`, then for every
  `ε > 0` there are `Y` in the same block and integers `r ≠ 0` with `∑ r i * P_i(Y) = 0` and
  `|r i| ≤ ((1 + Pm) * L + ε) * exp (Y/(s-1))`.
-/

namespace TwoPrimesShortBlock

open Finset TwoPrimesTwoGap TwoPrimesBlockRelation

/-- Corollary 1 of Evertse, *On sums of S-units and linear recurrences* (1984), for sums of at most `M`
terms and the primes which divide `N`.  `primePart N x` is the largest divisor of `|x|` prime to `N`. -/
def EvertseUpTo (N M : ℕ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∃ κ : ℝ, 0 < κ ∧ ∀ m : ℕ, m ≤ M → ∀ w : Fin m → ℤ,
    ∑ i, w i = 0 → univ.gcd w = 1 →
    (∀ t : Finset (Fin m), t.Nonempty → t ≠ univ → ∑ i ∈ t, w i ≠ 0) →
    ∀ i, κ * (|w i| : ℝ) ^ d ≤ ∏ j, (primePart N (w j) : ℝ)

/-- The same theorem for a family indexed by any finite type with at most `M` members. -/
lemma evertse_finite {N M : ℕ} (hE : EvertseUpTo N M) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ M → ∀ w : ι → ℤ,
      ∑ i, w i = 0 → univ.gcd w = 1 →
      (∀ t : Finset ι, t.Nonempty → t ≠ univ → ∑ i ∈ t, w i ≠ 0) →
      ∀ i, κ * (|w i| : ℝ) ^ d ≤ ∏ j, (primePart N (w j) : ℝ) := by
  obtain ⟨κ, hκ, h⟩ := hE d hd0 hd1
  refine ⟨κ, hκ, fun ι _ _ hc w hsum hgcd hpart i => ?_⟩
  set e := Fintype.equivFin ι with he
  have hsum' : ∑ k, w (e.symm k) = 0 := by
    rw [Equiv.sum_comp e.symm w]; exact hsum
  have hgcd' : univ.gcd (fun k => w (e.symm k)) = 1 := by
    have h1 : univ.gcd (fun k => w (e.symm k)) ∣ univ.gcd w := by
      refine Finset.dvd_gcd fun j _ => ?_
      have := Finset.gcd_dvd (f := fun k => w (e.symm k)) (mem_univ (e j))
      simpa using this
    rw [hgcd] at h1
    exact Int.eq_one_of_dvd_one
      (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) h1
  have hpart' : ∀ t : Finset (Fin (Fintype.card ι)), t.Nonempty → t ≠ univ →
      ∑ k ∈ t, w (e.symm k) ≠ 0 := by
    intro t ht htu
    have h1 : ∑ k ∈ t, w (e.symm k) = ∑ j ∈ t.map e.symm.toEmbedding, w j := by
      rw [Finset.sum_map]; rfl
    rw [h1]
    refine hpart _ (ht.map) fun hu => htu ?_
    refine Finset.eq_univ_of_card t ?_
    have := congrArg Finset.card hu
    rw [Finset.card_map, Finset.card_univ] at this
    rw [this, Fintype.card_fin]
  have := h (Fintype.card ι) hc (fun k => w (e.symm k)) hsum' hgcd' hpart' (e i)
  have h2 : ∏ k, (primePart N (w (e.symm k)) : ℝ) = ∏ j, (primePart N (w j) : ℝ) :=
    Equiv.prod_comp e.symm (fun j => (primePart N (w j) : ℝ))
  rw [h2] at this
  simpa using this

set_option maxHeartbeats 1000000 in
-- one long argument with real logarithms
theorem no_small_solution {s : ℕ} (hs : 2 ≤ s) (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hE : EvertseUpTo (∏ i, p i) (s + 1))
    (D : ℤ) (hD : D ≠ 0) (η : ℝ) (hη : 0 < η) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ t : Fin s → ℤ,
      (∀ i, |(t i : ℝ)| ≤ Real.exp ((1 / ((s : ℝ) - 1) - η) * Y)) →
      (∑ i, t i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) ≠ D := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  set N : ℕ := ∏ i, p i with hN
  have hNpos : 0 < N := Finset.prod_pos fun i _ => by have := hp i; omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  set β : ℝ := (s : ℝ) / ((s : ℝ) - 1) with hβ
  have hβ1 : β = 1 + 1 / ((s : ℝ) - 1) := by rw [hβ]; field_simp; ring
  have hβ0 : 0 < β := by rw [hβ]; apply div_pos <;> linarith
  set μ : ℝ := min η 1 with hμ
  have hμ0 : 0 < μ := lt_min hη one_pos
  have hμη : μ ≤ η := min_le_left _ _
  have hμ1 : μ ≤ 1 := min_le_right _ _
  set d : ℝ := 1 - μ / (4 * s) with hd
  have h4s : (0 : ℝ) < 4 * s := by linarith
  have hsmall : μ / (4 * s) ≤ 1 / 8 := by
    rw [div_le_iff₀ h4s]; nlinarith
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd1 : d < 1 := by
    have : 0 < μ / (4 * s) := div_pos hμ0 h4s
    rw [hd]; linarith
  have hβd : β * (1 - d) = μ / (4 * ((s : ℝ) - 1)) := by
    rw [hd, hβ]
    have : (s : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨κ, hκ, hEv⟩ := evertse_finite hE d hd0 hd1
  set c0 : ℝ := min (3 / (4 * ((s : ℝ) - 1))) (η / 2) with hc0
  have hc00 : 0 < c0 := lt_min (div_pos (by norm_num) (by linarith)) (by linarith)
  have hDR : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have hDR0 : (0 : ℝ) < |(D : ℝ)| := by linarith
  set C : ℝ := 2 * Real.log |(D : ℝ)| + Real.log N - Real.log κ with hC
  refine ⟨max 1 (C / c0 + 1), fun Y hY t ht hsum => ?_⟩
  have hY1 : (1 : ℝ) ≤ Y := le_trans (le_max_left _ _) hY
  have hY0 : 0 ≤ Y := by linarith
  have hYC : C < c0 * Y := by
    have h1 : C / c0 + 1 ≤ Y := le_trans (le_max_right _ _) hY
    have h2 : C / c0 < Y := by linarith
    rw [div_lt_iff₀ hc00] at h2
    linarith
  set P : Fin s → ℕ := fun i => p i ^ ⌊Y / Real.log (p i)⌋₊ with hPdef
  set x : Fin s → ℤ := fun i => t i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊ with hxdef
  have hxP : ∀ i, x i = t i * (P i : ℤ) := fun i => by
    rw [hxdef, hPdef]; push_cast; rfl
  have hP0 : ∀ i, 0 < P i := fun i => pow_pos (by have := hp i; omega) _
  have hPR : ∀ i, (0 : ℝ) < P i := fun i => by exact_mod_cast hP0 i
  have hPlog : ∀ i, P i = p i ^ Nat.log (p i) ⌊Real.exp Y⌋₊ := fun i => by
    rw [hPdef]; simp only; rw [floor_div_log Y hY0]
  have hfl1 : 1 ≤ ⌊Real.exp Y⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hY0)
  have hPup : ∀ i, (P i : ℝ) ≤ Real.exp Y := by
    intro i
    have h1 : P i ≤ ⌊Real.exp Y⌋₊ := by
      rw [hPlog i]; exact Nat.pow_log_le_self _ (by omega)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.exp_pos Y).le)
  have hPlow : ∀ i, Real.exp Y < (P i : ℝ) * p i := by
    intro i
    have h1 : ⌊Real.exp Y⌋₊ < p i ^ (Nat.log (p i) ⌊Real.exp Y⌋₊ + 1) :=
      Nat.lt_pow_succ_log_self (by have := hp i; omega) _
    rw [pow_succ, ← hPlog i] at h1
    have h2 : Real.exp Y < (⌊Real.exp Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (⌊Real.exp Y⌋₊ : ℝ) + 1 ≤ (P i : ℝ) * p i := by exact_mod_cast h1
    linarith
  -- a smallest set of terms which adds up to `D`
  set F : Finset (Finset (Fin s)) := univ.powerset.filter (fun I => ∑ i ∈ I, x i = D) with hF
  have hFne : F.Nonempty := ⟨univ, by
    rw [hF, mem_filter, mem_powerset]; exact ⟨Subset.refl _, hsum⟩⟩
  obtain ⟨I, hIF, hmin⟩ := F.exists_min_image Finset.card hFne
  have hIsum : ∑ i ∈ I, x i = D := (mem_filter.1 hIF).2
  have hmin' : ∀ J : Finset (Fin s), ∑ i ∈ J, x i = D → I.card ≤ J.card := fun J hJ =>
    hmin J (by rw [hF, mem_filter, mem_powerset]; exact ⟨subset_univ _, hJ⟩)
  have hIne : I.Nonempty := by
    rcases I.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hIsum; exact absurd hIsum.symm hD
    · exact h
  have hnovan : ∀ J ⊆ I, J.Nonempty → ∑ i ∈ J, x i ≠ 0 := by
    intro J hJI hJ h0
    have h1 : ∑ i ∈ I \ J, x i = D := by
      have := Finset.sum_sdiff (f := x) hJI
      rw [h0, add_zero] at this
      rw [this]; exact hIsum
    have h2 := hmin' _ h1
    rw [Finset.card_sdiff_of_subset hJI] at h2
    have h3 := hJ.card_pos
    have h4 := Finset.card_le_card hJI
    omega
  -- the sum with the term `-D`
  set y : Option I → ℤ := fun o => o.elim (-D) (fun i => x i.1) with hy
  have hy0 : y none = -D := rfl
  have hys : ∀ i : I, y (some i) = x i.1 := fun _ => rfl
  have hyne : ∀ o, y o ≠ 0 := by
    intro o
    cases o with
    | none => rw [hy0]; exact neg_ne_zero.2 hD
    | some i =>
      rw [hys]
      have := hnovan {i.1} (singleton_subset_iff.2 i.2) (singleton_nonempty _)
      rwa [sum_singleton] at this
  have hysum : ∑ o, y o = 0 := by
    rw [Fintype.sum_option, hy0]
    simp only [hys]
    rw [Finset.sum_coe_sort I x, hIsum, neg_add_cancel]
  set g : ℤ := univ.gcd y with hg
  have hgy : ∀ o, g ∣ y o := fun o => Finset.gcd_dvd (mem_univ o)
  have hgD : g ∣ D := by
    have := hgy none
    rwa [hy0, dvd_neg] at this
  have hg0 : g ≠ 0 := fun h => hD (zero_dvd_iff.1 (h ▸ hgD))
  have hgpos : 0 < g := lt_of_le_of_ne
    (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) hg0.symm
  set w : Option I → ℤ := fun o => y o / g with hw
  have hyw : ∀ o, y o = g * w o := fun o => (Int.mul_ediv_cancel' (hgy o)).symm
  have hwne : ∀ o, w o ≠ 0 := fun o h => hyne o (by rw [hyw o, h, mul_zero])
  have hwsum : ∑ o, w o = 0 := by
    have : g * ∑ o, w o = 0 := by
      rw [mul_sum, ← hysum]
      exact Finset.sum_congr rfl fun o _ => (hyw o).symm
    exact (mul_eq_zero.1 this).resolve_left hg0
  have hwgcd : univ.gcd w = 1 := by
    have h1 : g * univ.gcd w ∣ g := by
      conv_rhs => rw [hg]
      refine Finset.dvd_gcd fun o _ => ?_
      rw [hyw o]
      exact mul_dvd_mul_left _ (Finset.gcd_dvd (mem_univ o))
    have h2 : univ.gcd w ∣ 1 := by
      have h3 : g * univ.gcd w ∣ g * 1 := by rwa [mul_one]
      exact (mul_dvd_mul_iff_left hg0).1 h3
    exact Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) h2
  -- no proper part vanishes
  have hwpart : ∀ J : Finset (Option I), J.Nonempty → J ≠ univ → ∑ o ∈ J, w o ≠ 0 := by
    have key : ∀ J : Finset (Option I), J.Nonempty → none ∉ J → ∑ o ∈ J, w o ≠ 0 := by
      intro J hJ hnone h0
      have hy0' : ∑ o ∈ J, y o = 0 := by
        rw [Finset.sum_congr rfl fun o _ => hyw o, ← mul_sum, h0, mul_zero]
      set K : Finset (Fin s) := I.filter (fun i => ∃ h : i ∈ I, some (⟨i, h⟩ : I) ∈ J) with hK
      have hJK : J = (K.subtype (fun i => i ∈ I)).map Function.Embedding.some := by
        ext o
        cases o with
        | none => simp [hnone]
        | some i =>
          simp only [mem_map, mem_subtype, Function.Embedding.some_apply, Option.some.injEq,
            exists_eq_right, hK, mem_filter]
          exact ⟨fun h => ⟨i.2, i.2, h⟩, fun ⟨_, _, h⟩ => h⟩
      have hsumK : ∑ o ∈ J, y o = ∑ i ∈ K, x i := by
        rw [hJK, Finset.sum_map]
        exact Finset.sum_subtype_of_mem x fun i hi => (mem_filter.1 hi).1
      refine hnovan K (filter_subset _ _) ?_ (hsumK ▸ hy0')
      obtain ⟨o, ho⟩ := hJ
      cases o with
      | none => exact absurd ho hnone
      | some i => exact ⟨i.1, by rw [hK, mem_filter]; exact ⟨i.2, i.2, ho⟩⟩
    intro J hJ hJu h0
    by_cases hnone : none ∈ J
    swap
    · exact key J hJ hnone h0
    have hc : ∑ o ∈ Jᶜ, w o = 0 := by
      have := Finset.sum_add_sum_compl J w
      rw [h0, zero_add, hwsum] at this
      exact this
    refine key Jᶜ ?_ (by simpa using hnone) hc
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact hJu
  -- the theorem of Evertse at a largest term
  obtain ⟨b, hbI, hbmax⟩ := I.exists_max_image (fun i => |x i|) hIne
  set m : ℕ := I.card with hm
  have hm1 : 1 ≤ m := hIne.card_pos
  have hms : m ≤ s := by simpa using card_le_univ I
  have hcard : Fintype.card (Option I) ≤ s + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]; omega
  have hEvw := hEv (Option I) hcard w hwsum hwgcd hwpart (some ⟨b, hbI⟩)
  set M : ℝ := |(x b : ℝ)| with hM
  have hM1 : (1 : ℝ) ≤ M := by
    have : x b ≠ 0 := by
      have := hyne (some ⟨b, hbI⟩); rwa [hys] at this
    rw [hM]; exact_mod_cast Int.one_le_abs this
  have hM0 : 0 < M := by linarith
  have htne : ∀ i ∈ I, t i ≠ 0 := by
    intro i hi h
    have := hyne (some ⟨i, hi⟩)
    rw [hys] at this
    exact this (by rw [hxP, h, zero_mul])
  -- the parts prime to `N`
  have hnu0 : (primePart N (w none) : ℝ) ≤ |(D : ℝ)| := by
    have h1 : primePart N (w none) ≤ D.natAbs := by
      refine primePart_le (Int.natAbs_pos.2 hD) fun k hk _ => ?_
      have h2 : w none ∣ D := by
        refine dvd_neg.1 ?_
        rw [← hy0, hyw none]
        exact dvd_mul_left _ _
      exact dvd_trans hk (Int.natAbs_dvd_natAbs.2 h2)
    calc (primePart N (w none) : ℝ) ≤ (D.natAbs : ℝ) := by exact_mod_cast h1
      _ = |(D : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hnus : ∀ i : I, (primePart N (w (some i)) : ℝ) ≤ M * (p i.1) / Real.exp Y := by
    intro i
    have h1 : primePart N (w (some i)) ≤ (t i.1).natAbs := by
      refine primePart_le (Int.natAbs_pos.2 (htne i.1 i.2)) fun k hk hkN => ?_
      have h2 : w (some i) ∣ x i.1 := by
        rw [← hys, hyw (some i)]; exact dvd_mul_left _ _
      have h3 : k ∣ (t i.1).natAbs * P i.1 := by
        have := dvd_trans hk (Int.natAbs_dvd_natAbs.2 h2)
        rwa [hxP, Int.natAbs_mul, Int.natAbs_natCast] at this
      have h4 : Nat.Coprime k (P i.1) := by
        have : Nat.Coprime k (p i.1) :=
          Nat.Coprime.coprime_dvd_right (hN ▸ Finset.dvd_prod_of_mem p (mem_univ i.1)) hkN
        exact this.pow_right _
      exact h4.dvd_of_dvd_mul_right h3
    have h5 : ((t i.1).natAbs : ℝ) * P i.1 ≤ M := by
      have h6 : |x i.1| ≤ |x b| := hbmax i.1 i.2
      rw [hxP, abs_mul, Nat.abs_cast] at h6
      have h7 : (|t i.1| : ℝ) * (P i.1 : ℝ) ≤ M := by
        rw [hM]; exact_mod_cast h6
      rwa [Nat.cast_natAbs, Int.cast_abs]
    rw [le_div_iff₀ (Real.exp_pos Y)]
    calc (primePart N (w (some i)) : ℝ) * Real.exp Y
        ≤ ((t i.1).natAbs : ℝ) * ((P i.1 : ℝ) * p i.1) :=
          mul_le_mul (by exact_mod_cast h1) (hPlow i.1).le (Real.exp_pos Y).le (by positivity)
      _ = (((t i.1).natAbs : ℝ) * P i.1) * p i.1 := by ring
      _ ≤ M * p i.1 := mul_le_mul_of_nonneg_right h5 (by positivity)
  have hprodp : ∏ i : I, (p i.1 : ℝ) ≤ N := by
    have h1 : ∏ i : I, p i.1 ≤ N := by
      rw [Finset.prod_coe_sort I p, hN]
      exact Finset.prod_le_prod_of_subset_of_one_le (subset_univ _)
        fun i _ _ => by have := hp i; omega
    exact_mod_cast h1
  have hprod : ∏ o, (primePart N (w o) : ℝ) ≤ |(D : ℝ)| * (M ^ m * N / Real.exp Y ^ m) := by
    rw [Fintype.prod_option]
    refine mul_le_mul hnu0 ?_ (Finset.prod_nonneg fun _ _ => by positivity) hDR0.le
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hnus i) ?_
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, ← hm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprodp (pow_nonneg hM0.le _)) (by positivity)
  -- the largest term of the normalized sum
  have hwb : M / |(D : ℝ)| ≤ (|w (some ⟨b, hbI⟩)| : ℝ) := by
    have h1 : x b = g * w (some ⟨b, hbI⟩) := by
      rw [← hyw, hys]
    have h2 : (g : ℝ) ≤ |(D : ℝ)| := by
      have : g ≤ |D| := Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs g D).2 hgD)
      exact_mod_cast this
    rw [div_le_iff₀ hDR0, hM, h1]
    push_cast
    rw [abs_mul, abs_of_nonneg (by exact_mod_cast hgpos.le : (0 : ℝ) ≤ g), mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hmain : κ * (M / |(D : ℝ)|) ^ d ≤ |(D : ℝ)| * (M ^ m * N / Real.exp Y ^ m) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ.le) (le_trans hEvw hprod)
    exact Real.rpow_le_rpow (by positivity) hwb hd0.le
  -- logarithms
  have hlog : Real.log κ + d * (Real.log M - Real.log |(D : ℝ)|)
      ≤ Real.log |(D : ℝ)| + ((m : ℝ) * Real.log M + Real.log N - (m : ℝ) * Y) := by
    have h1 : 0 < κ * (M / |(D : ℝ)|) ^ d :=
      mul_pos hκ (Real.rpow_pos_of_pos (div_pos hM0 hDR0) _)
    have h2 := Real.log_le_log h1 hmain
    have e1 : Real.log (κ * (M / |(D : ℝ)|) ^ d)
        = Real.log κ + d * (Real.log M - Real.log |(D : ℝ)|) := by
      rw [Real.log_mul hκ.ne' (Real.rpow_pos_of_pos (div_pos hM0 hDR0) _).ne',
        Real.log_rpow (div_pos hM0 hDR0), Real.log_div hM0.ne' hDR0.ne']
    have e2 : Real.log (|(D : ℝ)| * (M ^ m * N / Real.exp Y ^ m))
        = Real.log |(D : ℝ)| + ((m : ℝ) * Real.log M + Real.log N - (m : ℝ) * Y) := by
      have hMm : (0 : ℝ) < M ^ m := pow_pos hM0 _
      have hEm : (0 : ℝ) < Real.exp Y ^ m := pow_pos (Real.exp_pos Y) _
      rw [Real.log_mul hDR0.ne' (div_pos (mul_pos hMm hNR) hEm).ne',
        Real.log_div (mul_pos hMm hNR).ne' hEm.ne', Real.log_mul hMm.ne' hNR.ne',
        Real.log_pow, Real.log_pow, Real.log_exp]
    rwa [e1, e2] at h2
  have hMup : Real.log M ≤ (β - η) * Y := by
    have h1 : M ≤ Real.exp ((β - η) * Y) := by
      have h2 : M = |(t b : ℝ)| * P b := by
        rw [hM, hxP]; push_cast; rw [abs_mul, Nat.abs_cast]
      have e : (β - η) * Y = (1 / ((s : ℝ) - 1) - η) * Y + Y := by rw [hβ1]; ring
      rw [h2, e, Real.exp_add]
      exact mul_le_mul (ht b) (hPup b) (by positivity) (Real.exp_pos _).le
    have := Real.log_le_log hM0 h1
    rwa [Real.log_exp] at this
  have hlogD : 0 ≤ Real.log |(D : ℝ)| := Real.log_nonneg hDR
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmd : 0 ≤ (m : ℝ) - d := by linarith
  have hA : (m : ℝ) * Y - ((m : ℝ) - d) * Real.log M ≤ C := by
    have h1 : d * Real.log |(D : ℝ)| ≤ Real.log |(D : ℝ)| := mul_le_of_le_one_left hlogD hd1.le
    rw [hC]; linear_combination hlog + h1
  have hB : ((m : ℝ) - ((m : ℝ) - d) * (β - η)) * Y ≤ C := by
    have h1 := mul_le_mul_of_nonneg_left hMup hmd
    linarith [hA, h1, show ((m : ℝ) - ((m : ℝ) - d) * (β - η)) * Y
      = (m : ℝ) * Y - ((m : ℝ) - d) * ((β - η) * Y) by ring]
  have hgap : c0 ≤ (m : ℝ) - ((m : ℝ) - d) * (β - η) := by
    have e : (m : ℝ) - ((m : ℝ) - d) * (β - η)
        = β - β * (1 - d) - (m : ℝ) * (1 / ((s : ℝ) - 1)) + η * ((m : ℝ) - d) := by
      rw [hβ1]; ring
    rw [e, hβd]
    have h4 : μ / (4 * ((s : ℝ) - 1)) ≤ 1 / (4 * ((s : ℝ) - 1)) :=
      div_le_div_of_nonneg_right hμ1 (by linarith)
    rcases Nat.lt_or_ge m s with hlt | hge
    · have h1 : (m : ℝ) ≤ (s : ℝ) - 1 := by
        have : (m : ℝ) + 1 ≤ s := by exact_mod_cast hlt
        linarith
      have h2 : (m : ℝ) * (1 / ((s : ℝ) - 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one hs1]; exact h1
      have h3 : 0 ≤ η * ((m : ℝ) - d) := mul_nonneg hη.le hmd
      have h5 : β - 1 / (4 * ((s : ℝ) - 1)) - 1 = 3 / (4 * ((s : ℝ) - 1)) := by
        have : (s : ℝ) - 1 ≠ 0 := hs1.ne'
        rw [hβ1]; field_simp; ring
      have h6 : c0 ≤ 3 / (4 * ((s : ℝ) - 1)) := min_le_left _ _
      linarith
    · have hmeq : (m : ℝ) = s := by exact_mod_cast le_antisymm hms hge
      have h2 : β - (m : ℝ) * (1 / ((s : ℝ) - 1)) = 0 := by
        rw [hmeq, hβ, mul_one_div, sub_self]
      have h3 : η * 1 ≤ η * ((m : ℝ) - d) :=
        mul_le_mul_of_nonneg_left (by rw [hmeq]; linarith) hη.le
      have h5 : μ / (4 * ((s : ℝ) - 1)) ≤ η / 4 := by
        calc μ / (4 * ((s : ℝ) - 1)) ≤ μ / 4 :=
              div_le_div_of_nonneg_left hμ0.le (by norm_num) (by linarith)
          _ ≤ η / 4 := by linarith
      have h6 : c0 ≤ η / 2 := min_le_right _ _
      linarith
  have := mul_le_mul_of_nonneg_right hgap hY0
  linarith

set_option maxHeartbeats 1000000 in
-- the proof is long, as that of `short_relation_in_block`
theorem short_relation_in_short_block {s : ℕ} (hs : 2 ≤ s) (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) {Pm : ℕ} (hP : ∀ i, p i ≤ Pm)
    (hE : EvertseUpTo (∏ i, p i) (s + 1))
    (D : ℤ) (hD : D ≠ 0) (L θ : ℝ) (hL : 0 ≤ L) (hθ : 0 < θ) :
    ∃ A0 : ℝ, ∀ A : ℝ, A0 ≤ A →
      (∀ Y : ℝ, A ≤ Y → Y ≤ (1 + θ) * A → ∃ t : Fin s → ℤ,
        (∑ i, t i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = D ∧
        ∀ i, |(t i : ℝ)| ≤ L * Real.exp (Y / ((s : ℝ) - 1))) →
      ∀ ε : ℝ, 0 < ε →
      ∃ Y : ℝ, A ≤ Y ∧ Y ≤ (1 + θ) * A ∧ ∃ r : Fin s → ℤ, r ≠ 0 ∧
        (∑ i, r i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = 0 ∧
        ∀ i, |(r i : ℝ)| ≤ ((1 + (Pm : ℝ)) * L + ε) * Real.exp (Y / ((s : ℝ) - 1)) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  set η : ℝ := (s : ℝ) * θ / (2 * ((s : ℝ) - 1) * (1 + θ)) with hη
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos (mul_pos (by linarith) hθ) (mul_pos (mul_pos two_pos hs1) (by linarith))
  obtain ⟨Y0, hY0⟩ := no_small_solution hs p hp hE D hD η hη0
  set K : ℝ := L * Pm with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (max 1 Y0) (K / η), fun A hA0 h ε hε => ?_⟩
  have hA : 0 < A := lt_of_lt_of_le one_pos
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA0)
  have hAY0 : Y0 ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA0
  have hAK : K / η ≤ A := le_trans (le_max_right _ _) hA0
  set B : ℝ := (1 + θ) * A with hBdef
  have hAB : A ≤ B := by
    have : 0 ≤ θ * A := (mul_pos hθ hA).le
    rw [hBdef]; linarith
  have hB0 : 0 ≤ B := le_trans hA.le hAB
  set NA : ℕ := ⌊Real.exp A⌋₊ with hNAdef
  set NB : ℕ := ⌊Real.exp B⌋₊ with hNBdef
  have hNA1 : 1 ≤ NA := by
    rw [hNAdef]; exact Nat.le_floor (by simpa using Real.one_le_exp hA.le)
  have hNAB : NA ≤ NB := Nat.floor_le_floor (Real.exp_le_exp.mpr hAB)
  have hNAle : (NA : ℝ) ≤ Real.exp A := Nat.floor_le (Real.exp_pos A).le
  have hNBle : (NB : ℝ) ≤ Real.exp B := Nat.floor_le (Real.exp_pos B).le
  -- the exponents at the integer height `N`
  let n : ℕ → Fin s → ℕ := fun N i => Nat.log (p i) N
  -- the height at which the vector for the exponents `e` is taken
  let hgt : (Fin s → ℕ) → ℝ := fun e => max A (Real.log (Finset.univ.sup fun i => p i ^ e i : ℕ))
  have pick : ∀ e : Fin s → ℕ, ∃ t : Fin s → ℤ, hgt e ≤ B →
      (∑ i, t i * (p i : ℤ) ^ ⌊hgt e / Real.log (p i)⌋₊) = D ∧
      ∀ i, |(t i : ℝ)| ≤ L * Real.exp (hgt e / ((s : ℝ) - 1)) := by
    intro e
    by_cases he : hgt e ≤ B
    · obtain ⟨t, ht1, ht2⟩ := h (hgt e) (le_max_left _ _) he
      exact ⟨t, fun _ => ⟨ht1, ht2⟩⟩
    · exact ⟨0, fun h' => absurd h' he⟩
  choose T hT using pick
  have i0 : Fin s := ⟨0, by omega⟩
  -- facts on the largest power
  have hm_le : ∀ N, 1 ≤ N → (Finset.univ.sup fun i => p i ^ n N i) ≤ N := fun N hN =>
    Finset.sup_le fun i _ => Nat.pow_log_le_self _ (by omega)
  have hm_pos : ∀ e : Fin s → ℕ, 0 < (Finset.univ.sup fun i => p i ^ e i) := by
    intro e
    have h1 : 0 < p i0 ^ e i0 := pow_pos (by have := hp i0; omega) _
    exact lt_of_lt_of_le h1 (Finset.le_sup (f := fun i => p i ^ e i) (Finset.mem_univ i0))
  have hgt_le : ∀ N, 1 ≤ N → hgt (n N) ≤ max A (Real.log N) := by
    intro N hN
    refine max_le_max le_rfl (Real.log_le_log (by exact_mod_cast hm_pos (n N)) ?_)
    exact_mod_cast hm_le N hN
  have hgt_B : ∀ N, 1 ≤ N → N ≤ NB → hgt (n N) ≤ B := by
    intro N hN hNB
    refine le_trans (hgt_le N hN) (max_le hAB ?_)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.log_le_iff_le_exp hNpos]
    exact le_trans (by exact_mod_cast hNB) hNBle
  -- the exponents at that height are those of `N`
  have hgt_n : ∀ N, NA ≤ N → ∀ i, ⌊hgt (n N) / Real.log (p i)⌋₊ = n N i := by
    intro N hN i
    have hN1 : 1 ≤ N := le_trans hNA1 hN
    have hg0 : 0 ≤ hgt (n N) := le_trans hA.le (le_max_left _ _)
    rw [floor_div_log _ hg0]
    set m := Finset.univ.sup fun i => p i ^ n N i with hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm_pos (n N)
    have hexp : Real.exp (hgt (n N)) = max (Real.exp A) m := by
      show Real.exp (max A (Real.log m)) = _
      rw [Real.exp_monotone.map_max, Real.exp_log hmpos]
    have hfl : ⌊Real.exp (hgt (n N))⌋₊ = max NA m := by
      rw [hexp, Nat.floor_mono.map_max, Nat.floor_natCast]
    rw [hfl]
    have hup : max NA m ≤ N := max_le hN (hm_le N hN1)
    have hlow : p i ^ n N i ≤ max NA m :=
      le_trans (Finset.le_sup (f := fun i => p i ^ n N i) (Finset.mem_univ i)) (le_max_right _ _)
    apply le_antisymm
    · exact Nat.log_mono_right hup
    · exact Nat.le_log_of_pow_le (by have := hp i; omega) hlow
  have rel : ∀ N, NA ≤ N → N ≤ NB →
      (∑ i, T (n N) i * (p i : ℤ) ^ n N i) = D ∧
      ∀ i, |(T (n N) i : ℝ)| ≤ L * Real.exp (hgt (n N) / ((s : ℝ) - 1)) := by
    intro N hN hNB
    obtain ⟨h1, h2⟩ := hT (n N) (hgt_B N (le_trans hNA1 hN) hNB)
    refine ⟨?_, h2⟩
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [hgt_n N hN i]
  by_contra hcon
  push Not at hcon
  let w : ℕ → Fin s → ℤ := fun N i => T (n N) i * (p i : ℤ) ^ n N i
  have step : ∀ N, NA ≤ N → N < NB → w (N + 1) = w N := by
    intro N hN hNB
    have hN1 : 1 ≤ N := le_trans hNA1 hN
    have hNne : N ≠ 0 := by omega
    by_cases hk : ∃ k, n (N + 1) k ≠ n N k
    swap
    · push Not at hk
      have e : n (N + 1) = n N := funext hk
      show (fun i => T (n (N + 1)) i * (p i : ℤ) ^ n (N + 1) i) = w N
      rw [e]
    obtain ⟨k, hk⟩ := hk
    have hk' : N + 1 = p k ^ (n N k + 1) ∧ n (N + 1) k = n N k + 1 :=
      (log_step (hp k) hNne).resolve_left hk
    have hothers : ∀ i, i ≠ k → n (N + 1) i = n N i := by
      intro i hik
      rcases log_step (hp i) hNne with h1 | ⟨h1, _⟩
      · exact h1
      exfalso
      have hc : Nat.Coprime (p i ^ (n N i + 1)) (p k ^ (n N k + 1)) := (hco i k hik).pow _ _
      have e1 : p i ^ (n N i + 1) = N + 1 := h1.symm
      rw [e1, ← hk'.1, Nat.coprime_self] at hc
      omega
    set t' : Fin s → ℤ := fun i => if i = k then (p k : ℤ) * T (n (N + 1)) i else T (n (N + 1)) i
      with ht'
    have hw' : ∀ i, t' i * (p i : ℤ) ^ n N i = w (N + 1) i := by
      intro i
      show _ = T (n (N + 1)) i * (p i : ℤ) ^ n (N + 1) i
      by_cases hik : i = k
      · subst hik
        simp only [ht', ↓reduceIte]
        rw [hk'.2, pow_succ]; ring
      · simp only [ht', hik, ↓reduceIte]
        rw [hothers i hik]
    have hrelN := rel N hN hNB.le
    have hrelS := rel (N + 1) (by omega) hNB
    set r : Fin s → ℤ := fun i => t' i - T (n N) i with hr
    have hrsum : (∑ i, r i * (p i : ℤ) ^ n N i) = 0 := by
      have e : ∀ i, r i * (p i : ℤ) ^ n N i = w (N + 1) i - T (n N) i * (p i : ℤ) ^ n N i := by
        intro i
        rw [← hw' i, hr]; ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, hrelN.1]
      show (∑ i, T (n (N + 1)) i * (p i : ℤ) ^ n (N + 1) i) - D = 0
      rw [hrelS.1, sub_self]
    by_cases hr0 : r = 0
    · funext i
      rw [← hw' i]
      have : t' i = T (n N) i := by
        have := congrFun hr0 i
        simp only [hr, Pi.zero_apply] at this
        omega
      rw [this]
    exfalso
    -- a nonzero `r` gives the relation looked for, just below the jump
    set x : ℝ := Real.log ((N + 1 : ℕ) : ℝ) with hx
    have hSpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hexpx : Real.exp x = ((N + 1 : ℕ) : ℝ) := by rw [hx, Real.exp_log hSpos]
    have hAx : A < x := by
      rw [hx, Real.lt_log_iff_exp_lt hSpos]
      have h1 : Real.exp A < (NA : ℝ) + 1 := by rw [hNAdef]; exact Nat.lt_floor_add_one _
      have h2 : (NA : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by
        push_cast
        have : (NA : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      linarith
    have hxB : x ≤ B := by
      rw [hx, Real.log_le_iff_le_exp hSpos]
      exact le_trans (by exact_mod_cast hNB) hNBle
    have hgtS : hgt (n (N + 1)) ≤ x := by
      refine le_trans (hgt_le (N + 1) (by omega)) (max_le hAx.le le_rfl)
    have hgtN : hgt (n N) ≤ x := by
      refine le_trans (hgt_le N hN1) (max_le hAx.le ?_)
      rw [hx]
      exact Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast Nat.le_succ N)
    set C : ℝ := (1 + (Pm : ℝ)) * L with hC
    have hC0 : 0 ≤ C := by positivity
    have hexpmono : ∀ y, y ≤ x → Real.exp (y / ((s : ℝ) - 1)) ≤ Real.exp (x / ((s : ℝ) - 1)) :=
      fun y hy => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hy hs1.le)
    have hrb : ∀ i, |(r i : ℝ)| ≤ C * Real.exp (x / ((s : ℝ) - 1)) := by
      intro i
      set E := Real.exp (x / ((s : ℝ) - 1)) with hE
      have hE0 : 0 ≤ E := (Real.exp_pos _).le
      have h1 : |(T (n N) i : ℝ)| ≤ L * E :=
        le_trans (hrelN.2 i) (mul_le_mul_of_nonneg_left (hexpmono _ hgtN) hL)
      have h2 : |(T (n (N + 1)) i : ℝ)| ≤ L * E :=
        le_trans (hrelS.2 i) (mul_le_mul_of_nonneg_left (hexpmono _ hgtS) hL)
      have hPm1 : (1 : ℝ) ≤ Pm := by
        exact_mod_cast (show 1 ≤ Pm by have := hP i; have := hp i; omega)
      have h3 : |(t' i : ℝ)| ≤ Pm * (L * E) := by
        simp only [ht']
        split_ifs
        · push_cast
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul (by exact_mod_cast hP k) h2 (abs_nonneg _) (by positivity)
        · exact le_trans h2 (le_mul_of_one_le_left (mul_nonneg hL hE0) hPm1)
      have h4 : (r i : ℝ) = (t' i : ℝ) - (T (n N) i : ℝ) := by
        rw [hr]; push_cast; ring
      rw [h4]
      refine le_trans (abs_sub _ _) ?_
      rw [hC]
      nlinarith
    set δ : ℝ := ((s : ℝ) - 1) * Real.log (1 + ε / (C + 1)) with hδ
    have hfrac : 0 < ε / (C + 1) := by positivity
    have hδ0 : 0 < δ := mul_pos hs1 (Real.log_pos (by linarith))
    set Y : ℝ := max (max A (Real.log N)) (x - δ) with hY
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hlogN : Real.log N < x := by
      rw [hx]; exact Real.log_lt_log hNpos (by exact_mod_cast Nat.lt_succ_self N)
    have hYx : Y < x := max_lt (max_lt hAx hlogN) (by linarith)
    have hAY : A ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
    have hYB : Y ≤ B := le_trans hYx.le hxB
    have hfloor : ⌊Real.exp Y⌋₊ = N := by
      rw [Nat.floor_eq_iff (Real.exp_pos _).le]
      constructor
      · have : Real.log N ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
        rw [← Real.exp_log hNpos]
        exact Real.exp_le_exp.mpr this
      · have := Real.exp_lt_exp.mpr hYx
        rw [hexpx] at this
        push_cast at this ⊢
        linarith
    have hexps : ∀ i, ⌊Y / Real.log (p i)⌋₊ = n N i := fun i => by
      rw [floor_div_log _ (le_trans hA.le hAY), hfloor]
    have hsumY : (∑ i, r i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = 0 := by
      rw [← hrsum]
      exact Finset.sum_congr rfl fun i _ => by rw [hexps i]
    obtain ⟨i, hi⟩ := hcon Y hAY hYB r hr0 hsumY
    have hxY : x / ((s : ℝ) - 1) ≤ Y / ((s : ℝ) - 1) + Real.log (1 + ε / (C + 1)) := by
      have h1 : x - δ ≤ Y := le_max_right _ _
      have h2 : δ / ((s : ℝ) - 1) = Real.log (1 + ε / (C + 1)) := by
        rw [hδ]; field_simp
      have h3 : x / ((s : ℝ) - 1) ≤ (Y + δ) / ((s : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith) hs1.le
      rw [add_div, h2] at h3
      exact h3
    have hE : Real.exp (x / ((s : ℝ) - 1))
        ≤ Real.exp (Y / ((s : ℝ) - 1)) * (1 + ε / (C + 1)) := by
      have := Real.exp_le_exp.mpr hxY
      rwa [Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < 1 + ε / (C + 1))] at this
    have hfin : C * (1 + ε / (C + 1)) ≤ C + ε := by
      have : C * (ε / (C + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have : |(r i : ℝ)| ≤ (C + ε) * Real.exp (Y / ((s : ℝ) - 1)) := by
      refine le_trans (hrb i) (le_trans (mul_le_mul_of_nonneg_left hE hC0) ?_)
      have hEY : 0 ≤ Real.exp (Y / ((s : ℝ) - 1)) := (Real.exp_pos _).le
      calc C * (Real.exp (Y / ((s : ℝ) - 1)) * (1 + ε / (C + 1)))
          = (C * (1 + ε / (C + 1))) * Real.exp (Y / ((s : ℝ) - 1)) := by ring
        _ ≤ (C + ε) * Real.exp (Y / ((s : ℝ) - 1)) := mul_le_mul_of_nonneg_right hfin hEY
    exact absurd hi (not_lt.mpr this)
  have inv : ∀ N, NA ≤ N → N ≤ NB → w N = w NA := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => intro _; rfl
    | succ N hN ih =>
      intro hNB
      rw [step N hN (by omega), ih (by omega)]
  have hwAB : w NB = w NA := inv NB hNAB le_rfl
  -- every product `t i * P_i` is the same at both ends, so the vector at the top is very small
  have hsmallB : ∀ i, |(T (n NB) i : ℝ)| ≤ Real.exp ((1 / ((s : ℝ) - 1) - η) * B) := by
    intro i
    have hpi : 2 ≤ p i := hp i
    set a := n NA i with ha
    set b := n NB i with hb
    have e : T (n NB) i * (p i : ℤ) ^ b = T (n NA) i * (p i : ℤ) ^ a := congrFun hwAB i
    have eR : (T (n NB) i : ℝ) * (p i : ℝ) ^ b = (T (n NA) i : ℝ) * (p i : ℝ) ^ a := by
      exact_mod_cast e
    have hgtA : hgt (n NA) ≤ A := by
      refine le_trans (hgt_le NA hNA1) (max_le le_rfl ?_)
      have : (0 : ℝ) < NA := by exact_mod_cast hNA1
      rw [Real.log_le_iff_le_exp this]
      exact hNAle
    have hTA : |(T (n NA) i : ℝ)| ≤ L * Real.exp (A / ((s : ℝ) - 1)) :=
      le_trans ((rel NA le_rfl hNAB).2 i) (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hgtA hs1.le)) hL)
    have hup : Real.exp B < (p i : ℝ) ^ b * p i := by
      have h1 : NB < p i ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) NB
      have h2 : Real.exp B < (NB : ℝ) + 1 := by rw [hNBdef]; exact Nat.lt_floor_add_one _
      have h3 : (NB : ℝ) + 1 ≤ (p i : ℝ) ^ (b + 1) := by exact_mod_cast h1
      rw [← pow_succ]
      linarith
    have hlo : (p i : ℝ) ^ a ≤ Real.exp A := by
      have h1 : p i ^ a ≤ NA := Nat.pow_log_le_self _ (by omega)
      exact le_trans (by exact_mod_cast h1) hNAle
    have h1 : |(T (n NB) i : ℝ)| * (p i : ℝ) ^ b = |(T (n NA) i : ℝ)| * (p i : ℝ) ^ a := by
      have := congrArg abs eR
      rwa [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p i : ℝ) ^ b),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p i : ℝ) ^ a)] at this
    have h2 : |(T (n NB) i : ℝ)| * Real.exp B
        ≤ K * (Real.exp (A / ((s : ℝ) - 1)) * Real.exp A) := by
      calc |(T (n NB) i : ℝ)| * Real.exp B
          ≤ |(T (n NB) i : ℝ)| * ((p i : ℝ) ^ b * p i) :=
            mul_le_mul_of_nonneg_left hup.le (abs_nonneg _)
        _ = (|(T (n NB) i : ℝ)| * (p i : ℝ) ^ b) * p i := by ring
        _ = (|(T (n NA) i : ℝ)| * (p i : ℝ) ^ a) * p i := by rw [h1]
        _ ≤ ((L * Real.exp (A / ((s : ℝ) - 1))) * Real.exp A) * Pm :=
            mul_le_mul (mul_le_mul hTA hlo (by positivity)
              (mul_nonneg hL (Real.exp_pos _).le)) (by exact_mod_cast hP i) (by positivity)
              (mul_nonneg (mul_nonneg hL (Real.exp_pos _).le) (Real.exp_pos _).le)
        _ = K * (Real.exp (A / ((s : ℝ) - 1)) * Real.exp A) := by rw [hK]; ring
    have hKle : K ≤ Real.exp (η * B) := by
      have h3 : K ≤ η * A := by
        have := (div_le_iff₀ hη0).1 hAK
        linarith
      have h4 : η * A ≤ η * B := mul_le_mul_of_nonneg_left hAB hη0.le
      have h5 := Real.add_one_le_exp (η * B)
      linarith
    have hexp : K * (Real.exp (A / ((s : ℝ) - 1)) * Real.exp A)
        ≤ Real.exp ((1 / ((s : ℝ) - 1) - η) * B) * Real.exp B := by
      have e1 : A / ((s : ℝ) - 1) + A = (1 / ((s : ℝ) - 1) - η) * B + B - η * B := by
        have h6 : (s : ℝ) - 1 ≠ 0 := hs1.ne'
        have h7 : (1 + θ : ℝ) ≠ 0 := by linarith
        rw [hη, hBdef]
        field_simp
        ring
      have e2 : Real.exp ((1 / ((s : ℝ) - 1) - η) * B) * Real.exp B
          = Real.exp (η * B) * Real.exp (A / ((s : ℝ) - 1) + A) := by
        rw [← Real.exp_add, ← Real.exp_add, e1]
        congr 1
        ring
      rw [e2, ← Real.exp_add (A / ((s : ℝ) - 1)) A]
      exact mul_le_mul_of_nonneg_right hKle (Real.exp_pos _).le
    exact le_of_mul_le_mul_right (le_trans h2 hexp) (Real.exp_pos B)
  have hBn : ∀ i, ⌊B / Real.log (p i)⌋₊ = n NB i := fun i => by
    rw [floor_div_log _ hB0]
  refine hY0 B (le_trans hAY0 hAB) (T (n NB)) hsmallB ?_
  rw [← (rel NB hNAB le_rfl).1]
  exact Finset.sum_congr rfl fun i _ => by rw [hBn i]

end TwoPrimesShortBlock
