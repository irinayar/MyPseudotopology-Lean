import LeanCheck.TwoPrimesTreeRatio
import LeanCheck.TwoPrimesThreeRatio

/-!
# TwoPrimes: remaining statements

* `count_lower_explicit`: the lower bound for bases with no common prime with the constant
  `s + log (B / log m) / log κ`, where `B = max 1 (log (P / δ)) + log (2 P L)`, `m` is at most every base and
  `P` at least every base.
* `greedy_invariant`, `greedy_step_exists`, `greedy_reaches`, `greedy_optimal`: the rule which joins two sets
  with least `rho`, as a procedure: every reachable set is made by a tree with node numbers at most `rhoStar`,
  the rule goes on until a set without a common prime appears, and that set's tree has the least cost.
* `approx_run`: the rule with lower and upper bounds of width `ε`.
* `finest`, `rhoStar_pairwise_coprime`, `early_stop_235`: the closure by a threshold gives the finest partition
  with all `rho > t`; for pairwise coprime bases the least cost is `2`.
* `pair_rho`, `rhoStar_6_10_21`, the bounds for the numbers of the examples, and `products_bounds`.
* `three_ratio_many`: more than `K` marks in `(Y, R0 ^ (K+1) Y]` for three pairwise coprime bases, with the
  bound for `S`-unit equations as a hypothesis.
-/

namespace TwoPrimesCompletions

open Finset Real TwoPrimesDigits TwoPrimesBeyondGolden TwoPrimesNoCommonPrime TwoPrimesExactRatio
  TwoPrimesExactTree TwoPrimesTreeRatio TwoPrimesThreeRatio

variable {s : ℕ}

/-! ## The lower bound with an explicit constant -/

set_option maxHeartbeats 2000000 in
-- the enumeration of the marks of all the bases
/-- **No common prime, with the constant written out.** -/
theorem count_lower_explicit {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : ∀ r : ℕ, r.Prime → ∃ t, ¬ r ∣ l t) (κ : ℝ) (h1 : 1 < κ) (hroot : κ ^ s = κ ^ (s - 1) + 1)
    (P : ℝ) (hlP : ∀ t, (l t : ℝ) ≤ P) (m : ℕ) (hm : 2 ≤ m) (hml : ∀ t, m ≤ l t)
    (δ : ℝ) (hδ : 0 < δ) (ξ : ℝ) (hξ : Irrational ξ) (hdist : ∀ z : ℤ, δ ≤ |ξ - z / (Lc l : ℝ)|)
    (α : Fin s → ℕ → ℚ) (hα : ∀ t, Approx (l t) ξ (α t)) (n : ℕ) (hn : 1 ≤ n) :
    log n / log κ - (s + log ((max 1 (log (P / δ)) + log (2 * P * (Lc l : ℝ))) / log m) / log κ)
      ≤ ((∑ t, (marks (α t) n).card : ℕ) : ℝ) := by
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  set c0 : ℝ := log (2 * P * (Lc l : ℝ)) with hc0
  have hlR : ∀ t, (2 : ℝ) ≤ l t := fun t => by exact_mod_cast hl t
  have hP2 : 2 ≤ P := le_trans (hlR ⟨0, by omega⟩) (hlP _)
  have hL1 : (1 : ℝ) ≤ Lc l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Lc_ne_zero l hl)
  have hLne : (Lc l : ℝ) ≠ 0 := by linarith
  have h4 : 4 ≤ 2 * P * (Lc l : ℝ) := by
    have h := le_mul_of_one_le_right (show 0 ≤ 2 * P by linarith) hL1
    linarith
  have hexpc0 : exp c0 = 2 * P * (Lc l : ℝ) := by rw [hc0, exp_log (by linarith)]
  have hc00 : 0 ≤ c0 := log_nonneg (by linarith)
  -- the marks of all the bases, listed by the keys `s * l t ^ k + t`
  set S : ℕ → Prop := fun x => x = 0 ∨ ∃ (t : Fin s) (k : ℕ), IsMark (α t) k ∧ x = s * l t ^ k + t.val with hS
  have hspos : 0 < s := by omega
  have hkey : ∀ (t : Fin s) (m : ℕ), (s * m + t.val) / s = m := fun t m => by
    rw [Nat.mul_add_div hspos, Nat.div_eq_of_lt t.isLt, add_zero]
  have hSinf : (Set.ofPred S).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    set t0 : Fin s := ⟨0, by omega⟩
    obtain ⟨k, hk, hm⟩ := exists_mark_gt (hl t0) hξ (hα t0) a
    refine ⟨s * l t0 ^ k + t0.val, Or.inr ⟨t0, k, hm, rfl⟩, lt_of_lt_of_le hk ?_⟩
    have h2 : k < l t0 ^ k := Nat.lt_pow_self (by have := hl t0; omega)
    have h3 : l t0 ^ k ≤ s * l t0 ^ k := Nat.le_mul_of_pos_left _ hspos
    omega
  set v : ℕ → ℕ := Nat.nth S with hv
  have hvmono : StrictMono v := Nat.nth_strictMono hSinf
  have hvS : ∀ i, S (v i) := fun i => Nat.nth_mem_of_infinite hSinf i
  have hv0 : v 0 = 0 := by
    rw [hv, Nat.nth_zero]
    exact Nat.le_zero.1 (Nat.sInf_le (show (0 : ℕ) ∈ Set.ofPred S from Or.inl rfl))
  have hidx : ∀ x, S x → ∃ j, v j = x := by
    intro x hx
    classical
    exact ⟨Nat.count S x, Nat.nth_count hx⟩
  have hnext : ∀ i x, S x → v i < x → v (i + 1) ≤ x := by
    intro i x hx hlt
    obtain ⟨j, rfl⟩ := hidx x hx
    exact hvmono.monotone (hvmono.lt_iff_lt.1 hlt)
  have hdata : ∀ i, 1 ≤ i → ∃ t : Fin s, ∃ k, IsMark (α t) k ∧ v i = s * l t ^ k + t.val := by
    intro i hi
    rcases hvS i with h | h
    · have := hvmono (show 0 < i by omega)
      omega
    · exact h
  set h : ℕ → ℕ := fun i => v i / s with hh
  have hhmono : Monotone h := fun i j hij => Nat.div_le_div_right (hvmono.monotone hij)
  have hh0 : h 0 = 0 := by simp [hh, hv0]
  have hh2 : ∀ i, 1 ≤ i → 2 ≤ h i := by
    intro i hi
    obtain ⟨t, k, hm, hvk⟩ := hdata i hi
    have e : h i = l t ^ k := by simp only [hh]; rw [hvk, hkey]
    rw [e]
    exact le_trans (hl t) (Nat.le_self_pow (by have := hm.1; omega) _)
  have hunbh : ∀ a : ℕ, ∃ i, a ≤ h i := by
    intro a
    refine ⟨s * a, ?_⟩
    simp only [hh]
    rw [Nat.le_div_iff_mul_le hspos, mul_comm]
    exact hvmono.id_le _
  set z : ℕ → ℝ := fun i => log (h i) with hz
  have hz0 : z 0 = 0 := by simp [hz, hh0]
  have hznn : ∀ i, 0 ≤ z i := fun i => log_natCast_nonneg _
  have hzmono : Monotone z := by
    intro i j hij
    rcases Nat.eq_zero_or_pos (h i) with h0 | h0
    · have : z i = 0 := by simp [hz, h0]
      rw [this]; exact hznn j
    · exact log_le_log (by exact_mod_cast h0) (by exact_mod_cast hhmono hij)
  -- no mark strictly between two consecutive heights
  have nomark : ∀ i (t : Fin s) (j : ℕ), IsMark (α t) j → l t ^ j < h (i + 1) → l t ^ j ≤ h i := by
    intro i t j hj hlt
    by_contra hcon
    rw [not_le] at hcon
    have hx : S (s * l t ^ j + t.val) := Or.inr ⟨t, j, hj, rfl⟩
    have h2 : v i < s * l t ^ j + t.val := by
      by_contra h3
      have h4' := Nat.div_le_div_right (c := s) (not_lt.1 h3)
      rw [hkey] at h4'
      exact absurd (lt_of_lt_of_le hcon h4') (lt_irrefl _)
    have h5 := Nat.div_le_div_right (c := s) (hnext i _ hx h2)
    rw [hkey] at h5
    exact absurd (lt_of_lt_of_le hlt h5) (lt_irrefl _)
  have h1big : (h 1 : ℝ) ≤ P / δ := by
    have hh1 := hh2 1 le_rfl
    set t0 : Fin s := ⟨0, by omega⟩
    have hc := close_of_no_mark (hl t0) (hα t0) (k := 0) hh1 (fun j hj hlt => by
      have := nomark 0 t0 j hj hlt
      rw [hh0] at this
      have hp := pow_pos (show 0 < l t0 by have := hl t0; omega) j
      omega)
    obtain ⟨w, hw⟩ := inLat_approx l hl t0 (hα t0) 0
    rw [pow_zero, mul_one] at hw
    have hα0 : (α t0 0 : ℝ) = (w : ℝ) / (Lc l : ℝ) := by
      rw [eq_div_iff hLne]; exact_mod_cast hw
    have hd := hdist w
    rw [← hα0] at hd
    have hpos : (0 : ℝ) < h 1 := by exact_mod_cast (show 0 < h 1 by omega)
    have h5 := le_trans hd (le_trans hc (div_le_div_of_nonneg_right (hlP t0) hpos.le))
    rw [le_div_iff₀ hpos] at h5
    rw [le_div_iff₀ hδ, mul_comm]
    exact h5
  -- the recursion
  have hrec : ∀ i, 1 ≤ i → P / δ < h (i + 1) → z (i + 1) ≤ z i + z (i + 1 - s) + c0 := by
    intro i hi hbig
    rcases (hhmono (Nat.le_succ i)).eq_or_lt with heq | hlt
    · have e : z (i + 1) = z i := by simp only [hz]; rw [← heq]
      rw [e]
      have := hznn (i + 1 - s)
      linarith
    have hhi := hh2 i hi
    have hhi1 := hh2 (i + 1) (by omega)
    have hpos : (0 : ℝ) < h (i + 1) := by exact_mod_cast (show 0 < h (i + 1) by omega)
    classical
    set kp : Fin s → ℕ := fun t => Nat.findGreatest
      (fun j => (j = 0 ∨ IsMark (α t) j) ∧ l t ^ j ≤ h i) (h i) with hkp
    have kp_spec : ∀ t, (kp t = 0 ∨ IsMark (α t) (kp t)) ∧ l t ^ kp t ≤ h i := by
      intro t
      have h0 : (0 = 0 ∨ IsMark (α t) 0) ∧ l t ^ 0 ≤ h i :=
        ⟨Or.inl rfl, by rw [pow_zero]; omega⟩
      exact Nat.findGreatest_spec (P := fun j => (j = 0 ∨ IsMark (α t) j) ∧ l t ^ j ≤ h i)
        (Nat.zero_le (h i)) h0
    have hclose : ∀ t, |ξ - (α t (kp t) : ℝ)| ≤ P / h (i + 1) := by
      intro t
      refine le_trans (close_of_no_mark (hl t) (hα t) hhi1 (fun j hj hjlt => ?_))
        (div_le_div_of_nonneg_right (hlP t) hpos.le)
      have h2 := nomark i t j hj hjlt
      refine Nat.le_findGreatest ?_ ⟨Or.inr hj, h2⟩
      have : j < l t ^ j := Nat.lt_pow_self (by have := hl t; omega)
      omega
    obtain ⟨u, -, hu⟩ := exists_min_image univ (fun t => l t ^ kp t) univ_nonempty
    have hlpos : ∀ t j, 0 < l t ^ j := fun t j => pow_pos (by have := hl t; omega) j
    -- the oldest last mark
    have hold : log ((l u ^ kp u : ℕ) : ℝ) ≤ z (i + 1 - s) := by
      rcases Nat.eq_zero_or_pos (kp u) with h0 | h0
      · rw [h0, pow_zero, Nat.cast_one, log_one]; exact hznn _
      have hall : ∀ t, IsMark (α t) (kp t) := by
        intro t
        rcases (kp_spec t).1 with h2 | h2
        · have h3 := hu t (mem_univ t)
          rw [h2, pow_zero] at h3
          have h4' : 2 ≤ l u ^ kp u := le_trans (hl u) (Nat.le_self_pow (by omega) _)
          omega
        · exact h2
      set x : Fin s → ℕ := fun t => s * l t ^ kp t + t.val with hx
      have hxS : ∀ t, S (x t) := fun t => Or.inr ⟨t, kp t, hall t, rfl⟩
      choose J hJ using fun t => hidx (x t) (hxS t)
      have hxdiv : ∀ t, h (J t) = l t ^ kp t := fun t => by
        simp only [hh]; rw [hJ t]; exact hkey t _
      have hJle : ∀ t, J t ≤ i := by
        intro t
        by_contra h2
        have h3 := hhmono (show i + 1 ≤ J t by omega)
        rw [hxdiv t] at h3
        exact absurd (lt_of_lt_of_le hlt (le_trans h3 (kp_spec t).2)) (lt_irrefl _)
      have hJinj : Function.Injective J := by
        intro a b hab
        have h2 : x a = x b := by rw [← hJ a, ← hJ b, hab]
        have h3 := congrArg (fun y => y % s) h2
        simp only [hx, Nat.mul_add_mod] at h3
        rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h3
        exact Fin.ext h3
      obtain ⟨t1, -, ht1⟩ := exists_min_image univ J univ_nonempty
      have hcard : s ≤ i + 1 - J t1 := by
        have h2 : (univ.image J) ⊆ Icc (J t1) i := by
          intro y hy
          obtain ⟨t, -, rfl⟩ := mem_image.1 hy
          exact mem_Icc.2 ⟨ht1 t (mem_univ t), hJle t⟩
        have h3 := card_le_card h2
        rwa [card_image_of_injective _ hJinj, card_univ, Fintype.card_fin, Nat.card_Icc] at h3
      have h4' : l u ^ kp u ≤ h (i + 1 - s) := by
        refine le_trans (hu t1 (mem_univ t1)) ?_
        rw [← hxdiv t1]
        exact hhmono (by omega)
      exact log_le_log (by exact_mod_cast hlpos u (kp u)) (by exact_mod_cast h4')
    -- the approximants are not all equal
    have hne : ∃ w, α w (kp w) ≠ α u (kp u) := by
      by_contra hall
      push Not at hall
      have hlat : ∀ t ∈ (univ : Finset (Fin s)), InLat (Lc l * l t ^ kp t) (α u (kp u)) := by
        intro t _
        rw [← hall t]
        exact inLat_approx l hl t (hα t) (kp t)
      have h2 := InLat.finset_gcd univ (fun t => l t ^ kp t) univ_nonempty hlat
      have h3 : univ.gcd (fun t => l t ^ kp t) = 1 := by
        by_contra h4'
        obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd h4'
        obtain ⟨t, ht⟩ := hco r hr
        exact ht (hr.dvd_of_dvd_pow (hdvd.trans (Finset.gcd_dvd (mem_univ t))))
      rw [h3, mul_one] at h2
      obtain ⟨w, hw⟩ := h2
      have hval : (α u (kp u) : ℝ) = (w : ℝ) / (Lc l : ℝ) := by
        rw [eq_div_iff hLne]; exact_mod_cast hw
      have hd := hdist w
      rw [← hval] at hd
      have h5 := le_trans hd (hclose u)
      rw [le_div_iff₀ hpos] at h5
      rw [div_lt_iff₀ hδ] at hbig
      linarith
    obtain ⟨w, hw⟩ := hne
    have hlat : InLat (Lc l * (l w ^ kp w * l u ^ kp u)) (α w (kp w) - α u (kp u)) :=
      InLat.sub ((inLat_approx l hl w (hα w) (kp w)).mono (mul_dvd_mul_left _ (dvd_mul_right _ _)))
        ((inLat_approx l hl u (hα u) (kp u)).mono (mul_dvd_mul_left _ (dvd_mul_left _ _)))
    have h2 := hlat.one_le (sub_ne_zero.2 hw)
      (mul_ne_zero (Lc_ne_zero l hl) (mul_ne_zero (hlpos _ _).ne' (hlpos _ _).ne'))
    have h3 : |((α w (kp w) - α u (kp u) : ℚ) : ℝ)| ≤ 2 * P / h (i + 1) := by
      rw [Rat.cast_sub]
      have h4' := abs_sub_le (α w (kp w) : ℝ) ξ (α u (kp u))
      rw [abs_sub_comm (α w (kp w) : ℝ) ξ] at h4'
      have h5 := hclose w
      have h6 := hclose u
      have e : 2 * P / (h (i + 1) : ℝ) = P / h (i + 1) + P / h (i + 1) := by ring
      rw [e]
      linarith
    set a : ℝ := ((l w ^ kp w : ℕ) : ℝ) with ha
    set b : ℝ := ((l u ^ kp u : ℕ) : ℝ) with hb
    have hapos : 0 < a := by rw [ha]; exact_mod_cast hlpos w (kp w)
    have hbpos : 0 < b := by rw [hb]; exact_mod_cast hlpos u (kp u)
    have h7 : (h (i + 1) : ℝ) ≤ exp c0 * (a * b) := by
      have h8 : 1 ≤ 2 * P / h (i + 1) * ((Lc l : ℝ) * (a * b)) := by
        refine le_trans h2 ?_
        rw [Nat.cast_mul, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul] at h8
      rw [hexpc0]
      linarith [h8]
    have h9 := log_le_log hpos h7
    rw [log_mul (exp_pos _).ne' (mul_pos hapos hbpos).ne', log_mul hapos.ne' hbpos.ne', log_exp] at h9
    have h10 : log a ≤ z i := by
      refine log_le_log hapos ?_
      rw [ha]
      exact_mod_cast (kp_spec w).2
    change z (i + 1) ≤ _
    change z (i + 1) ≤ c0 + (log a + log b) at h9
    linarith
  -- the growth
  have hPδ : 0 < P / δ := div_pos (by linarith) hδ
  have hz1 : z 1 ≤ log (P / δ) := by
    have hpos : (0 : ℝ) < h 1 := by exact_mod_cast (show 0 < h 1 by have := hh2 1 le_rfl; omega)
    exact log_le_log hpos h1big
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max 1 (log (P / δ)) + c0 := ⟨_, rfl⟩
  have hmax1 := le_max_left (1 : ℝ) (log (P / δ))
  have hmaxl := le_max_right (1 : ℝ) (log (P / δ))
  have hB0 : 0 < B := by linarith
  have hpow : ∀ k, B ≤ B * κ ^ k := fun k => le_mul_of_one_le_right hB0.le (one_le_pow₀ h1.le)
  have hstep : ∀ k, κ ^ (k + s - 1) + κ ^ k = κ ^ (k + s) := by
    intro k
    have e1 : k + s - 1 = k + (s - 1) := by omega
    rw [e1, pow_add, pow_add, hroot]
    ring
  have hgrow : ∀ j, z j + c0 ≤ B * κ ^ (j + s - 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have small : z j ≤ max 1 (log (P / δ)) → z j + c0 ≤ B * κ ^ (j + s - 1) := fun hj =>
        le_trans (by linarith) (hpow _)
      rcases Nat.lt_or_ge j 2 with hj | hj
      · refine small ?_
        rcases (show j = 0 ∨ j = 1 by omega) with e | e
        · rw [e, hz0]; linarith
        · rw [e]; linarith
      have hhj : (0 : ℝ) < h j := by
        exact_mod_cast (show 0 < h j by have := hh2 j (by omega); omega)
      by_cases hbig : P / δ < h j
      swap
      · refine small (le_trans ?_ hmaxl)
        exact log_le_log hhj (not_lt.1 hbig)
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 := hrec i (by omega) hbig
      have h3 := ih i (by omega)
      have h4' : z (i + 1 - s) + c0 ≤ B * κ ^ i := by
        rcases Nat.lt_or_ge (i + 1) s with h5 | h5
        · have e : i + 1 - s = 0 := by omega
          rw [e, hz0, zero_add]
          exact le_trans (by linarith) (hpow _)
        · have h6 := ih (i + 1 - s) (by omega)
          have e : i + 1 - s + s - 1 = i := by omega
          rwa [e] at h6
      have e : i + 1 + s - 1 = i + s := by omega
      rw [e, ← hstep i, mul_add]
      linarith
  -- counting
  set V : ℕ := m ^ n with hV
  have hexM : ∃ M, V < h (M + 1) := by
    obtain ⟨i, hi⟩ := hunbh (V + 2)
    refine ⟨i, lt_of_lt_of_le (by omega) (le_trans hi (hhmono (Nat.le_succ i)))⟩
  set M := Nat.find hexM with hMdef
  have hMspec : V < h (M + 1) := Nat.find_spec hexM
  have hMle : ∀ i, 1 ≤ i → i ≤ M → h i ≤ V := by
    intro i hi hiM
    have h2 := Nat.find_min hexM (show i - 1 < M by omega)
    have e : i - 1 + 1 = i := by omega
    rw [e] at h2
    omega
  have hcount : M ≤ ∑ t, (marks (α t) n).card := by
    choose! bt kk hmk hvk using hdata
    have h2 : (Icc 1 M).card ≤ (univ.sigma fun t => marks (α t) n).card := by
      refine card_le_card_of_injOn (fun i => ⟨bt i, kk i⟩) (fun i hi => ?_) (fun a ha b hb hab => ?_)
      · rw [mem_coe, mem_Icc] at hi
        rw [mem_coe, mem_sigma]
        refine ⟨mem_univ _, ?_⟩
        have hmi := hmk i hi.1
        have e : h i = l (bt i) ^ kk i := by simp only [hh]; rw [hvk i hi.1, hkey]
        have h3 := hMle i hi.1 hi.2
        rw [e, hV] at h3
        have h4' : m ^ kk i ≤ m ^ n := le_trans (Nat.pow_le_pow_left (hml _) _) h3
        have h5 := (Nat.pow_le_pow_iff_right (by omega : 1 < m)).1 h4'
        exact mem_filter.2 ⟨mem_Icc.2 ⟨hmi.1, h5⟩, hmi.2⟩
      · rw [mem_coe, mem_Icc] at ha hb
        have e1 : bt a = bt b := congrArg Sigma.fst hab
        have e2 : kk a = kk b := by
          have := congrArg (fun p : Σ _ : Fin s, ℕ => p.2) hab
          exact this
        apply hvmono.injective
        rw [hvk a ha.1, hvk b hb.1, e1, e2]
    rw [Nat.card_Icc, card_sigma] at h2
    omega
  have hmR : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hlm : 0 < log (m : ℝ) := log_pos hmR
  have hzV : (n : ℝ) * log m < z (M + 1) := by
    have a : (V : ℝ) < h (M + 1) := by exact_mod_cast hMspec
    have b := log_lt_log (by exact_mod_cast (show 0 < V by rw [hV]; positivity)) a
    rw [hV, Nat.cast_pow, log_pow] at b
    exact b
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ : 0 < κ := by linarith
  have hlκ : 0 < log κ := log_pos h1
  have hfin : (n : ℝ) * log m < B * κ ^ (M + s) := by
    have h2 := hgrow (M + 1)
    have e : M + 1 + s - 1 = M + s := by omega
    rw [e] at h2
    linarith
  have hlogs := log_lt_log (mul_pos hnR hlm) hfin
  rw [log_mul hnR.ne' hlm.ne', log_mul hB0.ne' (pow_pos hκ _).ne', log_pow, Nat.cast_add] at hlogs
  have hres : log n / log κ - (s + log (B / log m) / log κ) ≤ (M : ℝ) := by
    rw [log_div hB0.ne' hlm.ne', sub_le_iff_le_add, div_le_iff₀ hlκ]
    have e : ((M : ℝ) + ((s : ℝ) + (log B - log (log m)) / log κ)) * log κ
        = ((M : ℝ) + s) * log κ + (log B - log (log m)) := by
      field_simp
      ring
    rw [e]
    linarith
  rw [hB, hc0] at hres
  exact le_trans hres (by exact_mod_cast hcount)

/-! ## The rule of least `rho`, as a procedure -/

/-- The sets of single bases. -/
def singles (s : ℕ) : Finset (Finset (Fin s)) := univ.image fun i : Fin s => ({i} : Finset (Fin s))

/-- Join two of the sets. -/
def join (P : Finset (Finset (Fin s))) (A B : Finset (Fin s)) : Finset (Finset (Fin s)) :=
  insert (A ∪ B) ((P.erase A).erase B)

/-- The partitions reached by joining, while every set has a common prime, two sets with the least value of
`w`. -/
inductive Run (l : Fin s → ℕ) (w : Finset (Fin s) → Finset (Fin s) → ℝ) : Finset (Finset (Fin s)) → Prop
  | start : Run l w (singles s)
  | step {P : Finset (Finset (Fin s))} {A B : Finset (Fin s)} : Run l w P → (∀ C ∈ P, Common l C) →
      A ∈ P → B ∈ P → A ≠ B → (∀ C ∈ P, ∀ D ∈ P, C ≠ D → w A B ≤ w C D) → Run l w (join P A B)

/-- Every set is made by a tree with node numbers at most `t`. -/
def Made (l : Fin s → ℕ) (t : ℝ) (P : Finset (Finset (Fin s))) : Prop :=
  ∀ A ∈ P, ∃ U : TwoPrimesNoCommonPrime.Tree s, U.leaves = A ∧ U.CostLe l t

def Covers (P : Finset (Finset (Fin s))) : Prop := ∀ i, ∃ A ∈ P, i ∈ A

lemma made_singles (l : Fin s → ℕ) (t : ℝ) : Made l t (singles s) := by
  intro A hA
  obtain ⟨i, -, rfl⟩ := mem_image.1 hA
  exact ⟨.leaf i, rfl, trivial⟩

lemma covers_singles : Covers (singles s) := fun i =>
  ⟨{i}, mem_image.2 ⟨i, mem_univ _, rfl⟩, mem_singleton_self _⟩

lemma made_mono {l : Fin s → ℕ} {t u : ℝ} (h : t ≤ u) {P : Finset (Finset (Fin s))} (hP : Made l t P) :
    Made l u P := fun A hA => by
  obtain ⟨U, hU, hc⟩ := hP A hA
  exact ⟨U, hU, costLe_mono h U hc⟩

lemma made_join {l : Fin s → ℕ} {t : ℝ} {P : Finset (Finset (Fin s))} (hP : Made l t P)
    {A B : Finset (Fin s)} (hA : A ∈ P) (hB : B ∈ P) (h : rhoS l A B ≤ t) : Made l t (join P A B) := by
  intro C hC
  rw [join, mem_insert] at hC
  rcases hC with e | e
  · obtain ⟨U, hU, hUc⟩ := hP A hA
    obtain ⟨V, hV, hVc⟩ := hP B hB
    refine ⟨.node U V, ?_, hUc, hVc, ?_⟩
    · rw [e, TwoPrimesNoCommonPrime.Tree.leaves, hU, hV]
    · rw [rho_eq, hU, hV]; exact h
  · exact hP C (mem_of_mem_erase (mem_of_mem_erase e))

lemma covers_join {P : Finset (Finset (Fin s))} (hP : Covers P) (A B : Finset (Fin s)) :
    Covers (join P A B) := by
  intro i
  obtain ⟨C, hC, hi⟩ := hP i
  by_cases h : C = A ∨ C = B
  · refine ⟨A ∪ B, mem_insert_self _ _, ?_⟩
    rcases h with e | e
    · exact mem_union_left _ (e ▸ hi)
    · exact mem_union_right _ (e ▸ hi)
  · rw [not_or] at h
    exact ⟨C, mem_insert_of_mem (mem_erase.2 ⟨h.2, mem_erase.2 ⟨h.1, hC⟩⟩), hi⟩

/-- A least pair of sets with a common prime has `rho` at most the least cost. -/
lemma least_pair_le {l : Fin s → ℕ} (hF : Family l) {P : Finset (Finset (Fin s))} (hcov : Covers P)
    (hbad : ∀ C ∈ P, Common l C) {t : Finset (Fin s) → Finset (Fin s) → ℝ} {a : ℝ}
    (ha : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → a ≤ t C D) (hle : ∀ C D, t C D ≤ rhoS l C D) : a ≤ rhoStar l := by
  obtain ⟨C, hC, D, hD, hne, h⟩ := (minimax hF).1 P hcov hbad
  exact le_trans (ha C hC D hD hne) (le_trans (hle C D) h)

/-- Every set which the rule reaches is made by a tree with node numbers at most `rhoStar`. -/
theorem greedy_invariant {l : Fin s → ℕ} (hF : Family l) {P : Finset (Finset (Fin s))}
    (hP : Run l (rhoS l) P) : Made l (rhoStar l) P ∧ Covers P := by
  induction hP with
  | start => exact ⟨made_singles _ _, covers_singles⟩
  | step _ hbad hA hB _ hmin ih =>
    refine ⟨made_join ih.1 hA hB ?_, covers_join ih.2 _ _⟩
    exact least_pair_le hF ih.2 hbad hmin fun _ _ => le_rfl

/-- While every set has a common prime there is a least pair, and joining it leaves fewer sets. -/
theorem greedy_step_exists {l : Fin s → ℕ} (hF : Family l) (w : Finset (Fin s) → Finset (Fin s) → ℝ)
    {P : Finset (Finset (Fin s))} (hcov : Covers P) (hbad : ∀ C ∈ P, Common l C) :
    ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ (∀ C ∈ P, ∀ D ∈ P, C ≠ D → w A B ≤ w C D) ∧ (join P A B).card < P.card := by
  classical
  obtain ⟨C0, hC0, D0, hD0, hne0, -⟩ := (minimax hF).1 P hcov hbad
  set Q : Finset (Finset (Fin s) × Finset (Fin s)) := (P ×ˢ P).filter fun p => p.1 ≠ p.2 with hQ
  have hQne : Q.Nonempty := ⟨(C0, D0), by
    rw [hQ, mem_filter, mem_product]; exact ⟨⟨hC0, hD0⟩, hne0⟩⟩
  obtain ⟨p, hp, hmin⟩ := exists_min_image Q (fun p => w p.1 p.2) hQne
  rw [hQ, mem_filter, mem_product] at hp
  refine ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, fun C hC D hD hne => hmin (C, D) (by
    rw [hQ, mem_filter, mem_product]; exact ⟨⟨hC, hD⟩, hne⟩), ?_⟩
  have hBmem : p.2 ∈ P.erase p.1 := mem_erase.2 ⟨Ne.symm hp.2, hp.1.2⟩
  have h1 : ((P.erase p.1).erase p.2).card = P.card - 2 := by
    rw [card_erase_of_mem hBmem, card_erase_of_mem hp.1.1]
    omega
  have h2 : 2 ≤ P.card := by
    have h3 : ({p.1, p.2} : Finset (Finset (Fin s))) ⊆ P := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with e | e <;> rw [e]
      · exact hp.1.1
      · exact hp.1.2
    have h4 := card_le_card h3
    rwa [card_pair hp.2] at h4
  have h5 := card_insert_le (p.1 ∪ p.2) ((P.erase p.1).erase p.2)
  rw [join]
  omega

/-- **The rule reaches a set without a common prime.** -/
theorem greedy_reaches {l : Fin s → ℕ} (hF : Family l) (w : Finset (Fin s) → Finset (Fin s) → ℝ) :
    ∃ P, Run l w P ∧ Covers P ∧ ∃ A ∈ P, ¬ Common l A := by
  have main : ∀ n : ℕ, ∀ P, P.card = n → Run l w P → Covers P →
      ∃ P, Run l w P ∧ Covers P ∧ ∃ A ∈ P, ¬ Common l A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn hP hcov
      by_cases hbad : ∀ C ∈ P, Common l C
      · obtain ⟨A, hA, B, hB, hne, hmin, hlt⟩ := greedy_step_exists hF w hcov hbad
        exact ih _ (hn ▸ hlt) _ rfl (.step hP hbad hA hB hne hmin) (covers_join hcov _ _)
      · push Not at hbad
        exact ⟨P, hP, hcov, hbad⟩
  exact main _ _ rfl .start covers_singles

/-- **The tree of the first set without a common prime has the least cost.** -/
theorem greedy_optimal {l : Fin s → ℕ} (hF : Family l) {P : Finset (Finset (Fin s))}
    (hP : Run l (rhoS l) P) {A : Finset (Fin s)} (hA : A ∈ P) (hc : ¬ Common l A) :
    ∃ U : TwoPrimesNoCommonPrime.Tree s, U.leaves = A ∧ U.gcdOf l = 1 ∧ U.CostLe l (rhoStar l) ∧
      ∀ t, U.CostLe l t → rhoStar l ≤ t := by
  obtain ⟨U, hU, hcost⟩ := (greedy_invariant hF hP).1 A hA
  have hG : U.gcdOf l = 1 := (gcd_one_iff l U).2 (by rw [hU]; exact hc)
  exact ⟨U, hU, hG, hcost, fun t ht => rhoStar_le hF U hG ht⟩

/-! ## The rule with approximate values -/

/-- The rule with the upper bounds `up`, after at least one step, carrying the largest over the steps of the
least lower bound, `L`, and the largest chosen upper bound, `U`. -/
inductive ApproxRun (l : Fin s → ℕ) (lo up : Finset (Fin s) → Finset (Fin s) → ℝ) :
    Finset (Finset (Fin s)) → ℝ → ℝ → Prop
  | first {a : ℝ} {A B : Finset (Fin s)} : (∀ C ∈ singles s, Common l C) → A ∈ singles s →
      B ∈ singles s → A ≠ B → (∀ C ∈ singles s, ∀ D ∈ singles s, C ≠ D → up A B ≤ up C D) →
      (∀ C ∈ singles s, ∀ D ∈ singles s, C ≠ D → a ≤ lo C D) →
      (∃ C ∈ singles s, ∃ D ∈ singles s, C ≠ D ∧ lo C D = a) →
      ApproxRun l lo up (join (singles s) A B) a (up A B)
  | step {P : Finset (Finset (Fin s))} {L U a : ℝ} {A B : Finset (Fin s)} : ApproxRun l lo up P L U →
      (∀ C ∈ P, Common l C) → A ∈ P → B ∈ P → A ≠ B → (∀ C ∈ P, ∀ D ∈ P, C ≠ D → up A B ≤ up C D) →
      (∀ C ∈ P, ∀ D ∈ P, C ≠ D → a ≤ lo C D) → (∃ C ∈ P, ∃ D ∈ P, C ≠ D ∧ lo C D = a) →
      ApproxRun l lo up (join P A B) (max L a) (max U (up A B))

/-- **With approximate values:** `L ≤ rhoStar` and `U ≤ L + ε`, and every set is made by a tree with node
numbers at most `U`. -/
theorem approx_run {l : Fin s → ℕ} (hF : Family l) {lo up : Finset (Fin s) → Finset (Fin s) → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hlo : ∀ A B, lo A B ≤ rhoS l A B) (hup : ∀ A B, rhoS l A B ≤ up A B)
    (hw : ∀ A B, up A B - lo A B ≤ ε) {P : Finset (Finset (Fin s))} {L U : ℝ}
    (hP : ApproxRun l lo up P L U) : L ≤ rhoStar l ∧ U ≤ L + ε ∧ Made l U P ∧ Covers P := by
  induction hP with
  | @first a A B hbad hA hB hne hmin ha hex =>
    have hale : a ≤ rhoStar l := least_pair_le hF covers_singles hbad ha hlo
    obtain ⟨C, hC, D, hD, hCD, e⟩ := hex
    have h1 : up A B ≤ a + ε := by
      have h2 := hmin C hC D hD hCD
      have h3 := hw C D
      linarith
    exact ⟨hale, h1, made_join (made_singles _ _) hA hB (hup A B), covers_join covers_singles _ _⟩
  | @step P L U a A B _ hbad hA hB hne hmin ha hex ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hale : a ≤ rhoStar l := least_pair_le hF i4 hbad ha hlo
    obtain ⟨C, hC, D, hD, hCD, e⟩ := hex
    have h1 : up A B ≤ a + ε := by
      have h2 := hmin C hC D hD hCD
      have h3 := hw C D
      linarith
    refine ⟨max_le i1 hale, max_le ?_ ?_, ?_, covers_join i4 _ _⟩
    · have := le_max_left L a; linarith
    · have := le_max_right L a; linarith
    · refine made_join (made_mono (le_max_left _ _) i3) hA hB (le_trans (hup A B) (le_max_right _ _))

/-- At the end: `L ≤ rhoStar ≤ (a cost of the tree) ≤ U ≤ L + ε`. -/
theorem approx_final {l : Fin s → ℕ} (hF : Family l) {lo up : Finset (Fin s) → Finset (Fin s) → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hlo : ∀ A B, lo A B ≤ rhoS l A B) (hup : ∀ A B, rhoS l A B ≤ up A B)
    (hw : ∀ A B, up A B - lo A B ≤ ε) {P : Finset (Finset (Fin s))} {L U : ℝ}
    (hP : ApproxRun l lo up P L U) {A : Finset (Fin s)} (hA : A ∈ P) (hc : ¬ Common l A) :
    ∃ T : TwoPrimesNoCommonPrime.Tree s, T.leaves = A ∧ T.CostLe l U ∧ L ≤ rhoStar l ∧ rhoStar l ≤ U ∧
      U ≤ L + ε := by
  obtain ⟨h1, h2, h3, -⟩ := approx_run hF hε hlo hup hw hP
  obtain ⟨T, hT, hcost⟩ := h3 A hA
  have hG : T.gcdOf l = 1 := (gcd_one_iff l T).2 (by rw [hT]; exact hc)
  exact ⟨T, hT, hcost, h1, rhoStar_le hF T hG hcost, h2⟩

/-- The least value of `lo` over the pairs of different sets, when there is such a pair. -/
lemma exists_least (lo : Finset (Fin s) → Finset (Fin s) → ℝ) {P : Finset (Finset (Fin s))}
    {A B : Finset (Fin s)} (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B) :
    ∃ a : ℝ, (∀ C ∈ P, ∀ D ∈ P, C ≠ D → a ≤ lo C D) ∧ ∃ C ∈ P, ∃ D ∈ P, C ≠ D ∧ lo C D = a := by
  classical
  set Q : Finset (Finset (Fin s) × Finset (Fin s)) := (P ×ˢ P).filter fun p => p.1 ≠ p.2 with hQ
  have hQne : Q.Nonempty := ⟨(A, B), by
    rw [hQ, mem_filter, mem_product]; exact ⟨⟨hA, hB⟩, hne⟩⟩
  obtain ⟨p, hp, hmin⟩ := exists_min_image Q (fun p => lo p.1 p.2) hQne
  rw [hQ, mem_filter, mem_product] at hp
  exact ⟨lo p.1 p.2, fun C hC D hD h => hmin (C, D) (by
    rw [hQ, mem_filter, mem_product]; exact ⟨⟨hC, hD⟩, h⟩), p.1, hp.1.1, p.2, hp.1.2, hp.2, rfl⟩

/-- **The rule with bounds reaches a set without a common prime.** -/
theorem approx_reaches {l : Fin s → ℕ} (hF : Family l) (lo up : Finset (Fin s) → Finset (Fin s) → ℝ) :
    ∃ P L U, ApproxRun l lo up P L U ∧ ∃ A ∈ P, ¬ Common l A := by
  have main : ∀ n : ℕ, ∀ P L U, P.card = n → ApproxRun l lo up P L U → Covers P →
      ∃ P L U, ApproxRun l lo up P L U ∧ ∃ A ∈ P, ¬ Common l A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P L U hn hP hcov
      by_cases hbad : ∀ C ∈ P, Common l C
      · obtain ⟨A, hA, B, hB, hne, hmin, hlt⟩ := greedy_step_exists hF up hcov hbad
        obtain ⟨a, ha, hex⟩ := exists_least lo hA hB hne
        exact ih _ (hn ▸ hlt) _ _ _ rfl (.step hP hbad hA hB hne hmin ha hex) (covers_join hcov _ _)
      · push Not at hbad
        exact ⟨P, L, U, hP, hbad⟩
  have hbad : ∀ C ∈ singles s, Common l C := by
    intro C hC
    obtain ⟨i, -, rfl⟩ := mem_image.1 hC
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show l i ≠ 1 by have := hF.two i; omega)
    exact ⟨r, hr, fun k hk => by rw [mem_singleton] at hk; rw [hk]; exact hd⟩
  obtain ⟨A, hA, B, hB, hne, hmin, -⟩ := greedy_step_exists hF up covers_singles hbad
  obtain ⟨a, ha, hex⟩ := exists_least lo hA hB hne
  exact main _ _ _ _ rfl (.first hbad hA hB hne hmin ha hex) (covers_join covers_singles _ _)

/-! ## The closure by a threshold -/

/-- The partition at the end of the closure refines every partition with all `rho > t`. -/
theorem finest (l : Fin s → ℕ) (t : ℝ) (P Q : Finset (Finset (Fin s))) (hP : Made l t P)
    (cQ : Covers Q) (dQ : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → t < rhoS l A B) : ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B := by
  intro A hA
  obtain ⟨U, hU, hc⟩ := hP A hA
  rcases block_or_pair l Q cQ t U hc with ⟨B, hB, h⟩ | ⟨B, hB, C, hC, hne, hr⟩
  · exact ⟨B, hB, hU ▸ h⟩
  · exact absurd (dQ B hB C hC hne) (not_lt.2 hr)

/-! ## Pairs of bases -/

/-- The number of two single bases `x y` and `x z` with pairwise coprime `x, y, z` and `x z ≤ x y`. -/
theorem pair_rho (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (i j : Fin s) (x y z : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z)
    (hi : l i = x * y) (hj : l j = x * z) (hle : l j ≤ l i) :
    rhoS l {i} {j} = 1 + log y / log (l i) := by
  have hLi : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hLj : 0 < log (l j) := log_pos (by exact_mod_cast (show 1 < l j by have := hl j; omega))
  have hlij : log (l j) ≤ log (l i) :=
    log_le_log (by exact_mod_cast (show 0 < l j by have := hl j; omega)) (by exact_mod_cast hle)
  have hsub : ∀ (n : ℕ), n ≠ 0 → (∀ r : ℕ, r.Prime → r ∣ n → r ∈ primes l) →
      ∑ r ∈ primes l, (n.factorization r : ℝ) * log r = log n := by
    intro n _ h
    have hsupp : n.factorization.support ⊆ primes l := by
      rw [Nat.support_factorization]
      intro r hr
      exact h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    rw [log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)]
  have hpx : ∀ r : ℕ, r.Prime → r ∣ x → r ∈ primes l := fun r hr h =>
    prime_mem_primes hl hr (i := i) (hi ▸ h.trans (dvd_mul_right _ _))
  have hpy : ∀ r : ℕ, r.Prime → r ∣ y → r ∈ primes l := fun r hr h =>
    prime_mem_primes hl hr (i := i) (hi ▸ h.trans (dvd_mul_left _ _))
  have hpz : ∀ r : ℕ, r.Prime → r ∣ z → r ∈ primes l := fun r hr h =>
    prime_mem_primes hl hr (i := j) (hj ▸ h.trans (dvd_mul_left _ _))
  have hexp : ∀ (k : Fin s) (r : ℕ), expoS l {k} r = ((l k).factorization r : ℝ) / log (l k) := by
    intro k r
    rw [expoS, dif_pos (singleton_nonempty k), expoF, inf'_singleton]
  have hfi : ∀ r, (l i).factorization r = x.factorization r + y.factorization r := by
    intro r
    rw [hi, Nat.factorization_mul hx hy, Finsupp.add_apply]
  have hfj : ∀ r, (l j).factorization r = x.factorization r + z.factorization r := by
    intro r
    rw [hj, Nat.factorization_mul hx hz, Finsupp.add_apply]
  have hzero : ∀ (a b r : ℕ), Nat.Coprime a b → r.Prime → a.factorization r ≠ 0 → b.factorization r = 0 := by
    intro a b r hab hr h
    refine Nat.factorization_eq_zero_of_not_dvd fun hb => ?_
    have ha : r ∣ a := Nat.dvd_of_factorization_pos h
    have h1 := Nat.dvd_gcd ha hb
    rw [hab.gcd_eq_one] at h1
    exact hr.one_lt.ne' (Nat.dvd_one.1 h1)
  have hterm : ∀ r ∈ primes l, max (expoS l {i} r) (expoS l {j} r) * log r
      = (x.factorization r : ℝ) * log r / log (l j) + (y.factorization r : ℝ) * log r / log (l i)
        + (z.factorization r : ℝ) * log r / log (l j) := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    rw [hexp, hexp, hfi, hfj]
    by_cases hX : x.factorization r = 0
    · by_cases hY : y.factorization r = 0
      · rw [hX, hY]
        simp only [zero_add, Nat.cast_zero, zero_div, zero_mul, zero_add]
        rw [max_eq_right (div_nonneg (Nat.cast_nonneg _) hLj.le)]
        ring
      · have hZ := hzero y z r hyz hrp hY
        rw [hX, hZ]
        simp only [zero_add, add_zero, Nat.cast_zero, zero_div, zero_mul]
        rw [max_eq_left (div_nonneg (Nat.cast_nonneg _) hLi.le)]
        ring
    · have hY := hzero x y r hxy hrp hX
      have hZ := hzero x z r hxz hrp hX
      rw [hY, hZ]
      simp only [add_zero, Nat.cast_zero, zero_mul, zero_div]
      rw [max_eq_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hLj hlij)]
      ring
  rw [rhoS, sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div,
    hsub x hx hpx, hsub y hy hpy, hsub z hz hpz]
  have hlogj : log (l j) = log x + log z := by
    rw [hj, Nat.cast_mul, log_mul (by exact_mod_cast hx) (by exact_mod_cast hz)]
  have hs : log x + log z ≠ 0 := by rw [← hlogj]; exact hLj.ne'
  rw [hlogj]
  field_simp
  ring

/-- For pairwise coprime bases the least cost is `2`. -/
theorem rhoStar_pairwise_coprime {l : Fin s → ℕ} (hs : 2 ≤ s) (hl : ∀ t, 2 ≤ l t)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) : rhoStar l = 2 := by
  have hF : Family l := by
    refine ⟨by omega, hl, fun r hr => ?_⟩
    by_contra h
    push Not at h
    have h01 : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := by
      intro e
      exact absurd (congrArg Fin.val e) (by simp)
    have h1 := Nat.dvd_gcd (h ⟨0, by omega⟩) (h ⟨1, by omega⟩)
    rw [(hco h01).gcd_eq_one] at h1
    exact hr.one_lt.ne' (Nat.dvd_one.1 h1)
  refine le_antisymm (rhoStar_le_two hF) ?_
  have hcom : ∀ C ∈ singles s, Common l C := by
    intro C hC
    obtain ⟨i, -, rfl⟩ := mem_image.1 hC
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show l i ≠ 1 by have := hl i; omega)
    exact ⟨r, hr, fun k hk => by rw [mem_singleton] at hk; rw [hk]; exact hd⟩
  obtain ⟨C, hC, D, hD, hne, h⟩ := (minimax hF).1 (singles s) covers_singles hcom
  obtain ⟨i, -, rfl⟩ := mem_image.1 hC
  obtain ⟨j, -, rfl⟩ := mem_image.1 hD
  have hij : i ≠ j := fun e => hne (by rw [e])
  have key : ∀ a b : Fin s, a ≠ b → l b ≤ l a → rhoS l {a} {b} = 2 := by
    intro a b hab hle
    have ha0 : l a ≠ 0 := by have := hl a; omega
    have hb0 : l b ≠ 0 := by have := hl b; omega
    have h1 := pair_rho l hl a b 1 (l a) (l b) one_ne_zero ha0 hb0 (Nat.coprime_one_left _)
      (Nat.coprime_one_left _) (hco hab) (one_mul _).symm (one_mul _).symm hle
    have hLa : 0 < log (l a) := log_pos (by exact_mod_cast (show 1 < l a by have := hl a; omega))
    rw [h1, div_self hLa.ne']
    norm_num
  have hsymm : ∀ A B : Finset (Fin s), rhoS l A B = rhoS l B A := fun A B =>
    sum_congr rfl fun r _ => by rw [max_comm]
  rcases le_total (l j) (l i) with h1 | h1
  · rw [key i j hij h1] at h
    exact h
  · rw [hsymm, key j i hij.symm h1] at h
    exact h

/-- Bases `2, 3, 5`: every two have `rho = 2`, so with the threshold `2` the first join may be either. -/
theorem early_stop_235 : ∀ i j : Fin 3, i ≠ j → rhoS ![2, 3, 5] {i} {j} = 2 := by
  intro i j hij
  have hl : ∀ t : Fin 3, 2 ≤ (![2, 3, 5] : Fin 3 → ℕ) t := by decide
  have key : ∀ a b : Fin 3, a ≠ b → (![2, 3, 5] : Fin 3 → ℕ) b ≤ (![2, 3, 5] : Fin 3 → ℕ) a →
      rhoS ![2, 3, 5] {a} {b} = 2 := by
    intro a b hab hle
    have ha0 : (![2, 3, 5] : Fin 3 → ℕ) a ≠ 0 := by have := hl a; omega
    have hb0 : (![2, 3, 5] : Fin 3 → ℕ) b ≠ 0 := by have := hl b; omega
    have hcop : Nat.Coprime ((![2, 3, 5] : Fin 3 → ℕ) a) ((![2, 3, 5] : Fin 3 → ℕ) b) := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp; norm_num)
    have h1 := pair_rho ![2, 3, 5] hl a b 1 _ _ one_ne_zero ha0 hb0 (Nat.coprime_one_left _)
      (Nat.coprime_one_left _) hcop (one_mul _).symm (one_mul _).symm hle
    have hLa : 0 < log ((![2, 3, 5] : Fin 3 → ℕ) a) :=
      log_pos (by exact_mod_cast (show 1 < (![2, 3, 5] : Fin 3 → ℕ) a by have := hl a; omega))
    rw [h1, div_self hLa.ne']
    norm_num
  have hsymm : rhoS ![2, 3, 5] {i} {j} = rhoS ![2, 3, 5] {j} {i} :=
    sum_congr rfl fun r _ => by rw [max_comm]
  rcases le_total ((![2, 3, 5] : Fin 3 → ℕ) j) ((![2, 3, 5] : Fin 3 → ℕ) i) with h | h
  · exact key i j hij h
  · rw [hsymm]; exact key j i hij.symm h

/-! ## The numbers of the examples -/

lemma log_ratio_lt {a b p q : ℕ} (ha : 1 < a) (hb : 0 < b) (hq : 0 < q) (h : b ^ q < a ^ p) :
    log b / log a < (p : ℝ) / q := by
  have hLa : 0 < log (a : ℝ) := log_pos (by exact_mod_cast ha)
  have h1 : ((b : ℝ)) ^ q < (a : ℝ) ^ p := by exact_mod_cast h
  have h2 := log_lt_log (pow_pos (by exact_mod_cast hb) _) h1
  rw [log_pow, log_pow] at h2
  rw [div_lt_div_iff₀ hLa (by exact_mod_cast hq)]
  linarith

lemma lt_log_ratio {a b p q : ℕ} (ha : 1 < a) (hq : 0 < q) (h : a ^ p < b ^ q) :
    (p : ℝ) / q < log b / log a := by
  have hLa : 0 < log (a : ℝ) := log_pos (by exact_mod_cast ha)
  have h1 : ((a : ℝ)) ^ p < (b : ℝ) ^ q := by exact_mod_cast h
  have h2 := log_lt_log (pow_pos (by exact_mod_cast (show 0 < a by omega)) _) h1
  rw [log_pow, log_pow] at h2
  rw [div_lt_div_iff₀ (by exact_mod_cast hq) hLa]
  linarith

/-- The three pair numbers of the bases `15, 10, 6`. -/
theorem pairs_6_10_15 :
    rhoS ![15, 10, 6] {1} {0} = 1 + log 3 / log 15 ∧ rhoS ![15, 10, 6] {0} {2} = 1 + log 5 / log 15 ∧
    rhoS ![15, 10, 6] {1} {2} = 1 + log 5 / log 10 := by
  have hl : ∀ t : Fin 3, 2 ≤ (![15, 10, 6] : Fin 3 → ℕ) t := by decide
  have hsymm : rhoS ![15, 10, 6] {1} {0} = rhoS ![15, 10, 6] {0} {1} :=
    sum_congr rfl fun r _ => by rw [max_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsymm, pair_rho ![15, 10, 6] hl 0 1 5 3 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)]
    simp
  · rw [pair_rho ![15, 10, 6] hl 0 2 3 5 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)]
    simp
  · rw [pair_rho ![15, 10, 6] hl 1 2 2 5 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)]
    simp

set_option exponentiation.threshold 20000 in
-- exact comparisons of powers
/-- The decimals quoted for the bases `6, 10, 15`. -/
theorem decimals_6_10_15 :
    (1.405 < 1 + log 3 / log 15 ∧ 1 + log 3 / log 15 < 1.406) ∧
    (1.5943 < 1 + log 5 / log 15 ∧ 1 + log 5 / log 15 < 1.5944) ∧
    (1.698 < 1 + log 5 / log 10 ∧ 1 + log 5 / log 10 < 1.699) := by
  have a1 := lt_log_ratio (a := 15) (b := 3) (p := 81) (q := 200) (by norm_num) (by norm_num) (by norm_num)
  have a2 := log_ratio_lt (a := 15) (b := 3) (p := 203) (q := 500) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b1 := lt_log_ratio (a := 15) (b := 5) (p := 5943) (q := 10000) (by norm_num) (by norm_num)
    (by norm_num)
  have b2 := log_ratio_lt (a := 15) (b := 5) (p := 743) (q := 1250) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have c1 := lt_log_ratio (a := 10) (b := 5) (p := 349) (q := 500) (by norm_num) (by norm_num) (by norm_num)
  have c2 := log_ratio_lt (a := 10) (b := 5) (p := 699) (q := 1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  push_cast at a1 a2 b1 b2 c1 c2
  norm_num at a1 a2 b1 b2 c1 c2 ⊢
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

set_option exponentiation.threshold 2000 in
-- exact comparisons of powers
/-- The decimals quoted for the bases `6, 10, 21`. -/
theorem decimals_6_10_21 :
    (1.639 < 1 + log 7 / log 21 ∧ 1 + log 7 / log 21 < 1.640) ∧
    (1.360 < 1 + log 3 / log 21 ∧ 1 + log 3 / log 21 < 1.361) := by
  have a1 := lt_log_ratio (a := 21) (b := 7) (p := 639) (q := 1000) (by norm_num) (by norm_num) (by norm_num)
  have a2 := log_ratio_lt (a := 21) (b := 7) (p := 16) (q := 25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have b1 := lt_log_ratio (a := 21) (b := 3) (p := 9) (q := 25) (by norm_num) (by norm_num) (by norm_num)
  have b2 := log_ratio_lt (a := 21) (b := 3) (p := 361) (q := 1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  push_cast at a1 a2 b1 b2
  norm_num at a1 a2 b1 b2 ⊢
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The decimals of the roots `κ_3` and `κ_4`. -/
theorem kappa_decimals :
    (∀ x : ℝ, 1 < x → x ^ 3 = x ^ 2 + 1 → 1.4655 < x ∧ x < 1.4656) ∧
    (∀ x : ℝ, 1 < x → x ^ 4 = x ^ 3 + 1 → 1.3802 < x ∧ x < 1.3803) := by
  have mono : ∀ (n : ℕ) (a b : ℝ), 1 ≤ a → a ≤ b → a ^ n * (a - 1) ≤ b ^ n * (b - 1) := by
    intro n a b ha hab
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) hab n) (by linarith) (by linarith)
      (pow_nonneg (by linarith) n)
  constructor
  · intro x hx he
    have e : x ^ 2 * (x - 1) = 1 := by linear_combination he
    constructor
    · by_contra h
      have h1 := mono 2 x 1.4655 hx.le (not_lt.1 h)
      rw [e] at h1
      norm_num at h1
    · by_contra h
      have h1 := mono 2 1.4656 x (by norm_num) (not_lt.1 h)
      rw [e] at h1
      norm_num at h1
  · intro x hx he
    have e : x ^ 3 * (x - 1) = 1 := by linear_combination he
    constructor
    · by_contra h
      have h1 := mono 3 x 1.3802 hx.le (not_lt.1 h)
      rw [e] at h1
      norm_num at h1
    · by_contra h
      have h1 := mono 3 1.3803 x (by norm_num) (not_lt.1 h)
      rw [e] at h1
      norm_num at h1

/-- The least cost for the bases `6, 10, 21`. -/
theorem rhoStar_6_10_21 : rhoStar ![21, 10, 6] = 1 + log 7 / log 21 := by
  have hl : ∀ t : Fin 3, 2 ≤ (![21, 10, 6] : Fin 3 → ℕ) t := by decide
  have hF : Family (![21, 10, 6] : Fin 3 → ℕ) := by
    refine ⟨by norm_num, hl, fun r hr => ?_⟩
    by_contra h
    push Not at h
    have h1 : r ∣ 21 := h 0
    have h2 : r ∣ 10 := h 1
    have h3 := Nat.dvd_gcd h1 h2
    have e : Nat.gcd 21 10 = 1 := by norm_num
    rw [e] at h3
    exact hr.one_lt.ne' (Nat.dvd_one.1 h3)
  have hsymm : ∀ A B : Finset (Fin 3), rhoS ![21, 10, 6] A B = rhoS ![21, 10, 6] B A := fun A B =>
    sum_congr rfl fun r _ => by rw [max_comm]
  have r02 : rhoS ![21, 10, 6] {0} {2} = 1 + log 7 / log 21 := by
    rw [pair_rho ![21, 10, 6] hl 0 2 3 7 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)]
    simp
  have r12 : rhoS ![21, 10, 6] {1} {2} = 1 + log 5 / log 10 := by
    rw [pair_rho ![21, 10, 6] hl 1 2 2 5 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)]
    simp
  have r01 : rhoS ![21, 10, 6] {0} {1} = 2 := by
    rw [pair_rho ![21, 10, 6] hl 0 1 1 21 10 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl (by decide)]
    have h21 : (0 : ℝ) < log 21 := log_pos (by norm_num)
    have e : ((![21, 10, 6] : Fin 3 → ℕ) 0 : ℝ) = 21 := by simp
    rw [e]
    norm_num [div_self h21.ne']
  have d1 := decimals_6_10_21.1
  have d2 := decimals_6_10_15.2.2
  have d3 := decimals_6_10_21.2
  have hlow : 1 + log 7 / log 21 ≤ rhoStar ![21, 10, 6] := by
    have hcom : ∀ C ∈ singles 3, Common (![21, 10, 6] : Fin 3 → ℕ) C := by
      intro C hC
      obtain ⟨i, -, rfl⟩ := mem_image.1 hC
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd
        (show (![21, 10, 6] : Fin 3 → ℕ) i ≠ 1 by have := hl i; omega)
      exact ⟨r, hr, fun k hk => by rw [mem_singleton] at hk; rw [hk]; exact hd⟩
    obtain ⟨C, hC, D, hD, hne, h⟩ := (minimax hF).1 (singles 3) covers_singles hcom
    obtain ⟨i, -, rfl⟩ := mem_image.1 hC
    obtain ⟨j, -, rfl⟩ := mem_image.1 hD
    refine le_trans ?_ h
    have all : ∀ a b : Fin 3, a < b → 1 + log 7 / log 21 ≤ rhoS ![21, 10, 6] {a} {b} := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab
      · change _ ≤ rhoS ![21, 10, 6] {0} {1}
        rw [r01]; linarith [d1.2]
      · change _ ≤ rhoS ![21, 10, 6] {0} {2}
        rw [r02]
      · change _ ≤ rhoS ![21, 10, 6] {1} {2}
        rw [r12]; linarith [d1.2, d2.1]
    rcases lt_trichotomy i j with h' | h' | h'
    · exact all i j h'
    · exact absurd (by rw [h']) hne
    · rw [hsymm]; exact all j i h'
  refine le_antisymm ?_ hlow
  -- the tree which joins `21` with `6`, then `10`
  set U : TwoPrimesNoCommonPrime.Tree 3 := .node (.node (.leaf 0) (.leaf 2)) (.leaf 1) with hU
  have hG : U.gcdOf ![21, 10, 6] = 1 := by
    change Nat.gcd (Nat.gcd 21 6) 10 = 1
    norm_num
  refine rhoStar_le hF U hG ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
  · rw [rho_eq]
    exact r02.le
  rw [rho_eq]
  change rhoS ![21, 10, 6] ({0} ∪ {2}) {1} ≤ _
  -- the pair `21, 6` shares only the prime `3`
  have hsplit : rhoS ![21, 10, 6] ({0} ∪ {2}) {1} ≤ log 3 / log 21 + 1 := by
    have h21 : (0 : ℝ) < log 21 := log_pos (by norm_num)
    have hs1 := sum_leaf hl 1
    have hterm : ∀ r ∈ primes (![21, 10, 6] : Fin 3 → ℕ),
        max (expoS ![21, 10, 6] ({0} ∪ {2}) r) (expoS ![21, 10, 6] {1} r) * log r
          ≤ (Nat.factorization 3 r : ℝ) * log r / log 21
            + (TwoPrimesNoCommonPrime.Tree.leaf (1 : Fin 3)).expo ![21, 10, 6] r * log r := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hlr : 0 ≤ log (r : ℝ) := log_natCast_nonneg r
      have e1 : expoS ![21, 10, 6] {1} r = (TwoPrimesNoCommonPrime.Tree.leaf (1 : Fin 3)).expo ![21, 10, 6] r := by
        rw [expo_eq]; rfl
      have h0 : expoS ![21, 10, 6] ({0} ∪ {2}) r ≤ (Nat.factorization 21 r : ℝ) / log 21 := by
        have h := expoS_anti (l := ![21, 10, 6]) (singleton_nonempty (0 : Fin 3))
          (show ({0} : Finset (Fin 3)) ⊆ {0} ∪ {2} from subset_union_left) r
        refine le_trans h (le_of_eq ?_)
        rw [expoS, dif_pos (singleton_nonempty _), expoF, inf'_singleton]
        simp
      have h2 : expoS ![21, 10, 6] ({0} ∪ {2}) r ≤ (Nat.factorization 6 r : ℝ) / log 6 := by
        have h := expoS_anti (l := ![21, 10, 6]) (singleton_nonempty (2 : Fin 3))
          (show ({2} : Finset (Fin 3)) ⊆ {0} ∪ {2} from subset_union_right) r
        refine le_trans h (le_of_eq ?_)
        rw [expoS, dif_pos (singleton_nonempty _), expoF, inf'_singleton]
        simp
      have f21 : Nat.factorization 21 r = Nat.factorization 3 r + Nat.factorization 7 r := by
        rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
          Finsupp.add_apply]
      have f6 : Nat.factorization 6 r = Nat.factorization 3 r + Nat.factorization 2 r := by
        rw [show (6 : ℕ) = 3 * 2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
          Finsupp.add_apply]
      have hA : expoS ![21, 10, 6] ({0} ∪ {2}) r ≤ (Nat.factorization 3 r : ℝ) / log 21 := by
        by_cases h3 : r = 3
        · have z7 : Nat.factorization 7 r = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [h3]; norm_num)
          rw [f21, z7, add_zero] at h0
          exact h0
        · have z3 : Nat.factorization 3 r = 0 := by
            refine Nat.factorization_eq_zero_of_not_dvd fun hd => h3 ?_
            exact (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).1 hd
          rw [z3, Nat.cast_zero, zero_div]
          by_cases h2' : r = 2
          · have z7 : Nat.factorization 7 r = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (by rw [h2']; norm_num)
            rw [f21, z3, z7] at h0
            simpa using h0
          · have z2 : Nat.factorization 2 r = 0 := by
              refine Nat.factorization_eq_zero_of_not_dvd fun hd => h2' ?_
              exact (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 hd
            rw [f6, z3, z2] at h2
            simpa using h2
      have hnnA : 0 ≤ (Nat.factorization 3 r : ℝ) / log 21 := div_nonneg (Nat.cast_nonneg _) h21.le
      have hnnB := expo_nonneg (![21, 10, 6] : Fin 3 → ℕ) r (.leaf 1)
      rw [e1]
      have hmax : max (expoS ![21, 10, 6] ({0} ∪ {2}) r)
          ((TwoPrimesNoCommonPrime.Tree.leaf (1 : Fin 3)).expo ![21, 10, 6] r)
          ≤ (Nat.factorization 3 r : ℝ) / log 21
            + (TwoPrimesNoCommonPrime.Tree.leaf (1 : Fin 3)).expo ![21, 10, 6] r :=
        max_le (by linarith) (by linarith)
      refine le_trans (mul_le_mul_of_nonneg_right hmax hlr) (le_of_eq ?_)
      ring
    refine le_trans (sum_le_sum hterm) (le_of_eq ?_)
    rw [sum_add_distrib, hs1, ← sum_div]
    congr 1
    congr 1
    have h3mem : ∀ r : ℕ, r.Prime → r ∣ 3 → r ∈ primes (![21, 10, 6] : Fin 3 → ℕ) := fun r hr h =>
      prime_mem_primes hl hr (i := 0) (h.trans (show (3 : ℕ) ∣ (![21, 10, 6] : Fin 3 → ℕ) 0 by
        simp))
    have hsupp : (Nat.factorization 3).support ⊆ primes (![21, 10, 6] : Fin 3 → ℕ) := by
      rw [Nat.support_factorization]
      intro r hr
      exact h3mem r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    have h := log_nat_eq_sum_factorization 3
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)] at h
    rw [← h]
    norm_num
  linarith [d3.2, d1.1]

/-- Products of all but one of numbers in `[Q, 2 Q]`: the least cost is close to `s / (s - 1)`. -/
theorem products_bounds (n : ℕ) (hn : 1 ≤ n) (q p : Fin (n + 1) → ℕ) (hq : ∀ j, 2 ≤ q j)
    (hmono : StrictMono q) (hco : Pairwise fun a b => Nat.Coprime (q a) (q b))
    (hp : ∀ i, p i = ∏ j ∈ univ.erase i, q j) (Q : ℕ) (hQ : 2 ≤ Q) (hlow : ∀ j, Q ≤ q j)
    (hup : ∀ j, q j ≤ 2 * Q) :
    ((n : ℝ) + 1) * log Q / (n * log (2 * Q)) ≤ rhoStar p ∧
      rhoStar p ≤ ((n : ℝ) + 1) * log (2 * Q) / (n * log Q) := by
  have h := (products_rhoStar n hn q p hq hmono hco hp).2.1
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlQ : 0 < log (Q : ℝ) := log_pos (by linarith)
  have hl2Q : 0 < log (2 * (Q : ℝ)) := log_pos (by linarith)
  have hle : log (Q : ℝ) ≤ log (2 * (Q : ℝ)) := log_le_log (by linarith) (by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqb : ∀ j, log (Q : ℝ) ≤ log (q j) ∧ log (q j : ℝ) ≤ log (2 * (Q : ℝ)) := by
    intro j
    have h1 : (Q : ℝ) ≤ q j := by exact_mod_cast hlow j
    have h2 : (q j : ℝ) ≤ 2 * Q := by exact_mod_cast hup j
    exact ⟨log_le_log (by linarith) h1, log_le_log (by linarith) h2⟩
  have hp0 : log (p 0 : ℝ) = ∑ j ∈ univ.erase (0 : Fin (n + 1)), log (q j) := by
    rw [hp 0, Nat.cast_prod, log_prod]
    intro j _
    have := hq j
    exact_mod_cast (show q j ≠ 0 by omega)
  have hcard : (univ.erase (0 : Fin (n + 1))).card = n := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have hlo0 : (n : ℝ) * log Q ≤ log (p 0) := by
    rw [hp0]
    have h1 := card_nsmul_le_sum (univ.erase (0 : Fin (n + 1))) (fun j => log (q j : ℝ)) (log Q)
      (fun j _ => (hqb j).1)
    rwa [hcard, nsmul_eq_mul] at h1
  have hhi0 : log (p 0 : ℝ) ≤ n * log (2 * Q) := by
    rw [hp0]
    have h1 := sum_le_card_nsmul (univ.erase (0 : Fin (n + 1))) (fun j => log (q j : ℝ)) (log (2 * Q))
      (fun j _ => (hqb j).2)
    rwa [hcard, nsmul_eq_mul] at h1
  have hp0pos : 0 < log (p 0 : ℝ) := lt_of_lt_of_le (mul_pos hnR hlQ) hlo0
  have hlast := hqb (Fin.last n)
  rw [h]
  have hA : log (Q : ℝ) / (n * log (2 * Q)) ≤ log (q (Fin.last n)) / log (p 0) :=
    div_le_div₀ (le_trans hlQ.le hlast.1) hlast.1 hp0pos hhi0
  have hB : log (q (Fin.last n)) / log (p 0) ≤ log (2 * (Q : ℝ)) / (n * log Q) :=
    div_le_div₀ hl2Q.le hlast.2 (mul_pos hnR hlQ) hlo0
  have hC : log (Q : ℝ) / log (2 * Q) ≤ 1 := (div_le_one hl2Q).2 hle
  have hD : (1 : ℝ) ≤ log (2 * (Q : ℝ)) / log Q := (one_le_div hlQ).2 hle
  constructor
  · have e : ((n : ℝ) + 1) * log Q / (n * log (2 * Q))
        = log Q / log (2 * Q) + log Q / (n * log (2 * Q)) := by
      field_simp
    rw [e]
    linarith
  · have e : ((n : ℝ) + 1) * log (2 * Q) / (n * log Q)
        = log (2 * Q) / log Q + log (2 * Q) / (n * log Q) := by
      field_simp
    rw [e]
    linarith

/-! ## More changes for three pairwise coprime bases -/

/-- **More than `K` marks** in `(Y, R0 ^ (K + 1) Y]`. -/
theorem three_ratio_many (l : Fin 3 → ℕ) (hl : ∀ i, 2 ≤ l i)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (C : ℝ) (hC : 0 ≤ C)
    (hU : UnitBound (∏ i, l i).primeFactors C) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P)
    (ξ : ℝ) (α : Fin 3 → ℕ → ℚ) (hα : ∀ i, Approx (l i) ξ (α i)) (Y : ℝ) (hY0 : 0 ≤ Y)
    (hY : 2 * (C + 1) * log (2 * (∏ i, ((l i : ℝ) - 1)) * P) ≤ Y)
    (hdist : ∀ z : ℤ, exp (-Y) ≤ |ξ - z / ∏ i, ((l i : ℝ) - 1)|) (K : ℕ) :
    ∃ S : Finset (Fin 3 × ℕ), S.card = K + 1 ∧ ∀ x ∈ S, IsMark (α x.1) x.2 ∧
      Y < (x.2 : ℝ) * log (l x.1) ∧
      (x.2 : ℝ) * log (l x.1) ≤ (2 - 1 / (2 * (C + 1))) ^ (K + 1) * Y := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 - 1 / (2 * (C + 1)) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have h1 : 1 / (2 * (C + 1)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
    linarith
  rw [← hR]
  have hpow : ∀ j, Y ≤ R ^ j * Y := fun j => le_mul_of_one_le_left hY0 (one_le_pow₀ hR1)
  have step : ∀ j : ℕ, ∃ x : Fin 3 × ℕ, IsMark (α x.1) x.2 ∧ R ^ j * Y < (x.2 : ℝ) * log (l x.1) ∧
      (x.2 : ℝ) * log (l x.1) ≤ R ^ (j + 1) * Y := by
    intro j
    obtain ⟨i, k, hm, h1, h2⟩ := three_ratio l hl hco C hC hU P hP ξ α hα (R ^ j * Y)
      (le_trans hY (hpow j)) (fun z => le_trans (exp_le_exp.2 (neg_le_neg (hpow j))) (hdist z))
    refine ⟨(i, k), hm, h1, le_trans h2 (le_of_eq ?_)⟩
    rw [← hR, pow_succ]
    ring
  choose f hf using step
  have hmonoR : ∀ a b : ℕ, a ≤ b → R ^ a * Y ≤ R ^ b * Y := fun a b h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 h) hY0
  have hinj : Set.InjOn f (range (K + 1) : Set ℕ) := by
    intro a _ b _ hab
    by_contra hne
    have key : ∀ a b : ℕ, a < b → f a ≠ f b := by
      intro a b h e
      have h1 := (hf a).2.2
      have h2 := (hf b).2.1
      rw [e] at h1
      exact absurd (lt_of_lt_of_le h2 (le_trans h1 (hmonoR (a + 1) b h))) (lt_irrefl _)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key a b h hab
    · exact key b a h hab.symm
  refine ⟨(range (K + 1)).image f, ?_, fun x hx => ?_⟩
  · rw [card_image_of_injOn hinj, card_range]
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
  rw [mem_range] at hj
  refine ⟨(hf j).1, lt_of_le_of_lt (hpow j) (hf j).2.1, le_trans (hf j).2.2 (hmonoR (j + 1) (K + 1) hj)⟩

end TwoPrimesCompletions
