import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import LeanCheck.ThreePrimesAllBlocksM54

/-!
# ThreePrimesAllModuliM55: ranges of moduli for the ball of one base

Consequences of `ThreePrimesAllBlocksM54`.  Fix `p ≥ 2` and `0 < r < 1/2`, and let `q` be prime
to `p`.

* `exp_decay_zero`, `exp_decay_targets`: for every `α > 0` the residues of the ball are within
  `C e^(-c N)` of uniform for all `q ≤ p^(α N)`.
* `sqrt_decay_zero`, `sqrt_decay_targets`: if `c₀ > 0` and
  `c₀^2 < 2 log(1/ρ) / (5 log(1/r))`, they are within `C e^(-c √N)` of uniform for all `q` with
  `log_p q ≤ c₀ N^(3/2)`.  Here `ρ = (1 + cos(π r/4))/2` for targets `0` and
  `ρ = (1 + cos(π r/8))/2` for arbitrary targets (with `1 < 2 r p`).
* `tendsto_zero_zero`, `tendsto_zero_targets`: they tend to uniform if `log q_N = o(N^(3/2))`.

In the two `decay` theorems for arbitrary targets the constants are chosen before the targets.  No `sorry`, no new axiom.
-/

namespace ThreePrimesAllModuliM55

open Finset Real Filter ThreePrimesAllBlocksM54
open scoped Topology

lemma E_nonneg (F : Finset ℕ) (q : ℕ) [NeZero q] : 0 ≤ E F q :=
  sum_nonneg (fun _ _ => abs_nonneg _)

lemma E_le_two (F : Finset ℕ) (q : ℕ) [NeZero q] : E F q ≤ 2 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpr : ∀ a : ZMod q, 0 ≤ prR F q a := fun a => by
    unfold prR
    positivity
  have hsum : ∑ a : ZMod q, prR F q a ≤ 1 := by
    unfold prR
    rw [← sum_div]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod q))
      (s := F) (t := univ) (fun _ _ => mem_univ _)).ge
  have hu : ∑ _a : ZMod q, (1 / (q : ℝ)) = 1 := by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  unfold E
  have : ∀ a : ZMod q, |prR F q a - 1 / q| ≤ prR F q a + 1 / q := by
    intro a
    have h1 : (0 : ℝ) ≤ 1 / q := by positivity
    rw [abs_le]
    constructor <;> linarith [hpr a]
  refine le_trans (sum_le_sum (fun a _ => this a)) ?_
  rw [sum_add_distrib, hu]
  linarith

lemma forty_le {N M s c0 : ℝ} (hM : M ≤ c0 * (s * N)) (hss : s ^ 2 = N) (hs : 40 * c0 + 8 ≤ s)
    (hc0 : 0 < c0) (hN : 0 < N) : 40 * M ≤ N * N - 5 * N := by
  have h1 : (40 * c0 + 5) * (s * N) ≤ s * (s * N) := by
    have hs0 : 0 ≤ s := by linarith
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hs0 hN.le)
  have e1 : s * (s * N) = N * N := by
    rw [← mul_assoc, ← pow_two, hss]
  have h2 : N ≤ s * N := le_mul_of_one_le_left hN.le (by linarith)
  have e2 : (40 * c0 + 5) * (s * N) = 40 * (c0 * (s * N)) + 5 * (s * N) := by ring
  linarith

lemma runs_ge {N g G M : ℝ} (h1 : N < 2 * (g * (G + 1)) + 2 * g + 1) (h2 : g * N ≤ 2 * M)
    (h3 : 40 * M ≤ N * N - 5 * N) (hM : 0 < M) (hN : 0 < N) (hG : 0 ≤ G) :
    N ^ 2 / (5 * M) ≤ G := by
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 5 * M)]
  have h4 : N * N ≤ (2 * (g * (G + 1)) + 2 * g + 1) * N := mul_le_mul_of_nonneg_right h1.le hN.le
  have h5 : g * N * (2 * G + 4) ≤ 2 * M * (2 * G + 4) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have e1 : (2 * (g * (G + 1)) + 2 * g + 1) * N = g * N * (2 * G + 4) + N := by ring
  have e2 : 2 * M * (2 * G + 4) = 4 * (M * G) + 8 * M := by ring
  have e3 : G * (5 * M) = 5 * (M * G) := by ring
  rw [pow_two, e3]
  linarith

lemma sqrt_le_runs {N M s c0 : ℝ} (hM : M ≤ c0 * (s * N)) (hss : s ^ 2 = N) (hs : 0 ≤ s)
    (hc0 : 0 < c0) (hM0 : 0 < M) : s / (5 * c0) ≤ N ^ 2 / (5 * M) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : s * M ≤ s * (c0 * (s * N)) := mul_le_mul_of_nonneg_left hM hs
  have e1 : s * (c0 * (s * N)) = c0 * N ^ 2 := by
    have : s * (c0 * (s * N)) = c0 * (s ^ 2 * N) := by ring
    rw [this, hss]
    ring
  have e2 : s * (5 * M) = 5 * (s * M) := by ring
  have e3 : N ^ 2 * (5 * c0) = 5 * (c0 * N ^ 2) := by ring
  linarith

/-- the parameters of the corollaries; the targets do not appear -/
structure Params (r : ℝ) (p : ℕ) (ρ : ℝ) : Prop where
  two_le : 2 ≤ p
  pos : 0 < r
  lt_half : r < 1 / 2
  rho_pos : 0 < ρ
  rho_lt : ρ < 1

variable {θ : ℕ → ℝ} {r ρ : ℝ} {p : ℕ}

namespace Params

variable (P : Params r p ρ)
include P

lemma p_pos : 0 < p := lt_of_lt_of_le two_pos P.two_le

lemma one_lt_p : (1 : ℝ) < p := by
  have : 1 < p := lt_of_lt_of_le one_lt_two P.two_le
  exact_mod_cast this

/-- from some height on, all blocks above level `⌈N/2⌉` are long -/
lemma eventually_long : ∀ᶠ N : ℕ in atTop, ∀ j, (N + 1) / 2 < j → 2 ≤ r * (T p j : ℝ) := by
  have h : Tendsto (fun N : ℕ => (p : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt P.one_lt_p
  filter_upwards [h.eventually_ge_atTop (2 / r)] with N hN j hj
  have h1 : (p : ℝ) ^ N ≤ (T p j : ℝ) := by
    have : p ^ N ≤ T p j := Nat.pow_le_pow_right P.p_pos (by omega)
    exact_mod_cast this
  have h2 := le_trans hN h1
  rw [div_le_iff₀ P.pos] at h2
  linarith

end Params

/-- targets for which the ball is nonempty and one long block has factor at most `ρ` -/
structure Block (θ : ℕ → ℝ) (r : ℝ) (p : ℕ) (ρ : ℝ) : Prop extends Params r p ρ where
  nonempty : ∀ n, (ball θ r p n).Nonempty
  factor : ∀ j, 2 ≤ r * (T p j : ℝ) → ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x →
    ‖mean (J θ r p j) x‖ ≤ ρ

namespace Block

variable (B : Block θ r p ρ)
include B

/-- the error of the product approximation above level `⌈N/2⌉` -/
lemma beta_le (N : ℕ) (hlong : ∀ j, (N + 1) / 2 < j → 2 ≤ r * (T p j : ℝ)) :
    ∑ j ∈ Ioc ((N + 1) / 2) N, 4 / (2 * r * (T p j : ℝ) - 2) ≤ 8 / r * ((p : ℝ)⁻¹) ^ N := by
  set m := (N + 1) / 2 with hm
  have hp0 : (0 : ℝ) < p := lt_trans one_pos B.one_lt_p
  set w : ℝ := (p : ℝ)⁻¹ with hw
  have hw0 : 0 < w := inv_pos.mpr hp0
  have hwhalf : w ≤ 1 / 2 := by
    rw [hw, one_div]
    refine inv_anti₀ two_pos ?_
    exact_mod_cast B.two_le
  have hterm : ∀ j ∈ Ioc m N, 4 / (2 * r * (T p j : ℝ) - 2) ≤ 4 / r * w ^ (2 * j - 1) := by
    intro j hj
    rw [mem_Ioc] at hj
    have h2 := hlong j hj.1
    have hTr : (0 : ℝ) < (T p j : ℝ) := by exact_mod_cast T_pos B.p_pos
    have h3 : r * (T p j : ℝ) ≤ 2 * r * (T p j : ℝ) - 2 := by linarith
    have h4 : 4 / (2 * r * (T p j : ℝ) - 2) ≤ 4 / (r * (T p j : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos B.pos hTr) h3
    refine le_trans h4 (le_of_eq ?_)
    have hTw : (T p j : ℝ) = (p : ℝ) ^ (2 * j - 1) := by
      rw [T]
      push_cast
      rfl
    rw [hTw, hw, inv_pow]
    field_simp
  have hgeom : ∀ n, m ≤ n → ∑ j ∈ Ioc m n, w ^ (2 * j - 1)
      ≤ 2 * w ^ (2 * m + 1) - 2 * w ^ (2 * n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn]
      have e1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have e2 : w ^ (2 * (n + 1) + 1) = w ^ (2 * n + 1) * (w * w) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, pow_succ, pow_succ]
        ring
      have h1 : w * w ≤ 1 / 4 := by nlinarith
      have h2 : w ^ (2 * n + 1) * (w * w) ≤ w ^ (2 * n + 1) * (1 / 4) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hw0.le _)
      rw [e1, e2]
      have h3 : 0 ≤ w ^ (2 * n + 1) := pow_nonneg hw0.le _
      linarith
  have hsum : ∑ j ∈ Ioc m N, w ^ (2 * j - 1) ≤ 2 * w ^ N := by
    have h1 := hgeom N (by omega)
    have h2 : w ^ (2 * m + 1) ≤ w ^ N :=
      pow_le_pow_of_le_one hw0.le (by linarith) (by omega)
    have h3 : 0 ≤ w ^ (2 * N + 1) := pow_nonneg hw0.le _
    linarith
  refine le_trans (sum_le_sum hterm) ?_
  rw [← mul_sum]
  have h4 : (0 : ℝ) ≤ 4 / r := div_nonneg (by norm_num) B.pos.le
  refine le_trans (mul_le_mul_of_nonneg_left hsum h4) (le_of_eq ?_)
  ring

/-- the digit sets of long blocks have at least `r T` elements -/
lemma prod_J_ge (s : Finset ℕ) (h : ∀ j ∈ s, 2 ≤ r * (T p j : ℝ)) :
    r ^ s.card * ∏ j ∈ s, (T p j : ℝ) ≤ ∏ j ∈ s, ((J θ r p j).card : ℝ) := by
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => mul_nonneg B.pos.le (Nat.cast_nonneg _)) (fun j hj => ?_)
  have h2 := h j hj
  have := (card_Win_bounds (θ := θ j) (s := 0) (T_pos B.p_pos (j := j)) B.lt_half
    (by linarith)).1
  refine le_trans ?_ this
  linarith

/-- The bound with `m = ⌈N/2⌉`. -/
lemma main_bound (N q k g : ℕ) [NeZero q] (hcop : Nat.Coprime p q) (hg : 1 ≤ g)
    (hN : (N + 1) / 2 + k ≤ N) (hlong : ∀ j, (N + 1) / 2 < j → 2 ≤ r * (T p j : ℝ))
    (hsize : q ≤ 2 * p ^ (g * (2 * ((N + 1) / 2) + g))) (V : ℝ)
    (hV : ((∏ j ∈ Ioc (N - k) N, (T p j : ℝ)) + q)
        / (∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ)) ≤ V) :
    E (ball θ r p N) q ≤ 8 / r * ((p : ℝ)⁻¹) ^ N
      + ρ ^ ((N - k - (N + 1) / 2) / g) * Real.sqrt V := by
  have h := allBlocks θ r p q ((N + 1) / 2) k g N B.p_pos B.lt_half hcop hg hN
    (B.nonempty _) (fun j hj => by
      have := hlong j (mem_Ioc.mp hj).1
      linarith) ρ B.rho_pos.le
    (fun j hj x hx => B.factor j (hlong j (mem_Ioc.mp hj).1) x hx) hsize
  refine le_trans h (add_le_add (B.beta_le N hlong) ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (pow_nonneg B.rho_pos.le _)

omit B in
/-- a bound which holds for large `N` holds for all `N`, with a larger constant -/
lemma all_N {f : ℕ → ℝ} (C c : ℝ) (_hC : 0 < C) (hc : 0 < c) (N0 : ℕ) (N : ℕ)
    (htwo : f N ≤ 2) (w : ℝ) (hw : N < N0 → w ≤ N0) (hlarge : N0 ≤ N → f N ≤ C * exp (-c * w)) :
    f N ≤ max C (2 * exp (c * N0)) * exp (-c * w) := by
  rcases le_or_gt N0 N with h | h
  · exact le_trans (hlarge h) (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · have h1 : (1 : ℝ) ≤ exp (c * N0) * exp (-c * w) := by
      rw [← exp_add]
      refine one_le_exp ?_
      have := mul_le_mul_of_nonneg_left (hw h) hc.le
      linarith
    calc f N ≤ 2 := htwo
      _ ≤ 2 * (exp (c * N0) * exp (-c * w)) := by linarith
      _ = 2 * exp (c * N0) * exp (-c * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

end Block

namespace Params

variable (P : Params r p ρ)
include P

/-- **Exponential decay** for all moduli up to `p^(α N)`. -/
theorem exp_decay (α : ℝ) (hα : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (θ : ℕ → ℝ), Block θ r p ρ → ∀ (N q : ℕ) [NeZero q],
      Nat.Coprime p q → (q : ℝ) ≤ (p : ℝ) ^ (α * N) →
        E (ball θ r p N) q ≤ C * exp (-c * N) := by
  set k := ⌈α / 2⌉₊ with hk
  set g := ⌈α⌉₊ with hgdef
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr (by
    rw [hgdef]
    exact (Nat.ceil_pos.mpr hα).ne')
  have hgα : α ≤ g := Nat.le_ceil _
  have hkα : α / 2 ≤ k := Nat.le_ceil _
  have hp0 : (0 : ℝ) < p := lt_trans one_pos P.one_lt_p
  have hp1 : (1 : ℝ) ≤ p := P.one_lt_p.le
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg1
  set a := -log ρ with ha
  have ha0 : 0 < a := neg_pos.mpr (log_neg P.rho_pos P.rho_lt)
  set V := (r ^ k)⁻¹ * (1 + (p : ℝ) ^ (2 * k ^ 2)) with hVdef
  have hrk : 0 < r ^ k := pow_pos P.pos _
  have hV0 : 0 ≤ V := mul_nonneg (inv_nonneg.mpr hrk.le) (by positivity)
  set K0 : ℝ := (2 * k + 1) / (2 * g) + 1 with hK0
  set c := min (log p) (a / (2 * g)) with hc
  have hlogp : 0 < log p := log_pos P.one_lt_p
  have hc0 : 0 < c := lt_min hlogp (div_pos ha0 (by positivity))
  set C := 8 / r + exp (a * K0) * Real.sqrt V with hC
  have hC0 : 0 < C := by
    have h8 : 0 < 8 / r := div_pos (by norm_num) P.pos
    have : 0 ≤ exp (a * K0) * Real.sqrt V := mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)
    linarith
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp P.eventually_long
  set N0 := max N1 (2 * k + 1) with hN0
  refine ⟨max C (2 * exp (c * N0)), c, lt_max_of_lt_left hC0, hc0, fun θ B N q _ hcop hq => ?_⟩
  refine Block.all_N (f := fun N' => E (ball θ r p N) q) C c hC0 hc0 N0 N (E_le_two _ _) (N : ℝ)
    (fun h => by exact_mod_cast h.le) (fun hN => ?_)
  have hlong := hN1 N (le_trans (le_max_left _ _) hN)
  have hNk : 2 * k + 1 ≤ N := le_trans (le_max_right _ _) hN
  set m := (N + 1) / 2 with hm
  have hmk : m + k ≤ N := by omega
  have h2m : N ≤ 2 * m := by omega
  -- the size condition
  have hsize : q ≤ 2 * p ^ (g * (2 * m + g)) := by
    have h1 : α * N ≤ ((g * (2 * m + g) : ℕ) : ℝ) := by
      have h2 : g * N ≤ g * (2 * m + g) := Nat.mul_le_mul_left _ (by omega)
      have h3 : (g : ℝ) * N ≤ ((g * (2 * m + g) : ℕ) : ℝ) := by exact_mod_cast h2
      exact le_trans (mul_le_mul_of_nonneg_right hgα (Nat.cast_nonneg _)) h3
    have h4 : (q : ℝ) ≤ (p : ℝ) ^ (g * (2 * m + g)) := by
      rw [← rpow_natCast]
      exact le_trans hq (rpow_le_rpow_of_exponent_le hp1 h1)
    have h5 : q ≤ p ^ (g * (2 * m + g)) := by exact_mod_cast h4
    omega
  -- the top blocks
  have htop : ∀ j ∈ Ioc (N - k) N, 2 ≤ r * (T p j : ℝ) := fun j hj => hlong j (by
    rw [mem_Ioc] at hj
    omega)
  have hcard : (Ioc (N - k) N).card = k := by
    rw [Nat.card_Ioc]
    omega
  set P := ∏ j ∈ Ioc (N - k) N, (T p j : ℝ) with hP
  have hP0 : 0 < P := prod_pos (fun j _ => by exact_mod_cast T_pos B.p_pos)
  have hL : r ^ k * P ≤ ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ) := by
    have := B.prod_J_ge (θ := θ) _ htop
    rwa [hcard] at this
  have hqP : (q : ℝ) ≤ (p : ℝ) ^ (2 * k ^ 2) * P := by
    have h1 : ∀ j ∈ Ioc (N - k) N, ((p : ℝ) ^ (2 * (N - k) + 1)) ≤ (T p j : ℝ) := by
      intro j hj
      rw [mem_Ioc] at hj
      have : p ^ (2 * (N - k) + 1) ≤ T p j := Nat.pow_le_pow_right B.p_pos (by omega)
      exact_mod_cast this
    have h2 : (p : ℝ) ^ ((2 * (N - k) + 1) * k) ≤ P := by
      have := prod_le_prod₀ (s := Ioc (N - k) N) (f := fun _ => (p : ℝ) ^ (2 * (N - k) + 1))
        (fun _ _ => pow_nonneg hp0.le _) h1
      rwa [prod_const, hcard, ← pow_mul] at this
    have h3 : α * N ≤ ((2 * k ^ 2 + (2 * (N - k) + 1) * k : ℕ) : ℝ) := by
      have h4 : 2 * k * N ≤ 2 * k ^ 2 + (2 * (N - k) + 1) * k := by
        obtain ⟨d, hd⟩ : ∃ d, N = d + k := ⟨N - k, by omega⟩
        rw [hd, Nat.add_sub_cancel]
        nlinarith [Nat.zero_le k]
      have h5 : ((2 * k * N : ℕ) : ℝ) ≤ ((2 * k ^ 2 + (2 * (N - k) + 1) * k : ℕ) : ℝ) := by
        exact_mod_cast h4
      refine le_trans ?_ h5
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      linarith
    calc (q : ℝ) ≤ (p : ℝ) ^ (α * N) := hq
      _ ≤ (p : ℝ) ^ (((2 * k ^ 2 + (2 * (N - k) + 1) * k : ℕ)) : ℝ) :=
          rpow_le_rpow_of_exponent_le hp1 h3
      _ = (p : ℝ) ^ (2 * k ^ 2) * (p : ℝ) ^ ((2 * (N - k) + 1) * k) := by rw [rpow_natCast, pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (pow_nonneg hp0.le _)
  have hV : (P + q) / (∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ)) ≤ V := by
    have h1 : (P + q) / (∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ))
        ≤ ((1 + (p : ℝ) ^ (2 * k ^ 2)) * P) / (r ^ k * P) := by
      refine div_le_div₀ (mul_nonneg (by positivity) hP0.le) ?_ (mul_pos hrk hP0) hL
      linarith
    refine le_trans h1 (le_of_eq ?_)
    rw [mul_div_mul_right _ _ hP0.ne', hVdef, div_eq_inv_mul]
  have hmain := B.main_bound N q k g hcop hg1 hmk hlong hsize V hV
  -- the number of runs
  set G := (N - k - m) / g with hG
  have hGlow : (N : ℝ) / (2 * g) - K0 ≤ (G : ℝ) := by
    have h1 : N - k - m < g * (G + 1) := Nat.lt_mul_div_succ _ hg1
    have h2 : N < 2 * (g * (G + 1)) + 2 * k + 1 := by omega
    have h3 : (N : ℝ) < 2 * ((g : ℝ) * ((G : ℝ) + 1)) + 2 * k + 1 := by exact_mod_cast h2
    have h4 : (N : ℝ) / (2 * g) < (G : ℝ) + 1 + (2 * k + 1) / (2 * g) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * g)]
      have e1 : ((G : ℝ) + 1 + (2 * k + 1) / (2 * g)) * (2 * g)
          = 2 * ((g : ℝ) * ((G : ℝ) + 1)) + 2 * k + 1 := by
        field_simp
        ring
      rw [e1]
      exact h3
    rw [hK0]
    linarith
  have hρG : ρ ^ G ≤ exp (a * K0) * exp (-c * N) := by
    have h1 : ρ ^ G = exp (-a * G) := by
      rw [ha, neg_neg, mul_comm, exp_nat_mul, exp_log B.rho_pos]
    rw [h1, ← exp_add]
    refine exp_le_exp.mpr ?_
    have h2 := mul_le_mul_of_nonneg_left hGlow ha0.le
    have h3 : c * N ≤ a / (2 * g) * N :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    have e1 : a * ((N : ℝ) / (2 * g) - K0) = a / (2 * g) * N - a * K0 := by
      field_simp
    linarith
  have hbeta : ((p : ℝ)⁻¹) ^ N ≤ exp (-c * N) := by
    have h1 : ((p : ℝ)⁻¹) ^ N = exp (-log p * N) := by
      rw [mul_comm, exp_nat_mul, exp_neg, exp_log hp0]
    rw [h1]
    refine exp_le_exp.mpr ?_
    have h2 : c * N ≤ log p * N :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    linarith
  refine le_trans hmain ?_
  have h8 : (0 : ℝ) ≤ 8 / r := div_nonneg (by norm_num) B.pos.le
  calc 8 / r * ((p : ℝ)⁻¹) ^ N + ρ ^ G * Real.sqrt V
      ≤ 8 / r * exp (-c * N) + exp (a * K0) * exp (-c * N) * Real.sqrt V :=
        add_le_add (mul_le_mul_of_nonneg_left hbeta h8)
          (mul_le_mul_of_nonneg_right hρG (Real.sqrt_nonneg _))
    _ = C * exp (-c * N) := by
        rw [hC]
        ring

/-- **The estimate for large moduli**, `p^N < q` and `40 log_p q ≤ N^2 - 5 N`. -/
theorem large_bound : ∀ᶠ N : ℕ in atTop, ∀ (θ : ℕ → ℝ), Block θ r p ρ → ∀ (q : ℕ) [NeZero q],
    Nat.Coprime p q → (N : ℝ) < logb p q → 40 * logb p q ≤ (N : ℝ) * N - 5 * N →
    E (ball θ r p N) q ≤ 8 / r * ((p : ℝ)⁻¹) ^ N
      + exp (-log r / 2) * Real.sqrt 2
        * exp (-(-log ρ * ((N : ℝ) ^ 2 / (5 * logb p q))) + -log r * (logb p q / N) / 2) := by
  have hp0 : (0 : ℝ) < p := lt_trans one_pos P.one_lt_p
  have hp1 : (1 : ℝ) ≤ p := P.one_lt_p.le
  have hr1 : r < 1 := lt_trans P.lt_half (by norm_num)
  set a := -log ρ with ha
  have ha0 : 0 < a := neg_pos.mpr (log_neg P.rho_pos P.rho_lt)
  set b := -log r with hb
  have hb0 : 0 < b := neg_pos.mpr (log_neg P.pos hr1)
  filter_upwards [P.eventually_long, eventually_ge_atTop 9] with N hlong h9 θ B q _ hcop hMN h40
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set M := logb p q with hM
  have hpM : (p : ℝ) ^ M = q := rpow_logb hp0 B.one_lt_p.ne' hq0
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast h9
  have hN0r : (0 : ℝ) < N := by linarith
  have hM0 : 0 < M := lt_trans hN0r hMN
  set g := ⌈M / N⌉₊ with hgdef
  have hMN1 : 1 < M / N := by
    rw [lt_div_iff₀ hN0r]
    linarith
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr (by
    rw [hgdef]
    exact (Nat.ceil_pos.mpr (lt_trans one_pos hMN1)).ne')
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg1
  have hglow : M / N ≤ g := Nat.le_ceil _
  have hgup : (g : ℝ) < M / N + 1 := Nat.ceil_lt_add_one (le_of_lt (lt_trans one_pos hMN1))
  have hgN : M ≤ (g : ℝ) * N := (div_le_iff₀ hN0r).mp hglow
  -- `g` is small compared with `N`
  have h8g : 8 * (g : ℝ) ≤ N := by
    have h2 : (g : ℝ) * N < M + N := by
      have h3 : (g : ℝ) * N < (M / N + 1) * N := mul_lt_mul_of_pos_right hgup hN0r
      have e1 : (M / N + 1) * N = M + N := by field_simp
      linarith
    have h4 : (8 * (g : ℝ)) * N ≤ N * N := by
      have h5 : (9 : ℝ) * N ≤ N * N := mul_le_mul_of_nonneg_right hNr hN0r.le
      have e1 : (8 * (g : ℝ)) * N = 8 * ((g : ℝ) * N) := by ring
      linarith
    exact le_of_mul_le_mul_right h4 hN0r
  have h8gn : 8 * g ≤ N := by exact_mod_cast h8g
  set m := (N + 1) / 2 with hm
  have hmg : m + g ≤ N := by omega
  have h2m : N ≤ 2 * m := by omega
  -- the size condition
  have hqpow : (q : ℝ) ≤ (p : ℝ) ^ (g * N) := by
    rw [← hpM, ← rpow_natCast]
    refine rpow_le_rpow_of_exponent_le hp1 ?_
    push_cast
    exact hgN
  have hsize : q ≤ 2 * p ^ (g * (2 * m + g)) := by
    have h2 : q ≤ p ^ (g * N) := by exact_mod_cast hqpow
    have h3 : p ^ (g * N) ≤ p ^ (g * (2 * m + g)) :=
      Nat.pow_le_pow_right B.p_pos (Nat.mul_le_mul_left _ (by omega))
    omega
  -- the top blocks
  have htop : ∀ j ∈ Ioc (N - g) N, 2 ≤ r * (T p j : ℝ) := fun j hj => hlong j (by
    rw [mem_Ioc] at hj
    omega)
  have hcard : (Ioc (N - g) N).card = g := by
    rw [Nat.card_Ioc]
    omega
  set P := ∏ j ∈ Ioc (N - g) N, (T p j : ℝ) with hP
  have hP0 : 0 < P := prod_pos (fun j _ => by exact_mod_cast T_pos B.p_pos)
  have hrg : 0 < r ^ g := pow_pos B.pos _
  have hL : r ^ g * P ≤ ∏ j ∈ Ioc (N - g) N, ((J θ r p j).card : ℝ) := by
    have := B.prod_J_ge (θ := θ) _ htop
    rwa [hcard] at this
  have hqP : (q : ℝ) ≤ P := by
    have h2 : ∀ j ∈ Ioc (N - g) N, ((p : ℝ) ^ N) ≤ (T p j : ℝ) := by
      intro j hj
      rw [mem_Ioc] at hj
      have : p ^ N ≤ T p j := Nat.pow_le_pow_right B.p_pos (by omega)
      exact_mod_cast this
    have h3 : (p : ℝ) ^ (g * N) ≤ P := by
      have := prod_le_prod₀ (s := Ioc (N - g) N) (f := fun _ => (p : ℝ) ^ N)
        (fun _ _ => pow_nonneg hp0.le _) h2
      rwa [prod_const, hcard, ← pow_mul, mul_comm] at this
    exact le_trans hqpow h3
  have hV : (P + q) / (∏ j ∈ Ioc (N - g) N, ((J θ r p j).card : ℝ)) ≤ (r ^ g)⁻¹ * 2 := by
    have h2 : (P + q) / (∏ j ∈ Ioc (N - g) N, ((J θ r p j).card : ℝ))
        ≤ (2 * P) / (r ^ g * P) := by
      refine div_le_div₀ (by positivity) ?_ (mul_pos hrg hP0) hL
      linarith
    refine le_trans h2 (le_of_eq ?_)
    rw [mul_div_mul_right _ _ hP0.ne', div_eq_inv_mul]
  have hmain := B.main_bound N q g g hcop hg1 hmg hlong hsize _ hV
  -- the number of runs
  set G := (N - g - m) / g with hG
  have hGlow : (N : ℝ) ^ 2 / (5 * M) ≤ (G : ℝ) := by
    have h2 : N - g - m < g * (G + 1) := Nat.lt_mul_div_succ _ hg1
    have h3 : N < 2 * (g * (G + 1)) + 2 * g + 1 := by omega
    have h4 : (N : ℝ) < 2 * ((g : ℝ) * ((G : ℝ) + 1)) + 2 * g + 1 := by exact_mod_cast h3
    have h5 : (g : ℝ) * N ≤ 2 * M := by
      have h6 : (g : ℝ) * N < (M / N + 1) * N := mul_lt_mul_of_pos_right hgup hN0r
      have e1 : (M / N + 1) * N = M + N := by field_simp
      linarith
    exact runs_ge h4 h5 h40 hM0 hN0r (Nat.cast_nonneg _)
  have h2 : ρ ^ G = exp (-a * G) := by
    rw [ha, neg_neg, mul_comm, exp_nat_mul, exp_log B.rho_pos]
  have h3 : Real.sqrt ((r ^ g)⁻¹ * 2) = exp (b * g / 2) * Real.sqrt 2 := by
    have h4 : (r ^ g)⁻¹ = exp (b * g / 2) ^ 2 := by
      rw [← exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (b * g / 2) = (g : ℝ) * b := by
        push_cast
        ring
      rw [this, exp_nat_mul, hb, exp_neg, exp_log B.pos, inv_pow]
    rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le]
  have h5 : exp (-a * G) * exp (b * g / 2)
      ≤ exp (b / 2) * exp (-(a * ((N : ℝ) ^ 2 / (5 * M))) + b * (M / N) / 2) := by
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have h6 : a * ((N : ℝ) ^ 2 / (5 * M)) ≤ a * G := mul_le_mul_of_nonneg_left hGlow ha0.le
    have h7 : b * g ≤ b * (M / N + 1) := mul_le_mul_of_nonneg_left hgup.le hb0.le
    have e2 : b * (M / N + 1) = b * (M / N) + b := by ring
    have e3 : -a * (G : ℝ) = -(a * G) := by ring
    linarith
  refine le_trans hmain (add_le_add le_rfl ?_)
  rw [h2, h3]
  calc exp (-a * G) * (exp (b * g / 2) * Real.sqrt 2)
      = (exp (-a * G) * exp (b * g / 2)) * Real.sqrt 2 := by ring
    _ ≤ (exp (b / 2) * exp (-(a * ((N : ℝ) ^ 2 / (5 * M))) + b * (M / N) / 2)) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **Moduli up to `p^(c₀ N^(3/2))`**: the residues are within `C e^(-c √N)` of uniform. -/
theorem sqrt_decay (c0 : ℝ) (hc0 : 0 < c0)
    (hcond : c0 ^ 2 < 2 * log (1 / ρ) / (5 * log (1 / r))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (θ : ℕ → ℝ), Block θ r p ρ → ∀ (N q : ℕ) [NeZero q],
      Nat.Coprime p q → logb p q ≤ c0 * (N : ℝ) ^ (3 / 2 : ℝ) →
        E (ball θ r p N) q ≤ C * exp (-c * √N) := by
  have hp0 : (0 : ℝ) < p := lt_trans one_pos P.one_lt_p
  have hp1 : (1 : ℝ) ≤ p := P.one_lt_p.le
  have hr1 : r < 1 := lt_trans P.lt_half (by norm_num)
  set a := -log ρ with ha
  have ha0 : 0 < a := neg_pos.mpr (log_neg P.rho_pos P.rho_lt)
  set b := -log r with hb
  have hb0 : 0 < b := neg_pos.mpr (log_neg P.pos hr1)
  have hcond' : c0 ^ 2 * (5 * b) < 2 * a := by
    have h1 : log (1 / ρ) = a := by rw [ha, one_div, log_inv]
    have h2 : log (1 / r) = b := by rw [hb, one_div, log_inv]
    rw [h1, h2, lt_div_iff₀ (by positivity)] at hcond
    exact hcond
  set c2 := a / (5 * c0) - b * c0 / 2 with hc2
  have hc20 : 0 < c2 := by
    have e1 : c2 = (2 * a - c0 ^ 2 * (5 * b)) / (10 * c0) := by
      rw [hc2]
      field_simp
      ring
    rw [e1]
    exact div_pos (by linarith) (by positivity)
  obtain ⟨C1, c1, hC1, hc1, h1⟩ := P.exp_decay 1 one_pos
  have hlogp : 0 < log p := log_pos P.one_lt_p
  set c := min (min c1 c2) (log p) with hc
  have hc0' : 0 < c := lt_min (lt_min hc1 hc20) hlogp
  have hcc1 : c ≤ c1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcc2 : c ≤ c2 := le_trans (min_le_left _ _) (min_le_right _ _)
  set C3 := 8 / r + exp (b / 2) * Real.sqrt 2 with hC3
  have hC30 : 0 < C3 := by
    have h8 : 0 < 8 / r := div_pos (by norm_num) P.pos
    have : 0 ≤ exp (b / 2) * Real.sqrt 2 := mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)
    linarith
  -- how large `N` has to be
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop, (∀ j, (N + 1) / 2 < j → 2 ≤ r * (T p j : ℝ)) ∧
      40 * c0 + 8 ≤ √(N : ℝ) ∧ 9 ≤ N ∧ (∀ (θ : ℕ → ℝ), Block θ r p ρ → ∀ (q : ℕ) [NeZero q],
        Nat.Coprime p q → (N : ℝ) < logb p q → 40 * logb p q ≤ (N : ℝ) * N - 5 * N →
        E (ball θ r p N) q ≤ 8 / r * ((p : ℝ)⁻¹) ^ N
          + exp (-log r / 2) * Real.sqrt 2
            * exp (-(-log ρ * ((N : ℝ) ^ 2 / (5 * logb p q))) + -log r * (logb p q / N) / 2)) := by
    filter_upwards [P.eventually_long, hsqrt.eventually_ge_atTop (40 * c0 + 8),
      eventually_ge_atTop 9, P.large_bound] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  set C2 := max C3 (2 * exp (c * N0)) with hC2
  refine ⟨max C1 C2, c, lt_max_of_lt_left hC1, hc0', fun θ B N q _ hcop hq => ?_⟩
  have hsqN : √(N : ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set M := logb p q with hM
  have hpM : (p : ℝ) ^ M = q := rpow_logb hp0 B.one_lt_p.ne' hq0
  rcases le_or_gt M N with hMN | hMN
  · -- small moduli
    have h2 := h1 θ B N q hcop (by
      rw [one_mul, ← hpM]
      exact rpow_le_rpow_of_exponent_le hp1 hMN)
    refine le_trans h2 (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr ?_) (exp_pos _).le
      (le_trans hC1.le (le_max_left _ _)))
    have h3 : c * √(N : ℝ) ≤ c1 * N :=
      mul_le_mul hcc1 hsqN (Real.sqrt_nonneg _) hc1.le
    linarith
  · -- large moduli
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (exp_pos _).le)
    refine Block.all_N (f := fun N' => E (ball θ r p N) q) C3 c hC30 hc0' N0 N (E_le_two _ _)
      (√(N : ℝ)) (fun h => le_trans hsqN (by exact_mod_cast h.le)) (fun hN => ?_)
    obtain ⟨hlong, hs, h9, hlg⟩ := hN0 N hN
    set s := √(N : ℝ) with hsdef
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
    have hNr : (9 : ℝ) ≤ N := by exact_mod_cast h9
    have hN0r : (0 : ℝ) < N := by linarith
    have hM0 : 0 < M := lt_trans hN0r hMN
    have hM32 : M ≤ c0 * (s * N) := by
      have e1 : (N : ℝ) ^ (3 / 2 : ℝ) = s * N := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add hN0r, rpow_one, hsdef,
          Real.sqrt_eq_rpow]
      rwa [e1] at hq
    have hmain := hlg θ B q hcop hMN (forty_le hM32 hss hs hc0 hN0r)
    have hMs : M / N ≤ c0 * s := by
      rw [div_le_iff₀ hN0r]
      calc M ≤ c0 * (s * N) := hM32
        _ = c0 * s * N := by ring
    have hGs : s / (5 * c0) ≤ (N : ℝ) ^ 2 / (5 * M) := sqrt_le_runs hM32 hss hs0 hc0 hM0
    have htail : exp (-(a * ((N : ℝ) ^ 2 / (5 * M))) + b * (M / N) / 2) ≤ exp (-c * s) := by
      refine exp_le_exp.mpr ?_
      have h6 : a * (s / (5 * c0)) ≤ a * ((N : ℝ) ^ 2 / (5 * M)) :=
        mul_le_mul_of_nonneg_left hGs ha0.le
      have h7 : b * (M / N) ≤ b * (c0 * s) := mul_le_mul_of_nonneg_left hMs hb0.le
      have h8 : c * s ≤ c2 * s := mul_le_mul_of_nonneg_right hcc2 hs0
      have e1 : c2 * s = a * (s / (5 * c0)) - b * (c0 * s) / 2 := by
        rw [hc2]
        field_simp
      have e4 : -c * s = -(c * s) := by ring
      linarith
    have hbeta : ((p : ℝ)⁻¹) ^ N ≤ exp (-c * s) := by
      have h2 : ((p : ℝ)⁻¹) ^ N = exp (-log p * N) := by
        rw [mul_comm, exp_nat_mul, exp_neg, exp_log hp0]
      rw [h2]
      refine exp_le_exp.mpr ?_
      have h3 : c * s ≤ log p * N :=
        mul_le_mul (min_le_right _ _) hsqN hs0 hlogp.le
      have e1 : -log p * N = -(log p * N) := by ring
      have e2 : -c * s = -(c * s) := by ring
      linarith
    refine le_trans hmain ?_
    have h8 : (0 : ℝ) ≤ 8 / r := div_nonneg (by norm_num) B.pos.le
    have h9' : (0 : ℝ) ≤ exp (b / 2) * Real.sqrt 2 :=
      mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)
    calc 8 / r * ((p : ℝ)⁻¹) ^ N
          + exp (b / 2) * Real.sqrt 2 * exp (-(a * ((N : ℝ) ^ 2 / (5 * M))) + b * (M / N) / 2)
        ≤ 8 / r * exp (-c * s) + exp (b / 2) * Real.sqrt 2 * exp (-c * s) :=
          add_le_add (mul_le_mul_of_nonneg_left hbeta h8) (mul_le_mul_of_nonneg_left htail h9')
      _ = C3 * exp (-c * s) := by
          rw [hC3]
          ring

end Params

namespace Block

variable (B : Block θ r p ρ)
include B

/-- **`log q_N = o(N^(3/2))`**: the residues tend to uniform. -/
theorem tendsto_uniform (q : ℕ → ℕ) [∀ N, NeZero (q N)] (hcop : ∀ N, Nat.Coprime p (q N))
    (hq : Tendsto (fun N : ℕ => log (q N) / (N : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => E (ball θ r p N) (q N)) atTop (𝓝 0) := by
  have hr1 : r < 1 := lt_trans B.lt_half (by norm_num)
  have ha : 0 < log (1 / ρ) := by
    rw [one_div, log_inv]
    exact neg_pos.mpr (log_neg B.rho_pos B.rho_lt)
  have hb : 0 < log (1 / r) := by
    rw [one_div, log_inv]
    exact neg_pos.mpr (log_neg B.pos hr1)
  set R := 2 * log (1 / ρ) / (5 * log (1 / r)) with hR
  have hR0 : 0 < R := div_pos (by linarith) (by linarith)
  set c0 := √(R / 2) with hc0def
  have hc0 : 0 < c0 := Real.sqrt_pos.mpr (by linarith)
  have hcond : c0 ^ 2 < R := by
    rw [hc0def, Real.sq_sqrt (by linarith)]
    linarith
  obtain ⟨C, c, _, hc, h⟩ := B.toParams.sqrt_decay c0 hc0 hcond
  have hlogp : 0 < log p := log_pos B.one_lt_p
  have hev : ∀ᶠ N : ℕ in atTop, E (ball θ r p N) (q N) ≤ C * exp (-c * √(N : ℝ)) := by
    filter_upwards [hq.eventually_le_const (mul_pos hc0 hlogp), eventually_ge_atTop 1]
      with N hN h1
    refine h θ B N (q N) (hcop N) ?_
    have hNr : (0 : ℝ) < N := by exact_mod_cast h1
    have hpow : (0 : ℝ) < (N : ℝ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hNr _
    rw [div_le_iff₀ hpow] at hN
    rw [logb, div_le_iff₀ hlogp]
    calc log (q N) ≤ c0 * log p * (N : ℝ) ^ (3 / 2 : ℝ) := hN
      _ = c0 * (N : ℝ) ^ (3 / 2 : ℝ) * log p := by ring
  have hlim : Tendsto (fun N : ℕ => C * exp (-c * √(N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => c * √(N : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
    have h2 := (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    rw [mul_zero] at h2
    refine h2.congr (fun N => ?_)
    simp [Function.comp, neg_mul]
  exact squeeze_zero' (Eventually.of_forall (fun N => E_nonneg _ _)) hev hlim

end Block

/-! ### Targets `0` -/

lemma half_le_rho {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) : 0 < (1 + cos x) / 2 := by
  have : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hx⟩
  linarith

lemma rho_lt_one {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π) : (1 + cos x) / 2 < 1 := by
  have : cos x < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl hx hx0
  rw [cos_zero] at this
  linarith

lemma block_zero (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) :
    Block (fun _ => 0) r p ((1 + cos (π * r / 4)) / 2) := by
  have hp0 : 0 < p := lt_of_lt_of_le two_pos hp
  have h1 : 0 < π * r / 4 := by
    have := mul_pos pi_pos hr0
    linarith
  have h2 : π * r / 4 ≤ π / 2 := by nlinarith [pi_pos]
  exact ⟨⟨hp, hr0, hr, half_le_rho h1.le h2, rho_lt_one h1 (by linarith [pi_pos])⟩,
    fun n => ⟨0, zero_mem_ball r p hp0 hr0 n⟩,
    fun j hj x hx => factor_zero r p j hp0 hr0 hr (by linarith) x hx⟩

lemma block_targets (θ : ℕ → ℝ) (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr : r < 1 / 2)
    (hrp : 1 < 2 * r * p) : Block θ r p ((1 + cos (π * r / 8)) / 2) := by
  have hp0 : 0 < p := lt_of_lt_of_le two_pos hp
  have hr0 : 0 < r := by
    by_contra hc
    push Not at hc
    have : 2 * r * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg p)
    linarith
  have h1 : 0 < π * r / 8 := by
    have := mul_pos pi_pos hr0
    linarith
  have h2 : π * r / 8 ≤ π / 2 := by nlinarith [pi_pos]
  exact ⟨⟨hp, hr0, hr, half_le_rho h1.le h2, rho_lt_one h1 (by linarith [pi_pos])⟩,
    ball_nonempty θ r p hp0 hr hrp,
    fun j hj x hx => factor_targets θ r p j hp0 hr0 hr hj x hx⟩

section
variable (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2)
include hp hr0 hr

theorem exp_decay_zero (α : ℝ) (hα : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      (q : ℝ) ≤ (p : ℝ) ^ (α * N) → E (ball (fun _ => 0) r p N) q ≤ C * exp (-c * N) := by
  have B := block_zero r p hp hr0 hr
  obtain ⟨C, c, hC, hc, h⟩ := B.toParams.exp_decay α hα
  exact ⟨C, c, hC, hc, h _ B⟩

theorem sqrt_decay_zero (c0 : ℝ) (hc0 : 0 < c0)
    (hcond : c0 ^ 2 < 2 * log (1 / ((1 + cos (π * r / 4)) / 2)) / (5 * log (1 / r))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c0 * (N : ℝ) ^ (3 / 2 : ℝ) → E (ball (fun _ => 0) r p N) q ≤ C * exp (-c * √N) := by
  have B := block_zero r p hp hr0 hr
  obtain ⟨C, c, hC, hc, h⟩ := B.toParams.sqrt_decay c0 hc0 hcond
  exact ⟨C, c, hC, hc, h _ B⟩

theorem tendsto_zero_zero (q : ℕ → ℕ) [∀ N, NeZero (q N)] (hcop : ∀ N, Nat.Coprime p (q N))
    (hq : Tendsto (fun N : ℕ => log (q N) / (N : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => E (ball (fun _ => 0) r p N) (q N)) atTop (𝓝 0) :=
  (block_zero r p hp hr0 hr).tendsto_uniform q hcop hq

end

/-! ### Arbitrary targets, with constants which do not depend on them -/

section
variable (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr : r < 1 / 2) (hrp : 1 < 2 * r * p)
include hp hr hrp

lemma params_targets : Params r p ((1 + cos (π * r / 8)) / 2) :=
  (block_targets (fun _ => 0) r p hp hr hrp).toParams

/-- the constants are chosen before the targets -/
theorem exp_decay_targets (α : ℝ) (hα : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (θ : ℕ → ℝ) (N q : ℕ) [NeZero q], Nat.Coprime p q →
      (q : ℝ) ≤ (p : ℝ) ^ (α * N) → E (ball θ r p N) q ≤ C * exp (-c * N) := by
  obtain ⟨C, c, hC, hc, h⟩ := (params_targets r p hp hr hrp).exp_decay α hα
  exact ⟨C, c, hC, hc, fun θ => h θ (block_targets θ r p hp hr hrp)⟩

theorem sqrt_decay_targets (c0 : ℝ) (hc0 : 0 < c0)
    (hcond : c0 ^ 2 < 2 * log (1 / ((1 + cos (π * r / 8)) / 2)) / (5 * log (1 / r))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (θ : ℕ → ℝ) (N q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c0 * (N : ℝ) ^ (3 / 2 : ℝ) → E (ball θ r p N) q ≤ C * exp (-c * √N) := by
  obtain ⟨C, c, hC, hc, h⟩ := (params_targets r p hp hr hrp).sqrt_decay c0 hc0 hcond
  exact ⟨C, c, hC, hc, fun θ => h θ (block_targets θ r p hp hr hrp)⟩

theorem tendsto_zero_targets (θ : ℕ → ℝ) (q : ℕ → ℕ) [∀ N, NeZero (q N)]
    (hcop : ∀ N, Nat.Coprime p (q N))
    (hq : Tendsto (fun N : ℕ => log (q N) / (N : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => E (ball θ r p N) (q N)) atTop (𝓝 0) :=
  (block_targets θ r p hp hr hrp).tendsto_uniform q hcop hq

end

end ThreePrimesAllModuliM55
