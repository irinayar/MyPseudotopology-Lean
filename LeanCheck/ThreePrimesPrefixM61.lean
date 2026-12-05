import LeanCheck.ThreePrimesDigitsM60

/-!
# ThreePrimesPrefixM61: all initial segments of the ball, whole blocks and parts

With `D n` the worst initial segment of the ball of depth `n` (divided by the size of the ball),
`q` prime to `p`:

* `prefix_step`: `D (m+1) ≤ (q + 3) (K m / K (m+1)) D m`, where `K n` is the size of the ball;
  `prefix_step_ratio`: `D (m+1) ≤ (q + 8) / (2 r T - 2) * D m` when `1 < r T`;
  `prefix_step_count`: `D (m+1) ≤ (q + 3) / (2 r T - 1) * D m` when `1 < 2 r T`.
* `prefix_rate`: for `0 < α < 2` and `c < (1 - α/2)^2 log p`, `D N ≤ exp (-c N^2)` for all
  large `N` and all `q ≤ p^(α N)`.
* `prefix_critical`, `prefix_critical_sq`: the bounds `2 p^(-k (H - k))` and `2 p^(1 - H^2/4)`,
  with `H = 2 N - log_p ((q + 8) / r)`.
* `dsc_interval_le`: every interval costs at most twice the worst initial segment.
No `sorry`, no new axiom.
-/

namespace ThreePrimesPrefixM61

open Finset Real Filter ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55 ThreePrimesSegmentsM56
  ThreePrimesDigitsM60
open scoped Classical

variable {q : ℕ} [NeZero q]

/-- a run of whole blocks: convolution with a centred vector -/
lemma run_le (B : Finset ℕ) (Qn t1 t2 : ℕ) (hQ : ∀ y ∈ B, y < Qn) (hcop : Nat.Coprime Qn q)
    (h : t1 ≤ t2) :
    ∑ a : ZMod q, |cv (Pset B Qn (Qn * t2)) q a - cv (Pset B Qn (Qn * t1)) q a|
      ≤ (q : ℝ) / 2 * dsc B q := by
  set σ : ZMod q := (Qn : ZMod q) with hσ
  have hσu : IsUnit σ := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hsum : ∀ n, t1 ≤ n → ∀ a : ZMod q,
      cv (Pset B Qn (Qn * n)) q a - cv (Pset B Qn (Qn * t1)) q a
        = ∑ s ∈ Ico t1 n, cv B q (a - σ * s) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      intro a
      have h1 := Pset_split B Qn n Qn le_rfl
      rw [filter_true_of_mem hQ] at h1
      have h2 := Pset_split_disjoint B Qn n Qn
      rw [filter_true_of_mem hQ] at h2
      rw [sum_Ico_succ_top hn, ← ih a, Nat.mul_succ, h1, cv_union h2, cv_image_add]
      have : ((Qn * n : ℕ) : ZMod q) = σ * n := by
        rw [hσ]
        push_cast
        rfl
      rw [this]
      ring
  set N : ZMod q → ℝ := fun c => (((Ico t1 t2).filter (fun s : ℕ => 0 + σ * (s : ZMod q) = c)).card : ℝ)
    with hN
  have hconv : ∀ a : ZMod q, ∑ s ∈ Ico t1 t2, cv B q (a - σ * s)
      = ∑ b : ZMod q, cv B q b * (N (a - b) - ((t2 - t1 : ℕ) : ℝ) / q) := by
    intro a
    have h1 : ∑ s ∈ Ico t1 t2, cv B q (a - σ * s) = ∑ b : ZMod q, cv B q b * N (a - b) := by
      have h2 := sum_fiberwise (Ico t1 t2) (fun s : ℕ => a - σ * (s : ZMod q))
        (fun s => cv B q (a - σ * s))
      rw [← h2]
      refine sum_congr rfl (fun b _ => ?_)
      rw [sum_congr rfl (fun s hs => by rw [(mem_filter.mp hs).2]), sum_const, nsmul_eq_mul,
        mul_comm, hN]
      congr 3
      refine filter_congr (fun s _ => ?_)
      rw [zero_add]
      constructor
      · intro h
        rw [← h]
        ring
      · intro h
        rw [h]
        ring
    have h3 : ∑ b : ZMod q, cv B q b * (((t2 - t1 : ℕ) : ℝ) / q) = 0 := by
      rw [← sum_mul, sum_cv, zero_mul]
    rw [h1, sum_congr rfl (fun b _ => mul_sub (cv B q b) (N (a - b)) (((t2 - t1 : ℕ) : ℝ) / q)),
      sum_sub_distrib, h3, sub_zero]
  have hdev : ∑ c : ZMod q, |N c - ((t2 - t1 : ℕ) : ℝ) / q| ≤ q / 2 := interval_dev σ 0 hσu t1 t2
  have h4 : ∀ a : ZMod q, |cv (Pset B Qn (Qn * t2)) q a - cv (Pset B Qn (Qn * t1)) q a|
      ≤ ∑ b : ZMod q, |cv B q b| * |N (a - b) - ((t2 - t1 : ℕ) : ℝ) / q| := by
    intro a
    rw [hsum t2 h a, hconv]
    exact le_trans (abs_sum_le_sum_abs _ _) (le_of_eq (sum_congr rfl (fun b _ => abs_mul _ _)))
  refine le_trans (sum_le_sum (fun a _ => h4 a)) ?_
  rw [sum_comm]
  unfold dsc
  rw [mul_sum]
  refine sum_le_sum (fun b _ => ?_)
  rw [← mul_sum, mul_comm ((q : ℝ) / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [ThreePrimesDigitsM60.sum_sub_right (fun c => |N c - ((t2 - t1 : ℕ) : ℝ) / q|)]
  exact hdev

/-- an interval of the periodic set, whole blocks bounded by `q/2` -/
lemma interval_le (B : Finset ℕ) (Qn u w : ℕ) (hQ0 : 0 < Qn) (hQ : ∀ y ∈ B, y < Qn)
    (hcop : Nat.Coprime Qn q) (h : u ≤ w) :
    ∑ a : ZMod q, |cv (Pset B Qn w) q a - cv (Pset B Qn u) q a|
      ≤ (q : ℝ) / 2 * dsc B q + dsc (B.filter (fun y => y < w % Qn)) q
        + dsc (B.filter (fun y => y < u % Qn)) q := by
  have key : ∀ a : ZMod q, |cv (Pset B Qn w) q a - cv (Pset B Qn u) q a|
      ≤ |cv (Pset B Qn (Qn * (w / Qn))) q a - cv (Pset B Qn (Qn * (u / Qn))) q a|
        + |cv ((B.filter (fun y => y < w % Qn)).image (fun y => Qn * (w / Qn) + y)) q a|
        + |cv ((B.filter (fun y => y < u % Qn)).image (fun y => Qn * (u / Qn) + y)) q a| := by
    intro a
    rw [cv_Pset B Qn w q hQ0, cv_Pset B Qn u q hQ0]
    set A := cv (Pset B Qn (Qn * (w / Qn))) q a
    set C := cv (Pset B Qn (Qn * (u / Qn))) q a
    set x := cv ((B.filter (fun y => y < w % Qn)).image (fun y => Qn * (w / Qn) + y)) q a
    set z := cv ((B.filter (fun y => y < u % Qn)).image (fun y => Qn * (u / Qn) + y)) q a
    have h1 : A + x - (C + z) = (A - C) + x + -z := by ring
    rw [h1]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg]
    exact add_le_add (abs_add_le _ _) le_rfl
  refine le_trans (sum_le_sum (fun a _ => key a)) ?_
  rw [sum_add_distrib, sum_add_distrib]
  refine add_le_add (add_le_add (run_le B Qn _ _ hQ hcop (Nat.div_le_div_right h))
    (le_of_eq ?_)) (le_of_eq ?_)
  · exact dsc_image_add _ _ q
  · exact dsc_image_add _ _ q

/-- **One step**, with the factor `q + 3`. -/
theorem prefix_step (θ : ℕ → ℝ) (r : ℝ) (p m : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hcop : Nat.Coprime p q) (hne : (ball θ r p m).Nonempty) (hne' : (ball θ r p (m + 1)).Nonempty) :
    Dseg θ r p q (m + 1)
      ≤ (q + 3) * (((ball θ r p m).card : ℝ) / (ball θ r p (m + 1)).card) * Dseg θ r p q m := by
  set B := ball θ r p m with hBdef
  set Qn := Q p (m + 1) with hQn
  set Tn := T p (m + 1) with hTn
  have hQ0 : 0 < Qn := Q_pos hp
  have hT0 : 0 < Tn := T_pos hp
  have hBlt : ∀ y ∈ B, y < Qn := ball_lt hp m
  have hcopQ : Nat.Coprime Qn q := Nat.Coprime.pow_left _ hcop
  have hv : (0 : ℝ) < B.card := by exact_mod_cast hne.card_pos
  have hK : (0 : ℝ) < (ball θ r p (m + 1)).card := by exact_mod_cast hne'.card_pos
  set v : ℝ := (B.card : ℝ) with hvdef
  set Dm := Dseg θ r p q m with hDm
  have hpart : ∀ c, dsc (B.filter (fun y => y < c)) q ≤ Dm * v := fun c => dsc_le_Dseg hp hne c
  have hdscB : dsc B q ≤ Dm * v := by
    have h1 : B.filter (fun y => y < Qn) = B := filter_true_of_mem hBlt
    have h2 := hpart Qn
    rwa [h1] at h2
  have hDm0 : 0 ≤ Dm := Dseg_nonneg _ _ _ _ _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine Dseg_le hne' _ (fun L => ?_)
  have hfinal : dsc ((ball θ r p (m + 1)).filter (fun x => x < L)) q ≤ (q + 3) * (Dm * v) := by
    obtain ⟨a, len, haN, hlenN, _, hmem⟩ :=
      Win_intervals (Qn * Tn) (Nat.mul_pos hQ0 hT0) r (θ (m + 1)) hr0 hr
    set N := Qn * Tn with hNdef
    set w1 := min (min (a + len) N) L with hw1
    set u1 := min a w1 with hu1
    set w2 := min (a + len - N) L with hw2
    have hu1w1 : u1 ≤ w1 := min_le_right _ _
    have hset : (ball θ r p (m + 1)).filter (fun x => x < L)
        = (Pset B Qn w1 \ Pset B Qn u1) ∪ Pset B Qn w2 := by
      ext x
      rw [mem_filter, mem_ball_succ θ r p m x hp, ← hQn, ← hTn, ← hNdef, hmem x, mem_union,
        Finset.mem_sdiff, mem_Pset, mem_Pset, mem_Pset, ← hBdef]
      constructor
      · rintro ⟨⟨⟨hxN, hw⟩, hxB⟩, hxL⟩
        rcases hw with h | h
        · left
          exact ⟨⟨by omega, hxB⟩, fun hc => by omega⟩
        · right
          exact ⟨by omega, hxB⟩
      · rintro (⟨⟨h1, hxB⟩, h2⟩ | ⟨h1, hxB⟩)
        · have h3 : ¬x < u1 := fun hc => h2 ⟨hc, hxB⟩
          exact ⟨⟨⟨by omega, Or.inl (by omega)⟩, hxB⟩, by omega⟩
        · exact ⟨⟨⟨by omega, Or.inr (by omega)⟩, hxB⟩, by omega⟩
    have hsub : Pset B Qn u1 ⊆ Pset B Qn w1 := by
      intro x hx
      rw [mem_Pset] at hx ⊢
      exact ⟨lt_of_lt_of_le hx.1 hu1w1, hx.2⟩
    have hdisj : Disjoint (Pset B Qn w1 \ Pset B Qn u1) (Pset B Qn w2) := by
      rw [disjoint_left]
      intro x hx hx'
      rw [Finset.mem_sdiff, mem_Pset, mem_Pset] at hx
      rw [mem_Pset] at hx'
      have h3 : ¬x < u1 := fun hc => hx.2 ⟨hc, hx.1.2⟩
      omega
    have h1 : dsc ((ball θ r p (m + 1)).filter (fun x => x < L)) q
        ≤ (∑ a : ZMod q, |cv (Pset B Qn w1) q a - cv (Pset B Qn u1) q a|)
          + ∑ a : ZMod q, |cv (Pset B Qn w2) q a - cv (Pset B Qn 0) q a| := by
      rw [hset]
      unfold dsc
      rw [← sum_add_distrib]
      refine sum_le_sum (fun a _ => ?_)
      rw [cv_union hdisj, cv_sdiff hsub, Pset_zero, cv_empty, sub_zero]
      exact abs_add_le _ _
    have h2 := interval_le (q := q) B Qn u1 w1 hQ0 hBlt hcopQ hu1w1
    have h3 := interval_le (q := q) B Qn 0 w2 hQ0 hBlt hcopQ (Nat.zero_le _)
    have h4 : B.filter (fun y => y < 0 % Qn) = ∅ := by simp
    rw [h4, dsc_empty, add_zero] at h3
    have h5 := hpart (w1 % Qn)
    have h6 := hpart (u1 % Qn)
    have h7 := hpart (w2 % Qn)
    have h8 : (q : ℝ) / 2 * dsc B q ≤ (q : ℝ) / 2 * (Dm * v) :=
      mul_le_mul_of_nonneg_left hdscB (by positivity)
    have e : ((q : ℝ) + 3) * (Dm * v)
        = (q : ℝ) / 2 * (Dm * v) + (q : ℝ) / 2 * (Dm * v) + 3 * (Dm * v) := by ring
    linarith
  refine le_trans hfinal (le_of_eq ?_)
  field_simp

/-- the form with `q + 8` and the number of continuations -/
theorem prefix_step_ratio (θ : ℕ → ℝ) (r : ℝ) (p m : ℕ) (hp : 0 < p) (hr : r < 1 / 2)
    (hcop : Nat.Coprime p q) (hT : 1 < r * (T p (m + 1) : ℝ)) (hne : (ball θ r p m).Nonempty) :
    Dseg θ r p q (m + 1)
      ≤ (q + 8) / (2 * r * T p (m + 1) - 2) * Dseg θ r p q m := by
  have hTr : (0 : ℝ) < T p (m + 1) := by exact_mod_cast T_pos hp
  have hr0 : 0 < r := by
    by_contra hc
    push Not at hc
    have : r * (T p (m + 1) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hTr.le
    linarith
  have hcard := card_ball_succ_ge θ r p m hp hr hT
  have hv : (0 : ℝ) < (ball θ r p m).card := by exact_mod_cast hne.card_pos
  have hden : (0 : ℝ) < 2 * r * (T p (m + 1) : ℝ) - 2 := by nlinarith
  have hne' : (ball θ r p (m + 1)).Nonempty := by
    rw [← card_pos]
    have h1 : (0 : ℝ) < ((ball θ r p m).card : ℝ) * (2 * r * (T p (m + 1) : ℝ) - 1) :=
      mul_pos hv (by linarith)
    exact_mod_cast lt_of_lt_of_le h1 hcard
  have hK : (0 : ℝ) < (ball θ r p (m + 1)).card := by exact_mod_cast hne'.card_pos
  refine le_trans (prefix_step θ r p m hp hr0 hr hcop hne hne') ?_
  refine mul_le_mul_of_nonneg_right ?_ (Dseg_nonneg _ _ _ _ _)
  have h1 : ((ball θ r p m).card : ℝ) / (ball θ r p (m + 1)).card
      ≤ 1 / (2 * r * (T p (m + 1) : ℝ) - 2) := by
    rw [div_le_div_iff₀ hK hden, one_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hv.le) hcard
  have h2 := mul_le_mul (show (q : ℝ) + 3 ≤ q + 8 by linarith) h1 (div_nonneg hv.le hK.le)
    (by positivity)
  refine le_trans h2 (le_of_eq ?_)
  ring

/-- the first bound with the number of continuations written out -/
theorem prefix_step_count (θ : ℕ → ℝ) (r : ℝ) (p m : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hcop : Nat.Coprime p q) (hT : 1 < 2 * r * (T p (m + 1) : ℝ)) (hne : (ball θ r p m).Nonempty) :
    Dseg θ r p q (m + 1) ≤ (q + 3) / (2 * r * T p (m + 1) - 1) * Dseg θ r p q m := by
  set A := ball θ r p m with hA
  have hAlt : ∀ y ∈ A, y < Q p (m + 1) := ball_lt hp m
  set Sg := (A ×ˢ range (T p (m + 1))).filter (fun yt => yt.2 ∈ H θ r p (m + 1) yt.1) with hSg
  have hcardS : (ball θ r p (m + 1)).card = Sg.card := by
    have h1 : ball θ r p (m + 1) = Sg.image (fun yt => yt.1 + Q p (m + 1) * yt.2) := rfl
    rw [h1]
    exact card_image_of_injOn ((injOn_digit (Q_pos hp) A (range (T p (m + 1))) hAlt).mono
      (coe_subset.mpr (filter_subset _ _)))
  have hfib : ∀ y ∈ A, (Sg.filter (fun yt => yt.1 = y)) = ({y} ×ˢ H θ r p (m + 1) y) := by
    intro y hy
    ext ⟨a, t⟩
    simp only [hSg, mem_filter, mem_product, mem_singleton, mem_range]
    constructor
    · rintro ⟨⟨_, ht⟩, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨⟨⟨hy, mem_H_lt ht⟩, ht⟩, rfl⟩
  have hScard : Sg.card = ∑ y ∈ A, (H θ r p (m + 1) y).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
      (fun yt hyt => (mem_product.mp (filter_subset _ _ hyt)).1)]
    refine sum_congr rfl (fun y hy => ?_)
    rw [hfib y hy, card_product, card_singleton, one_mul]
  have hge : (A.card : ℝ) * (2 * r * (T p (m + 1) : ℝ) - 1) ≤ (ball θ r p (m + 1)).card := by
    rw [hcardS, hScard]
    push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun y _ => ?_)
    have := (abs_le.mp (last_block_card θ r p m y hp hr0 hr)).1
    linarith
  have hv : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hden : (0 : ℝ) < 2 * r * (T p (m + 1) : ℝ) - 1 := by linarith
  have hK : (0 : ℝ) < (ball θ r p (m + 1)).card := lt_of_lt_of_le (mul_pos hv hden) hge
  have hne' : (ball θ r p (m + 1)).Nonempty := by
    rw [← card_pos]
    exact_mod_cast hK
  refine le_trans (prefix_step θ r p m hp hr0 hr hcop hne hne') ?_
  refine mul_le_mul_of_nonneg_right ?_ (Dseg_nonneg _ _ _ _ _)
  rw [← hA, div_eq_mul_one_div ((q : ℝ) + 3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ hK hden, one_mul]
  exact hge

omit [NeZero q] in
lemma Dseg_one (θ : ℕ → ℝ) (r : ℝ) (p n : ℕ) : Dseg θ r p 1 n = 0 := by
  have h : ∀ F : Finset ℕ, dsc F 1 = 0 := by
    intro F
    have h1 : ∀ a : ZMod 1, cv F 1 a = 0 := by
      intro a
      unfold cv
      rw [filter_true_of_mem (fun x _ => Subsingleton.elim (α := ZMod 1) _ _)]
      simp
    unfold dsc
    exact sum_eq_zero (fun a _ => by rw [h1, abs_zero])
  have h2 : ((range (p ^ (n ^ 2) + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
      (fun L => dsc ((ball θ r p n).filter (fun x => x < L)) 1)) = 0 :=
    le_antisymm (sup'_le _ _ (fun L _ => (h _).le))
      (le_sup'_of_le _ (mem_range.mpr (Nat.succ_pos _) : 0 ∈ range (p ^ (n ^ 2) + 1)) (h _).ge)
  unfold Dseg
  rw [h2, zero_div]

/-- the product of the steps over the levels `(a, b]`, all long -/
lemma steps (θ : ℕ → ℝ) (r : ℝ) (p a b : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hcop : Nat.Coprime p q) (hne : ∀ n, (ball θ r p n).Nonempty) (K : ℝ) (hK : 0 ≤ K)
    (hKq : (q : ℝ) + 8 ≤ K) (hab : a ≤ b) (hlong : ∀ n, a < n → 2 ≤ r * (T p n : ℝ)) :
    Dseg θ r p q b * (p : ℝ) ^ (b ^ 2) ≤ (K / r) ^ (b - a) * (p : ℝ) ^ (a ^ 2) * Dseg θ r p q a := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, pow_zero, one_mul, mul_comm]
  | succ n hn ih =>
    have hT := hlong (n + 1) (by omega)
    have h1 := prefix_step_ratio θ r p n hp hr hcop (by linarith) (hne n)
    have hTr : (0 : ℝ) < T p (n + 1) := by exact_mod_cast T_pos hp
    have h2 : (q + 8) / (2 * r * (T p (n + 1) : ℝ) - 2) ≤ K / (r * T p (n + 1)) := by
      refine div_le_div₀ hK hKq (mul_pos hr0 hTr) ?_
      linarith
    have h3 := le_trans h1 (mul_le_mul_of_nonneg_right h2 (Dseg_nonneg _ _ _ _ _))
    have hQT : (p : ℝ) ^ ((n + 1) ^ 2) = (p : ℝ) ^ (n ^ 2) * (T p (n + 1)) := by
      have := Q_mul_T p n
      rw [Q_succ] at this
      exact_mod_cast this.symm
    have e1 : n + 1 - a = (n - a) + 1 := by omega
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hpr.le ((n + 1) ^ 2))
    have e2 : K / (r * T p (n + 1)) * Dseg θ r p q n * (p : ℝ) ^ ((n + 1) ^ 2)
        = K / r * (Dseg θ r p q n * (p : ℝ) ^ (n ^ 2)) := by
      rw [hQT]
      have : (T p (n + 1) : ℝ) ≠ 0 := hTr.ne'
      have : r ≠ 0 := hr0.ne'
      field_simp
    rw [e2] at h4
    refine le_trans h4 ?_
    have h5 := mul_le_mul_of_nonneg_left ih (div_nonneg hK hr0.le)
    refine le_trans h5 (le_of_eq ?_)
    rw [e1, pow_succ]
    ring

/-- **The rate** `exp (-c N^2)`. -/
theorem prefix_rate (θ : ℕ → ℝ) (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hne : ∀ n, (ball θ r p n).Nonempty) (α c : ℝ) (hα0 : 0 < α) (hα : α < 2)
    (hc : c < (1 - α / 2) ^ 2 * log p) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [NeZero q], Nat.Coprime p q → (q : ℝ) ≤ (p : ℝ) ^ (α * N) →
      Dseg θ r p q N ≤ exp (-c * (N : ℝ) ^ 2) := by
  have hp0 : 0 < p := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlogp : 0 < log p := log_pos hp1
  set G := (1 - α / 2) ^ 2 - c / log p with hG
  have hG0 : 0 < G := by
    rw [hG, sub_pos, div_lt_iff₀ hlogp]
    exact hc
  set η := min ((1 - α / 2) / 2) (√(G / 2)) with hη
  have hη0 : 0 < η := lt_min (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have hη1 : η ≤ (1 - α / 2) / 2 := min_le_left _ _
  have hη2 : η ^ 2 ≤ G / 2 := by
    have h1 := pow_le_pow_left₀ hη0.le (min_le_right ((1 - α / 2) / 2) (√(G / 2))) 2
    rwa [Real.sq_sqrt (by linarith)] at h1
  set β := α / 2 + η with hβ
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  have hβα : 0 < 1 + β - α := by linarith
  set κ := (1 - β) * (1 + β - α) with hκ
  have hκc : c < κ * log p := by
    have h1 : κ = (1 - α / 2) ^ 2 - η ^ 2 := by
      rw [hκ, hβ]
      ring
    have h2 : c / log p < κ := by
      rw [h1]
      linarith
    rwa [div_lt_iff₀ hlogp] at h2
  set gap := κ * log p - c with hgap
  have hgap0 : 0 < gap := by linarith
  set lin := log (5 / r) + (1 + β - α) * log p with hlin
  have h5r : 0 < log (5 / r) := by
    refine log_pos ?_
    rw [lt_div_iff₀ hr0]
    linarith
  have hlin0 : 0 < lin := add_pos h5r (mul_pos hβα hlogp)
  have hpow : Tendsto (fun N : ℕ => (p : ℝ) ^ (β * N)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => (β * log p) * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hβ0 hlogp)
    refine (tendsto_exp_atTop.comp h1).congr (fun N => ?_)
    rw [Function.comp, rpow_def_of_pos hpr]
    congr 1
    ring
  filter_upwards [hpow.eventually_ge_atTop (2 / r),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((lin + log 2) / gap),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (1 - β)),
    eventually_ge_atTop 1] with N h1 h2 h3 h4 q _ hcop hq
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast h4
  have hN0 : (0 : ℝ) < N := by linarith
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) with hq1 | hq2
  · subst hq1
    rw [Dseg_one]
    exact (exp_pos _).le
  set m := ⌈β * N⌉₊ with hm
  have hmlow : β * N ≤ m := Nat.le_ceil _
  have hmup : (m : ℝ) < β * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmN : m ≤ N := by
    refine Nat.ceil_le.mpr ?_
    nlinarith
  have hlong : ∀ n, m < n → 2 ≤ r * (T p n : ℝ) := by
    intro n hn
    have h5 : (p : ℝ) ^ (β * N) ≤ (T p n : ℝ) := by
      have h6 : p ^ n ≤ T p n := Nat.pow_le_pow_right hp0 (by omega)
      have h7 : (p : ℝ) ^ (β * N) ≤ (p : ℝ) ^ (n : ℝ) := by
        refine rpow_le_rpow_of_exponent_le hp1.le (le_trans hmlow ?_)
        exact_mod_cast hn.le
      rw [rpow_natCast] at h7
      exact le_trans h7 (by exact_mod_cast h6)
    have h8 := le_trans h1 h5
    rw [div_le_iff₀ hr0] at h8
    linarith
  have hq8 : (q : ℝ) + 8 ≤ 5 * q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  have hst := steps (q := q) θ r p m N hp0 hr0 hr hcop hne (5 * q) (by positivity) hq8 hmN hlong
  have hDm : Dseg θ r p q m ≤ 2 := Dseg_le_two (hne m)
  have hst2 : Dseg θ r p q N * (p : ℝ) ^ (N ^ 2) ≤ (5 * q / r) ^ (N - m) * (p : ℝ) ^ (m ^ 2) * 2 :=
    le_trans hst (mul_le_mul_of_nonneg_left hDm (mul_nonneg (pow_nonneg
      (div_nonneg (by positivity) hr0.le) _) (pow_nonneg hpr.le _)))
  set d : ℝ := ((N - m : ℕ) : ℝ) with hd
  have hdc : d = (N : ℝ) - m := by rw [hd, Nat.cast_sub hmN]
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hdN : d ≤ N := by
    rw [hdc]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hbase : 5 * (q : ℝ) / r ≤ exp (log (5 / r) + α * N * log p) := by
    have h9 : 5 * (q : ℝ) / r = 5 / r * q := by ring
    rw [h9, exp_add, exp_log (div_pos (by norm_num) hr0)]
    refine mul_le_mul_of_nonneg_left (le_trans hq (le_of_eq ?_)) (div_nonneg (by norm_num) hr0.le)
    rw [rpow_def_of_pos hpr]
    congr 1
    ring
  have hpn : ∀ n : ℕ, (p : ℝ) ^ n = exp ((n : ℝ) * log p) := fun n => by
    rw [exp_nat_mul, exp_log hpr]
  have h10 : Dseg θ r p q N ≤ exp (d * (log (5 / r) + α * N * log p)
      + ((m ^ 2 : ℕ) : ℝ) * log p + log 2 - ((N ^ 2 : ℕ) : ℝ) * log p) := by
    rw [exp_sub, exp_add, exp_add, exp_log two_pos, ← hpn, ← hpn, le_div_iff₀ (pow_pos hpr _), hd,
      exp_nat_mul]
    refine le_trans hst2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg hpr.le _)) zero_le_two)
    exact pow_le_pow_left₀ (div_nonneg (by positivity) hr0.le) hbase _
  refine le_trans h10 (exp_le_exp.mpr ?_)
  have h11 : κ * (N : ℝ) ^ 2 - (1 + β - α) * N ≤ d * ((N : ℝ) + m - α * N) := by
    have h12 : (1 - β) * N - 1 ≤ d := by
      rw [hdc]
      linarith
    have h13 : (1 + β - α) * N ≤ (N : ℝ) + m - α * N := by linarith
    have h14 : 0 ≤ (1 - β) * N - 1 := by
      rw [div_le_iff₀ (by linarith)] at h3
      linarith
    have h15 := mul_le_mul h12 h13 (mul_nonneg hβα.le hN0.le) hd0
    have e : ((1 - β) * N - 1) * ((1 + β - α) * N) = κ * (N : ℝ) ^ 2 - (1 + β - α) * N := by
      rw [hκ]
      ring
    linarith
  have h16 := mul_le_mul_of_nonneg_right h11 hlogp.le
  have h17 : d * log (5 / r) ≤ N * log (5 / r) := mul_le_mul_of_nonneg_right hdN h5r.le
  have h18 : lin * N + log 2 ≤ gap * (N : ℝ) ^ 2 := by
    rw [div_le_iff₀ hgap0] at h2
    have h19 := mul_le_mul_of_nonneg_right h2 hN0.le
    have h20 : log 2 ≤ log 2 * N := le_mul_of_one_le_right (log_nonneg one_le_two) hNr
    have e1 : (lin + log 2) * (N : ℝ) = lin * N + log 2 * N := by ring
    have e2 : (N : ℝ) * gap * N = gap * (N : ℝ) ^ 2 := by ring
    linarith
  have e3 : d * (log (5 / r) + α * N * log p) + ((m ^ 2 : ℕ) : ℝ) * log p + log 2
        - ((N ^ 2 : ℕ) : ℝ) * log p
      = d * log (5 / r) - d * ((N : ℝ) + m - α * N) * log p + log 2 := by
    push_cast
    rw [hdc]
    ring
  have e4 : (κ * (N : ℝ) ^ 2 - (1 + β - α) * N) * log p
      = κ * log p * (N : ℝ) ^ 2 - (1 + β - α) * log p * N := by ring
  have e5 : gap * (N : ℝ) ^ 2 = κ * log p * (N : ℝ) ^ 2 - c * (N : ℝ) ^ 2 := by
    rw [hgap]
    ring
  have e6 : lin * (N : ℝ) = N * log (5 / r) + (1 + β - α) * log p * N := by
    rw [hlin]
    ring
  have e7 : -c * (N : ℝ) ^ 2 = -(c * (N : ℝ) ^ 2) := by ring
  rw [e3]
  linarith

/-- **Near the size of the last block.** -/
theorem prefix_critical (θ : ℕ → ℝ) (r : ℝ) (p J N k : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r)
    (hr : r < 1 / 2) (hcop : Nat.Coprime p q) (hne : ∀ n, (ball θ r p n).Nonempty)
    (hJ : 2 ≤ r * (p : ℝ) ^ (2 * J + 1)) (hJN : J < N) (hk : k ≤ N - J) :
    Dseg θ r p q N
      ≤ 2 * (p : ℝ) ^ (-((k : ℝ) * (2 * N - logb p ((q + 8) / r) - k))) := by
  have hp0 : 0 < p := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlong : ∀ n, N - k < n → 2 ≤ r * (T p n : ℝ) := by
    intro n hn
    refine le_trans hJ (mul_le_mul_of_nonneg_left ?_ hr0.le)
    have : p ^ (2 * J + 1) ≤ T p n := Nat.pow_le_pow_right hp0 (by omega)
    exact_mod_cast this
  have hst := steps (q := q) θ r p (N - k) N hp0 hr0 hr hcop hne (q + 8) (by positivity) le_rfl
    (by omega) hlong
  have hD : Dseg θ r p q (N - k) ≤ 2 := Dseg_le_two (hne _)
  have hkN : k ≤ N := by omega
  rw [Nat.sub_sub_self hkN] at hst
  have hpos : (0 : ℝ) < (q + 8) / r := div_pos (by positivity) hr0
  set X : ℝ := (q + 8) / r with hX
  have hst2 : Dseg θ r p q N * (p : ℝ) ^ (N ^ 2) ≤ X ^ k * (p : ℝ) ^ ((N - k) ^ 2) * 2 :=
    le_trans hst (mul_le_mul_of_nonneg_left hD (mul_nonneg (pow_nonneg hpos.le _)
      (pow_nonneg hpr.le _)))
  have hXk : X ^ k = (p : ℝ) ^ ((k : ℝ) * logb p X) := by
    rw [mul_comm, rpow_mul hpr.le, rpow_logb hpr hp1.ne' hpos, rpow_natCast]
  have hsq : (((N - k) ^ 2 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 2 * N * k + (k : ℝ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_sub hkN]
    ring
  have hN2 : (((N ^ 2 : ℕ)) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
  rw [← le_div_iff₀ (pow_pos hpr _)] at hst2
  refine le_trans hst2 (le_of_eq ?_)
  rw [hXk, ← rpow_natCast (p : ℝ) ((N - k) ^ 2), ← rpow_natCast (p : ℝ) (N ^ 2), hsq, hN2,
    ← rpow_add hpr, mul_div_right_comm, ← rpow_sub hpr, mul_comm]
  congr 2
  ring

/-- the consequence with `k = ⌊H/2⌋` -/
theorem prefix_critical_sq (θ : ℕ → ℝ) (r : ℝ) (p J N : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r)
    (hr : r < 1 / 2) (hcop : Nat.Coprime p q) (hne : ∀ n, (ball θ r p n).Nonempty)
    (hJ : 2 ≤ r * (p : ℝ) ^ (2 * J + 1)) (hJN : J < N)
    (hH : 2 ≤ 2 * (N : ℝ) - logb p ((q + 8) / r))
    (hk : ⌊(2 * (N : ℝ) - logb p ((q + 8) / r)) / 2⌋₊ ≤ N - J) :
    Dseg θ r p q N
      ≤ 2 * (p : ℝ) ^ (1 - (2 * (N : ℝ) - logb p ((q + 8) / r)) ^ 2 / 4) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  set Hh := 2 * (N : ℝ) - logb p ((q + 8) / r) with hHh
  set k := ⌊Hh / 2⌋₊ with hkdef
  have h1 := prefix_critical (q := q) θ r p J N k hp hr0 hr hcop hne hJ hJN hk
  rw [← hHh] at h1
  refine le_trans h1 (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hp1 ?_) zero_le_two)
  have h2 : (k : ℝ) ≤ Hh / 2 := Nat.floor_le (by linarith)
  have h3 : Hh / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h4 : (Hh / 2 - k) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  have e : (k : ℝ) * (Hh - k) = Hh ^ 2 / 4 - (Hh / 2 - k) ^ 2 := by ring
  linarith

/-- an interval of the ball costs at most twice the worst initial segment -/
theorem dsc_interval_le (θ : ℕ → ℝ) (r : ℝ) (p n u w : ℕ) (hp : 0 < p)
    (hne : (ball θ r p n).Nonempty) (huw : u ≤ w) :
    dsc ((ball θ r p n).filter (fun x => u ≤ x ∧ x < w)) q
      ≤ 2 * (ball θ r p n).card * Dseg θ r p q n := by
  set A := ball θ r p n with hA
  have hsplit : A.filter (fun x => u ≤ x ∧ x < w)
      = A.filter (fun x => x < w) \ A.filter (fun x => x < u) := by
    ext x
    rw [Finset.mem_sdiff, mem_filter, mem_filter, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, fun h => by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, Nat.le_of_not_lt (fun h => h3 ⟨h1, h⟩), h2⟩
  have hsub : A.filter (fun x => x < u) ⊆ A.filter (fun x => x < w) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 huw⟩
  have h1 : dsc (A.filter (fun x => u ≤ x ∧ x < w)) q
      ≤ dsc (A.filter (fun x => x < w)) q + dsc (A.filter (fun x => x < u)) q := by
    rw [hsplit]
    unfold dsc
    rw [← sum_add_distrib]
    refine sum_le_sum (fun a _ => ?_)
    rw [cv_sdiff hsub]
    exact abs_sub _ _
  have h2 := dsc_le_Dseg (q := q) (θ := θ) (r := r) (p := p) (n := n) hp hne w
  have h3 := dsc_le_Dseg (q := q) (θ := θ) (r := r) (p := p) (n := n) hp hne u
  rw [← hA] at h2 h3
  have e : 2 * (A.card : ℝ) * Dseg θ r p q n
      = Dseg θ r p q n * A.card + Dseg θ r p q n * A.card := by ring
  linarith

end ThreePrimesPrefixM61
