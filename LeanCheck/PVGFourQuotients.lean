import LeanCheck.PVGFourSplitting

/-!
# PVGfour: sequences with dense quotients, and geometric sequences

* `targets_of_quotients`: if `s, t → ∞` are positive and the quotients `t m / s n` are dense in
  an interval, then for all targets `h k` and tolerances `ε k > 0` there is one `r > 0` with
  `|t m - r * s n - h k| ≤ ε k` for arbitrarily large `n`, `m`.
* `cover_of_quotients`: then some `r > 0` has every real number within `1` of a `t m - r * s n`.
* `geometric_cover`: this holds for `s n = p ^ n`, `t m = q ^ m` when `log p / log q` is
  irrational.
* `geometric_splits`: for such `p`, `q` every ultrafilter on `ℝ` that tends to `0` in the Bohr
  compactification splits into two such ultrafilters, one built from the powers of `p` and one
  from the powers of `q`. Bogolyubov's theorem is **assumed** (see `PVGFourSplitting`).

The statements on ideals and pseudotopologies are not formalized.
-/

namespace PVGFour

open Filter Topology

/-- Removing finitely many indices keeps the quotients dense. -/
lemma quotients_beyond {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (hs0 : ∀ n, 0 < s n) {u v : ℝ} (hu : 0 < u)
    (hd : ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ n m : ℕ, t m / s n ∈ Set.Ioo c d)
    (N : ℕ) (c d : ℝ) (huc : u ≤ c) (hcd : c < d) (hdv : d ≤ v) :
    ∃ n m : ℕ, N < n ∧ N < m ∧ t m / s n ∈ Set.Ioo c d := by
  have hc0 : 0 < c := lt_of_lt_of_le hu huc
  -- the quotients in `[c, d]` with a small index form a finite set
  set F : Set ℝ := {x | x ∈ Set.Icc c d ∧ ∃ n m : ℕ, (n ≤ N ∨ m ≤ N) ∧ x = t m / s n} with hF
  have hfin : F.Finite := by
    have h1 : ∀ n : ℕ, Set.Finite {m : ℕ | t m / s n ≤ d} := by
      intro n
      have : ∀ᶠ m in atTop, d * s n < t m := ht.eventually_gt_atTop _
      obtain ⟨M, hM⟩ := eventually_atTop.1 this
      refine (Set.finite_lt_nat M).subset fun m hm => ?_
      by_contra h
      have h2 := hM m (not_lt.1 h)
      have h3 : t m ≤ d * s n := (div_le_iff₀ (hs0 n)).1 hm
      linarith
    have h2 : ∀ m : ℕ, Set.Finite {n : ℕ | c ≤ t m / s n} := by
      intro m
      have : ∀ᶠ n in atTop, t m / c < s n := hs.eventually_gt_atTop _
      obtain ⟨M, hM⟩ := eventually_atTop.1 this
      refine (Set.finite_lt_nat M).subset fun n hn => ?_
      by_contra h
      have h3 := hM n (not_lt.1 h)
      have h4 : c * s n ≤ t m := (le_div_iff₀ (hs0 n)).1 hn
      have h5 : t m < s n * c := (div_lt_iff₀ hc0).1 h3
      linarith
    have hA : (⋃ n ∈ Set.Iic N, (fun m => t m / s n) '' {m : ℕ | t m / s n ≤ d}).Finite :=
      (Set.finite_Iic N).biUnion fun n _ => (h1 n).image _
    have hB : (⋃ m ∈ Set.Iic N, (fun n => t m / s n) '' {n : ℕ | c ≤ t m / s n}).Finite :=
      (Set.finite_Iic N).biUnion fun m _ => (h2 m).image _
    refine (hA.union hB).subset ?_
    rintro x ⟨hx, n, m, h | h, rfl⟩
    · exact Or.inl (Set.mem_biUnion (Set.mem_Iic.2 h) ⟨m, hx.2, rfl⟩)
    · exact Or.inr (Set.mem_biUnion (Set.mem_Iic.2 h) ⟨n, hx.1, rfl⟩)
  -- a subinterval that avoids this set
  have hne : (Set.Ioo c d \ F).Nonempty := ((Set.Ioo_infinite hcd).sdiff hfin).nonempty
  obtain ⟨y, hy, hyF⟩ := hne
  have hopen : IsOpen (Set.Ioo c d \ F) := isOpen_Ioo.sdiff hfin.isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen y ⟨hy, hyF⟩
  rw [Real.ball_eq_Ioo] at hball
  have hlo : c ≤ y - δ / 2 := le_of_lt (hball ⟨by linarith, by linarith⟩).1.1
  have hhi : y + δ / 2 ≤ d := le_of_lt (hball ⟨by linarith, by linarith⟩).1.2
  obtain ⟨n, m, h⟩ := hd (y - δ / 2) (y + δ / 2) (le_trans huc hlo) (by linarith)
    (le_trans hhi hdv)
  have hin : t m / s n ∈ Set.Ioo c d \ F :=
    hball ⟨by linarith [h.1], by linarith [h.2]⟩
  have hbig : ¬ (n ≤ N ∨ m ≤ N) := fun hsmall =>
    hin.2 ⟨⟨hin.1.1.le, hin.1.2.le⟩, n, m, hsmall, rfl⟩
  push Not at hbig
  exact ⟨n, m, hbig.1, hbig.2, hin.1⟩

/-- Nested intervals with prescribed targets, for two sequences with dense quotients. -/
theorem targets_of_quotients {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto t atTop atTop) (hs0 : ∀ n, 0 < s n) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hd : ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ n m : ℕ, t m / s n ∈ Set.Ioo c d)
    (h ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, ∃ n m : ℕ, k < n ∧ k < m ∧ |t m - r * s n - h k| ≤ ε k := by
  classical
  let Good : ℝ × ℝ → Prop := fun I => u ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ v
  have step : ∀ (k : ℕ) (I : {I : ℝ × ℝ // Good I}),
      ∃ (J : {J : ℝ × ℝ // Good J}) (n m : ℕ), k < n ∧ k < m ∧
        I.1.1 ≤ J.1.1 ∧ J.1.2 ≤ I.1.2 ∧
        ∀ r : ℝ, J.1.1 ≤ r → r ≤ J.1.2 → |t m - r * s n - h k| ≤ ε k := by
    intro k I
    obtain ⟨h1, h2, h3⟩ := I.2
    set c := I.1.1 with hc
    set d := I.1.2 with hdd
    set δ : ℝ := (d - c) / 4 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hs.eventually_gt_atTop (|h k| / δ))
    obtain ⟨n, m, hn, hm, hx⟩ := quotients_beyond hs ht hs0 hu hd (max k n1) (c + δ) (d - δ)
      (by linarith) (by rw [hδ] at *; linarith) (by linarith)
    have hkn : k < n := lt_of_le_of_lt (le_max_left _ _) hn
    have hkm : k < m := lt_of_le_of_lt (le_max_left _ _) hm
    have hn1n : n1 ≤ n := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)
    have hsn : 0 < s n := hs0 n
    set x : ℝ := t m / s n with hxdef
    have htx : t m = x * s n := by rw [hxdef, div_mul_cancel₀ _ hsn.ne']
    set z : ℝ := h k / s n with hz
    have hzδ : |z| < δ := by
      rw [hz, abs_div, abs_of_pos hsn, div_lt_iff₀ hsn]
      have h4 := hn1 n hn1n
      rw [div_lt_iff₀ hδ0] at h4
      linarith
    set y : ℝ := x - z with hy
    have hx1 : c + δ < x := hx.1
    have hx2 : x < d - δ := hx.2
    have hz1 := neg_abs_le z
    have hz2 := le_abs_self z
    have hylo : c < y := by rw [hy]; linarith
    have hyhi : y < d := by rw [hy]; linarith
    set τ : ℝ := ε k / s n with hτ
    have hτ0 : 0 < τ := div_pos (hε k) hsn
    have hGood : Good (max c (y - τ), min d (y + τ)) := by
      refine ⟨le_trans h1 (le_max_left _ _), ?_, le_trans (min_le_left _ _) h3⟩
      exact lt_trans (max_lt hylo (by linarith)) (lt_min hyhi (by linarith))
    refine ⟨⟨_, hGood⟩, n, m, hkn, hkm, le_max_left _ _, min_le_left _ _, ?_⟩
    intro r hr1 hr2
    have h5 : y - τ ≤ r := le_trans (le_max_right _ _) hr1
    have h6 : r ≤ y + τ := le_trans hr2 (min_le_right _ _)
    have h7 : |y - r| ≤ τ := abs_le.2 ⟨by linarith, by linarith⟩
    have hfac : t m - r * s n - h k = (y - r) * s n := by
      have hhk : h k = z * s n := by rw [hz, div_mul_cancel₀ _ hsn.ne']
      rw [htx, hhk, hy]; ring
    rw [hfac, abs_mul, abs_of_pos hsn]
    have h8 : τ * s n = ε k := by rw [hτ, div_mul_cancel₀ _ hsn.ne']
    exact h8 ▸ mul_le_mul_of_nonneg_right h7 hsn.le
  choose next nf mf hnf hmf hlo hhi hfit using step
  have h0 : Good (u, v) := ⟨le_rfl, huv, le_rfl⟩
  let I : ℕ → {I : ℝ × ℝ // Good I} := fun k => Nat.rec ⟨(u, v), h0⟩ (fun k J => next k J) k
  have hIs : ∀ k, I (k + 1) = next k (I k) := fun k => rfl
  have hmono : Monotone fun k => (I k).1.1 :=
    monotone_nat_of_le_succ fun k => by
      show (I k).1.1 ≤ (I (k + 1)).1.1
      rw [hIs]; exact hlo k (I k)
  have hanti : Antitone fun k => (I k).1.2 :=
    antitone_nat_of_succ_le fun k => by
      show (I (k + 1)).1.2 ≤ (I k).1.2
      rw [hIs]; exact hhi k (I k)
  have hcross : ∀ i j, (I i).1.1 ≤ (I j).1.2 := fun i j => by
    have h1 : (I i).1.1 ≤ (I (max i j)).1.1 := hmono (le_max_left _ _)
    have h2 : (I (max i j)).1.2 ≤ (I j).1.2 := hanti (le_max_right _ _)
    exact le_trans h1 (le_trans (le_of_lt (I (max i j)).2.2.1) h2)
  have hbdd : BddAbove (Set.range fun k => (I k).1.1) :=
    ⟨(I 0).1.2, by rintro x ⟨i, rfl⟩; exact hcross i 0⟩
  set r : ℝ := ⨆ k, (I k).1.1 with hr
  have hrlo : ∀ k, (I k).1.1 ≤ r := fun k => le_ciSup hbdd k
  have hrhi : ∀ k, r ≤ (I k).1.2 := fun k => ciSup_le fun i => hcross i k
  have hr0 : 0 < r := lt_of_lt_of_le hu (hrlo 0)
  refine ⟨r, hr0, fun K => ?_⟩
  refine ⟨nf K (I K), mf K (I K), hnf K (I K), hmf K (I K), ?_⟩
  refine hfit K (I K) r ?_ ?_
  · have := hrlo (K + 1); rwa [hIs] at this
  · have := hrhi (K + 1); rwa [hIs] at this

/-- Every real number is within `1` of some `t m - r * s n`. -/
theorem cover_of_quotients {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto t atTop atTop) (hs0 : ∀ n, 0 < s n) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hd : ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ n m : ℕ, t m / s n ∈ Set.Ioo c d) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, ∃ n m : ℕ, |x - (t m - r * s n)| ≤ 1 := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  obtain ⟨r, hr, H⟩ := targets_of_quotients hs ht hs0 hu huv hd (fun k => (f k : ℝ))
    (fun _ => 1 / 2) (fun _ => by norm_num)
  refine ⟨r, hr, fun x => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show x - 1 / 2 < x + 1 / 2 by linarith)
  obtain ⟨k, hk⟩ := hf y
  obtain ⟨n, m, _, _, h⟩ := H k
  rw [hk] at h
  refine ⟨n, m, ?_⟩
  have h1 := abs_le.1 h
  exact abs_le.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩

/-- For irrational `θ` the numbers `m - n θ` with `n m : ℕ` meet every interval. -/
lemma dense_nat_combination {θ : ℝ} (hθ : Irrational θ) (hθ0 : 0 < θ) (c d : ℝ) (hcd : c < d) :
    ∃ n m : ℕ, (m : ℝ) - n * θ ∈ Set.Ioo c d := by
  -- a small nonzero combination `a θ - b` with `a > 0`
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (d - c))
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by have := sub_pos.2 hcd; positivity) hN
    exact_mod_cast this
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le θ hN0
  set δ : ℝ := (j : ℝ) - k * θ with hδ
  have hkpos : 0 < k := hk0
  have hδsmall : |δ| < d - c := by
    have h1 : |δ| ≤ 1 / (N + 1 : ℝ) := by
      rw [hδ, abs_sub_comm]
      exact hjk
    have h2 : 1 / (N + 1 : ℝ) < d - c := by
      have h3 : 0 < d - c := sub_pos.2 hcd
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)]
      rw [div_lt_iff₀ h3] at hN
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hδ0 : δ ≠ 0 := by
    intro h0
    have h1 : (k : ℝ) * θ = (j : ℝ) := by rw [hδ] at h0; linarith
    exact (hθ.intCast_mul hkpos.ne').ne_int j h1
  -- `k` is a natural number, and `j ≥ 0` after shifting
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hkpos.le⟩
  have hj0 : 0 ≤ j := by
    by_contra hj
    have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have h1 : |δ| ≤ 1 / (N + 1 : ℝ) := by rw [hδ, abs_sub_comm]; exact hjk
    have h2 : 1 / (N + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN0
      linarith
    have h3 : δ ≤ -1 := by
      have : (0 : ℝ) ≤ k * θ := mul_nonneg (by exact_mod_cast hkpos.le) hθ0.le
      rw [hδ]; linarith
    have h4 : (1 : ℝ) ≤ |δ| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg hj0⟩
  have haR : (a : ℝ) = (k : ℝ) := by exact_mod_cast ha
  have hbR : (b : ℝ) = (j : ℝ) := by exact_mod_cast hb
  have hδab : δ = (b : ℝ) - a * θ := by rw [hδ, haR, hbR]
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · -- steps downwards: start above `d` with a large `m`
    obtain ⟨M, hM⟩ := exists_nat_gt d
    set x0 : ℝ := (M : ℝ) with hx0
    set i : ℕ := ⌊(x0 - d) / (-δ)⌋₊ + 1 with hi
    have hnδ : 0 < -δ := by linarith
    have h1 : (i : ℝ) - 1 ≤ (x0 - d) / (-δ) := by
      have := Nat.floor_le (a := (x0 - d) / (-δ))
        (div_nonneg (by linarith) hnδ.le)
      rw [hi]; push_cast; linarith
    have h2 : (x0 - d) / (-δ) < (i : ℝ) := by
      have := Nat.lt_floor_add_one ((x0 - d) / (-δ))
      rw [hi]; push_cast; linarith
    rw [le_div_iff₀ hnδ] at h1
    rw [div_lt_iff₀ hnδ] at h2
    have habs : -δ < d - c := by rwa [abs_of_neg hneg] at hδsmall
    refine ⟨i * a, M + i * b, ?_⟩
    have hval : ((M + i * b : ℕ) : ℝ) - (i * a : ℕ) * θ = x0 + i * δ := by
      rw [hδab, hx0]; push_cast; ring
    rw [hval]
    constructor <;> nlinarith
  · -- steps upwards: start below `c` with a large `n`
    obtain ⟨L, hL⟩ := exists_nat_gt (-c / θ)
    have hLθ : -c < L * θ := by rwa [div_lt_iff₀ hθ0] at hL
    set x0 : ℝ := -((L : ℝ) * θ) with hx0
    have hx0c : x0 < c := by rw [hx0]; linarith
    set i : ℕ := ⌊(c - x0) / δ⌋₊ + 1 with hi
    have h1 : (i : ℝ) - 1 ≤ (c - x0) / δ := by
      have := Nat.floor_le (a := (c - x0) / δ) (div_nonneg (by linarith) hpos.le)
      rw [hi]; push_cast; linarith
    have h2 : (c - x0) / δ < (i : ℝ) := by
      have := Nat.lt_floor_add_one ((c - x0) / δ)
      rw [hi]; push_cast; linarith
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h2
    have habs : δ < d - c := by rwa [abs_of_pos hpos] at hδsmall
    refine ⟨L + i * a, i * b, ?_⟩
    have hval : ((i * b : ℕ) : ℝ) - (L + i * a : ℕ) * θ = x0 + i * δ := by
      rw [hδab, hx0]; push_cast; ring
    rw [hval]
    constructor <;> nlinarith

/-- Two geometric sequences with irrational quotient of logarithms cover the line. -/
theorem geometric_cover {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hθ : Irrational (Real.log p / Real.log q)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, ∃ n m : ℕ, |x - (q ^ m - r * p ^ n)| ≤ 1 := by
  have hq0 : 0 < q := lt_trans one_pos hq
  have hp0 : 0 < p := lt_trans one_pos hp
  have hLq : 0 < Real.log q := Real.log_pos hq
  have hLp : 0 < Real.log p := Real.log_pos hp
  set θ : ℝ := Real.log p / Real.log q with hθdef
  have hθ0 : 0 < θ := div_pos hLp hLq
  have hpθ : p = q ^ θ := by
    rw [Real.rpow_def_of_pos hq0, hθdef, mul_div_cancel₀ _ hLq.ne', Real.exp_log hp0]
  refine cover_of_quotients (s := fun n => p ^ n) (t := fun m => q ^ m) (u := 1) (v := 2)
    (tendsto_pow_atTop_atTop_of_one_lt hp) (tendsto_pow_atTop_atTop_of_one_lt hq)
    (fun n => pow_pos hp0 n) one_pos one_lt_two ?_
  intro c d hc hcd _
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
  have hlog : Real.logb q c < Real.logb q d := Real.logb_lt_logb hq hc0 hcd
  obtain ⟨n, m, h1, h2⟩ := dense_nat_combination hθ hθ0 _ _ hlog
  refine ⟨n, m, ?_⟩
  have hquot : q ^ m / p ^ n = q ^ ((m : ℝ) - n * θ) := by
    rw [Real.rpow_sub hq0, Real.rpow_natCast, mul_comm, Real.rpow_mul hq0.le, ← hpθ,
      Real.rpow_natCast]
  show q ^ m / p ^ n ∈ Set.Ioo c d
  rw [hquot]
  have hd0 : 0 < d := lt_trans hc0 hcd
  constructor
  · have := (Real.rpow_lt_rpow_left_iff hq).2 h1
    rwa [Real.rpow_logb hq0 hq.ne' hc0] at this
  · have := (Real.rpow_lt_rpow_left_iff hq).2 h2
    rwa [Real.rpow_logb hq0 hq.ne' hd0] at this

/-- Splitting of Bohr-null ultrafilters for two geometric sequences (Bogolyubov assumed). -/
theorem geometric_splits (hB : Bogolyubov) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hθ : Irrational (Real.log p / Real.log q)) :
    ∃ r : ℝ, 0 < r ∧ ∀ U : Ultrafilter ℝ, Tendsto e U (𝓝 0) →
      ∃ P Q : Ultrafilter ℝ, Tendsto e P (𝓝 0) ∧ Tendsto e Q (𝓝 0) ∧
        (let A : Set ℝ := {a | ∃ n : ℕ, ∃ ρ : ℝ, |ρ| ≤ 1 ∧ a = ρ - r * p ^ n}
         let B : Set ℝ := Set.range fun m : ℕ => q ^ m
         {x | ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, ∃ ρ : ℝ, |ρ| ≤ 1 ∧
             x = a₁ + a₂ - a₃ - a₄ + ρ} ∈ P ∧
         {y | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, ∃ b₄ ∈ B, y = b₁ + b₂ - b₃ - b₄} ∈ Q) ∧
        ∀ S ∈ P, ∀ T ∈ Q, {x | ∃ s ∈ S, ∃ h ∈ T, x = s + h} ∈ U := by
  obtain ⟨r, hr, H⟩ := geometric_cover hp hq hθ
  refine ⟨r, hr, fun U hU => ?_⟩
  have hAB : ∀ m : ℤ, ∃ a ∈ {a : ℝ | ∃ n : ℕ, ∃ ρ : ℝ, |ρ| ≤ 1 ∧ a = ρ - r * p ^ n},
      ∃ b ∈ Set.range (fun m : ℕ => q ^ m), a + b = (m : ℝ) := by
    intro j
    obtain ⟨n, m, h⟩ := H (j : ℝ)
    refine ⟨(j : ℝ) - q ^ m, ⟨n, (j : ℝ) - (q ^ m - r * p ^ n), h, by ring⟩,
      q ^ m, ⟨m, rfl⟩, by ring⟩
  obtain ⟨P, Q, hP, hQ, hA, hBm, hsum⟩ := splits hB _ _ hAB U hU
  exact ⟨P, Q, hP, hQ, ⟨hA, hBm⟩, hsum⟩

end PVGFour

#print axioms PVGFour.targets_of_quotients
#print axioms PVGFour.geometric_cover
#print axioms PVGFour.geometric_splits
