import LeanCheck.ThreePrimesLimitsM58
import LeanCheck.ThreePrimesShortM68

/-!
# ThreePrimesRefineM69: sharper forms of the short-interval statements

* `mixed_digit`: a top block which has both admissible and inadmissible lower parts has one of two
  digits.
* `convex_classes4`: the finite inequality of `ThreePrimesShortM68` with `4 ^ (N - n)`.
* `interval_four`: the interval inequality with `4 (1 + Δ) / k`.
* `endpoint_family`: for `log_p q ≤ a N^2 / (log N - α log log N)`, `a = log (1/ρ)`, the relative
  error of every class is `O((log N)^(α - 1))`.
* `short_of_endpoint`: the same on sets with at least `p ^ (κ N^2)` elements, with `a κ`.
* `short_upper`: an upper bound `e^(η N)` on such sets for `log_p q ≤ c N^2`.
* `initial_ball`, `short_limit`: the ball of depth `n` is an initial segment of the ball of depth
  `N`, and hence there are biased moduli up to `p ^ ((κ/2 + δ) N^2)` on such sets.
No `sorry`, no new axiom.
-/

namespace ThreePrimesRefineM69

open Finset Real Filter Topology ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55
  ThreePrimesSegmentsM56 ThreePrimesLimitsM58 ThreePrimesHolderM65 ThreePrimesPointwiseM66
  ThreePrimesIntervalsM67 ThreePrimesShortM68
open scoped Classical

/-! ### Two exceptional digits -/

lemma mixed_digit (θ : ℕ → ℝ) (r : ℝ) (p j t y1 y2 : ℕ) (hp : 0 < p) (ht : t < T p j)
    (h1 : y1 < Q p j) (h2 : y2 < Q p j) (a1 : adm θ r p j t y1) (a2 : ¬ adm θ r p j t y2) :
    (t : ℤ) = ⌊(T p j : ℝ) * (θ j + r)⌋ % (T p j : ℤ)
      ∨ (t : ℤ) = ⌊(T p j : ℝ) * (θ j - r)⌋ % (T p j : ℤ) := by
  have hTr : (0 : ℝ) < T p j := by exact_mod_cast T_pos hp
  have hQr : (0 : ℝ) < Q p j := by exact_mod_cast Q_pos hp
  set u : ℕ → ℝ := fun y => ((t : ℝ) + (y : ℝ) / Q p j) / T p j with hu
  have hcell : ∀ y, y < Q p j → (t : ℝ) ≤ T p j * u y ∧ T p j * u y < t + 1 := by
    intro y hy
    have e1 : (T p j : ℝ) * u y = t + (y : ℝ) / Q p j := by
      rw [hu]
      field_simp
    have h3 : (y : ℝ) / Q p j < 1 := by
      rw [div_lt_one hQr]
      exact_mod_cast hy
    have h4 : (0 : ℝ) ≤ (y : ℝ) / Q p j := by positivity
    rw [e1]
    constructor <;> linarith
  unfold adm at a1 a2
  change nd (u y1 - θ j) < r at a1
  change ¬ nd (u y2 - θ j) < r at a2
  rw [nd_lt_iff] at a1 a2
  obtain ⟨l, hl⟩ := a1
  push Not at a2
  have h3 := a2 l
  rw [abs_lt] at hl
  -- a point `θ + l ± r` lies between the two sample points
  have key : ∀ s : ℝ, min (u y1) (u y2) ≤ θ j + l + s → θ j + l + s ≤ max (u y1) (u y2) →
      θ j + l + s ≠ max (u y1) (u y2) ∨ max (u y1) (u y2) = u y1 ∨ max (u y1) (u y2) = u y2 →
      (t : ℤ) = ⌊(T p j : ℝ) * (θ j + s)⌋ % (T p j : ℤ) := by
    intro s hlo hhi _
    have c1 := hcell y1 h1
    have c2 := hcell y2 h2
    have h5 : (t : ℝ) ≤ T p j * (θ j + l + s) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo hTr.le)
      rcases le_total (u y1) (u y2) with h | h
      · rw [min_eq_left h]
        exact c1.1
      · rw [min_eq_right h]
        exact c2.1
    have h6 : T p j * (θ j + l + s) < t + 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi hTr.le) ?_
      rcases le_total (u y1) (u y2) with h | h
      · rw [max_eq_right h]
        exact c2.2
      · rw [max_eq_left h]
        exact c1.2
    have h7 : ⌊(T p j : ℝ) * (θ j + l + s)⌋ = (t : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨h5, h6⟩
    have h8 : (T p j : ℝ) * (θ j + l + s)
        = T p j * (θ j + s) + (((T p j : ℤ) * l : ℤ) : ℝ) := by
      push_cast
      ring
    rw [h8, Int.floor_add_intCast] at h7
    have h9 : ⌊(T p j : ℝ) * (θ j + s)⌋ = (t : ℤ) + (T p j : ℤ) * (-l) := by
      rw [mul_neg]
      omega
    rw [h9, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg t)
      (by exact_mod_cast ht)]
  rcases le_total (u y1) (u y2) with h | h
  · left
    have h4 : r ≤ u y2 - θ j - l := by
      rcases le_abs.mp h3 with h5 | h5
      · exact h5
      · linarith [hl.1]
    refine key r ?_ ?_ ?_
    · rw [min_eq_left h]
      linarith [hl.2]
    · rw [max_eq_right h]
      linarith
    · exact Or.inr (Or.inr (max_eq_right h))
  · right
    have h4 : u y2 - θ j - l ≤ -r := by
      rcases le_abs.mp h3 with h5 | h5
      · linarith [hl.2]
      · linarith
    have e1 : θ j - r = θ j + (-r) := by ring
    rw [e1]
    refine key (-r) ?_ ?_ ?_
    · rw [min_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith [hl.1]
    · exact Or.inr (Or.inl (max_eq_left h))

/-! ### The inequality with `4` -/

theorem convex_classes4 (θ : ℕ → ℝ) (r : ℝ) (p n N q : ℕ) [NeZero q] (hp : 0 < p) (Δ : ℝ)
    (hΔ0 : 0 ≤ Δ)
    (hhalf : ∀ m, n ≤ m → m < N → r + 1 / (T p (m + 1) : ℝ) < 1 / 2)
    (hne : ∀ m, n ≤ m → m < N → (ball θ r p m).Nonempty)
    (hΔ : ∀ m, n ≤ m → m < N → ∀ w : ZMod q,
      |(q : ℝ) * cls (ball θ r p m) q w / (ball θ r p m).card - 1| ≤ Δ)
    (hbase : ∀ w : ZMod q, (q : ℝ) * cls (ball θ r p n) q w ≤ (1 + Δ) * (ball θ r p n).card)
    (d : ℕ) (hd : n + d ≤ N) (C : Set ℕ) (hC : C.OrdConnected) (z : ZMod q) :
    |(q : ℝ) * cls (sec θ r p (n + d) C) q z - (sec θ r p (n + d) C).card|
      ≤ Δ * (sec θ r p (n + d) C).card + (1 + Δ) * (4 : ℝ) ^ d * (ball θ r p n).card := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set a : ℝ := ((ball θ r p n).card : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  induction d generalizing C z with
  | zero =>
    rw [Nat.add_zero, pow_zero, mul_one]
    set S := sec θ r p n C with hS
    have hsub : S ⊆ ball θ r p n := filter_subset _ _
    have h1 : (cls S q z : ℝ) ≤ cls (ball θ r p n) q z := by exact_mod_cast cls_mono hsub q z
    have h2 : (S.card : ℝ) ≤ a := by
      rw [ha]
      exact_mod_cast card_le_card hsub
    have h3 : (q : ℝ) * cls S q z ≤ (1 + Δ) * a :=
      le_trans (mul_le_mul_of_nonneg_left h1 hq.le) (hbase z)
    have h4 : 0 ≤ (q : ℝ) * cls S q z := mul_nonneg hq.le (Nat.cast_nonneg _)
    have h5 : 0 ≤ Δ * (S.card : ℝ) := mul_nonneg hΔ0 (Nat.cast_nonneg _)
    have h6 : 0 ≤ Δ * a := mul_nonneg hΔ0 ha0
    have h7 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have e1 : (1 + Δ) * a = a + Δ * a := by ring
    rw [abs_le]
    constructor <;> linarith
  | succ d ih =>
    have hdN : n + d < N := by omega
    set m := n + d with hm
    have hnm : n ≤ m := by omega
    rw [show n + (d + 1) = m + 1 by omega]
    set Qn := Q p (m + 1) with hQn
    set F := ball θ r p m with hF
    set S := sec θ r p (m + 1) C with hS
    have hQ0 : 0 < Qn := Q_pos hp
    have hFlt : ∀ y ∈ F, y < Qn := ball_lt hp m
    have hTn : 0 < T p (m + 1) := T_pos hp
    have hhm := hhalf m hnm hdN
    set D : ℕ → Set ℕ := fun t => {y | y < Qn ∧ y + Qn * t ∈ C ∧ adm θ r p (m + 1) t y} with hD
    have hDc : ∀ t, (D t).OrdConnected := by
      intro t
      refine ⟨fun y1 h1 y2 h2 y hy => ?_⟩
      obtain ⟨_, hC1, a1⟩ := h1
      obtain ⟨hlt2, hC2, a2⟩ := h2
      refine ⟨lt_of_le_of_lt hy.2 hlt2, ?_, adm_convex θ r p (m + 1) t y1 y y2 hp hhm hy.1 hy.2
        hlt2 a1 a2⟩
      exact hC.out hC1 hC2 ⟨Nat.add_le_add_right hy.1 _, Nat.add_le_add_right hy.2 _⟩
    set P : ℕ → Finset ℕ := fun t => blk (sec θ r p m (D t)) Qn t with hP
    set I := (range (T p (m + 1))).filter (fun t => (P t).Nonempty) with hI
    have hSP : S = I.biUnion P := by
      ext x
      rw [mem_biUnion]
      constructor
      · intro hx
        rw [hS, mem_sec] at hx
        obtain ⟨hxA, hxC⟩ := hx
        rw [ball, mem_image] at hxA
        obtain ⟨⟨y, t⟩, hyt, h1⟩ := hxA
        rw [mem_filter, mem_product] at hyt
        obtain ⟨⟨hy, htr⟩, hH⟩ := hyt
        simp only at h1 hy htr hH
        have hylt := hFlt y hy
        have hmem : x ∈ P t := by
          rw [hP]
          refine mem_image.mpr ⟨y, mem_sec.mpr ⟨hy, hylt, ?_, ?_⟩, h1⟩
          · rw [← hQn] at h1
            rw [h1]
            exact hxC
          · rw [H, Win, mem_filter] at hH
            exact hH.2
        exact ⟨t, by rw [hI, mem_filter]; exact ⟨htr, ⟨x, hmem⟩⟩, hmem⟩
      · rintro ⟨t, ht, hx⟩
        rw [hI, mem_filter] at ht
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        rw [mem_sec] at hy
        obtain ⟨hyF, _, hyC, hadm⟩ := hy
        rw [hS, mem_sec]
        refine ⟨?_, hyC⟩
        rw [ball, mem_image]
        refine ⟨(y, t), ?_, rfl⟩
        rw [mem_filter, mem_product]
        refine ⟨⟨hyF, ht.1⟩, ?_⟩
        rw [H, Win, mem_filter]
        exact ⟨ht.1, hadm⟩
    have hPsub : ∀ t, ∀ x ∈ P t, Qn * t ≤ x ∧ x < Qn * (t + 1) ∧ x ∈ C := by
      intro t x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [mem_sec] at hy
      obtain ⟨_, hylt, hyC, _⟩ := hy
      refine ⟨Nat.le_add_left _ _, ?_, hyC⟩
      rw [Nat.mul_add, mul_one]
      omega
    have hPdis : (I : Set ℕ).PairwiseDisjoint P := by
      intro s _ t _ hst
      rw [Function.onFun, disjoint_left]
      intro x hs ht
      have h1 := hPsub s x hs
      have h2 := hPsub t x ht
      have e1 : x / Qn = s := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h1.1)
        (by rw [Nat.mul_comm]; exact h1.2.1)
      have e2 : x / Qn = t := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h2.1)
        (by rw [Nat.mul_comm]; exact h2.2.1)
      exact hst (e1.symm.trans e2)
    set Full : ℕ → Prop := fun t => ∀ y < Qn, adm θ r p (m + 1) t y with hFull
    set Good : ℕ → Prop := fun t => Full t ∧ Qn * t ∈ C ∧ Qn * t + (Qn - 1) ∈ C with hGood
    set K := I.filter Good with hK
    set Ex := I.filter (fun t => ¬ Good t) with hEx
    have hKP : ∀ t ∈ K, P t = blk F Qn t := by
      intro t ht
      rw [hK, mem_filter] at ht
      obtain ⟨_, hfull, hC1, hC2⟩ := ht
      rw [hP]
      simp only
      congr 1
      ext y
      rw [mem_sec]
      refine ⟨fun h => h.1, fun hy => ⟨hy, ?_⟩⟩
      have hylt := hFlt y hy
      exact ⟨hylt, hC.out hC1 hC2 ⟨by omega, by omega⟩, hfull y hylt⟩
    have hEx4 : Ex.card ≤ 4 := by
      set Mix := I.filter (fun t => ¬ Full t) with hMix
      set Cut := I.filter (fun t => Full t ∧ ¬ Good t) with hCut
      have hMix2 : Mix.card ≤ 2 := by
        set α := (⌊(T p (m + 1) : ℝ) * (θ (m + 1) + r)⌋ % (T p (m + 1) : ℤ)).toNat with hα
        set β := (⌊(T p (m + 1) : ℝ) * (θ (m + 1) - r)⌋ % (T p (m + 1) : ℤ)).toNat with hβ
        have hsub : Mix ⊆ {α, β} := by
          intro t ht
          rw [hMix, mem_filter, hI, mem_filter, mem_range] at ht
          obtain ⟨⟨htT, hne'⟩, hnf⟩ := ht
          obtain ⟨x, hx⟩ := hne'
          obtain ⟨y1, hy1, _⟩ := mem_image.mp hx
          rw [mem_sec] at hy1
          obtain ⟨_, hy1lt, _, a1⟩ := hy1
          have hnf' : ∃ y2, y2 < Qn ∧ ¬ adm θ r p (m + 1) t y2 := by
            by_contra hc
            push Not at hc
            exact hnf hc
          obtain ⟨y2, hy2, a2⟩ := hnf'
          rw [mem_insert, mem_singleton]
          rcases mixed_digit θ r p (m + 1) t y1 y2 hp htT hy1lt hy2 a1 a2 with h | h
          · left
            rw [hα, ← h, Int.toNat_natCast]
          · right
            rw [hβ, ← h, Int.toNat_natCast]
        exact le_trans (card_le_card hsub) card_le_two
      have hCut2 : Cut.card ≤ 2 := by
        rcases Cut.eq_empty_or_nonempty with h | h
        · rw [h]
          simp
        have hsub : Cut ⊆ {Cut.min' h, Cut.max' h} := by
          intro t ht
          rw [mem_insert, mem_singleton]
          by_contra hc
          push Not at hc
          have hlo : Cut.min' h < t := lt_of_le_of_ne (Cut.min'_le t ht) (Ne.symm hc.1)
          have hhi : t < Cut.max' h := lt_of_le_of_ne (Cut.le_max' t ht) hc.2
          have h1 : Cut.min' h ∈ I := (mem_filter.mp (Cut.min'_mem h)).1
          have h2 : Cut.max' h ∈ I := (mem_filter.mp (Cut.max'_mem h)).1
          obtain ⟨x1, hx1⟩ := (mem_filter.mp h1).2
          obtain ⟨x2, hx2⟩ := (mem_filter.mp h2).2
          have b1 := hPsub _ x1 hx1
          have b2 := hPsub _ x2 hx2
          have c1 : x1 < Qn * t := lt_of_lt_of_le b1.2.1 (Nat.mul_le_mul_left _ hlo)
          have c2 : Qn * (t + 1) ≤ x2 := le_trans (Nat.mul_le_mul_left _ hhi) b2.1
          have c3 : Qn * (t + 1) = Qn * t + Qn := by rw [Nat.mul_add, mul_one]
          rw [hCut, mem_filter] at ht
          refine ht.2.2 ⟨ht.2.1, ?_, ?_⟩
          · exact hC.out b1.2.2 b2.2.2 ⟨c1.le, by omega⟩
          · exact hC.out b1.2.2 b2.2.2 ⟨by omega, by omega⟩
        exact le_trans (card_le_card hsub) card_le_two
      have h6 : Ex ⊆ Mix ∪ Cut := by
        intro t ht
        rw [hEx, mem_filter] at ht
        rw [mem_union]
        by_cases h : Full t
        · right
          rw [hCut, mem_filter]
          exact ⟨ht.1, h, ht.2⟩
        · left
          rw [hMix, mem_filter]
          exact ⟨ht.1, h⟩
      refine le_trans (card_le_card h6) (le_trans (card_union_le _ _) ?_)
      omega
    have hSc : (S.card : ℝ) = ∑ t ∈ I, ((P t).card : ℝ) := by
      rw [hSP, card_biUnion hPdis, Nat.cast_sum]
    have hScls : (cls S q z : ℝ) = ∑ t ∈ I, (cls (P t) q z : ℝ) := by
      have h1 : cls S q z = ∑ t ∈ I, cls (P t) q z := by
        unfold cls
        rw [hSP, filter_biUnion, card_biUnion]
        intro s hs t ht hst
        exact disjoint_filter_filter (hPdis hs ht hst)
      rw [h1, Nat.cast_sum]
    have hsplit : ∀ f : ℕ → ℝ, ∑ t ∈ I, f t = ∑ t ∈ K, f t + ∑ t ∈ Ex, f t :=
      fun f => (sum_filter_add_sum_filter_not I Good f).symm
    have hKb : ∀ t ∈ K, |(q : ℝ) * cls (P t) q z - (P t).card| ≤ Δ * (P t).card := by
      intro t ht
      rw [hKP t ht, cls_blk, card_blk]
      have hFc : (0 : ℝ) < F.card := by exact_mod_cast (hne m hnm hdN).card_pos
      have h1 := hΔ m hnm hdN (z - (Qn * t : ℕ))
      rw [← hF] at h1
      have e1 : (q : ℝ) * cls F q (z - (Qn * t : ℕ)) - F.card
          = ((q : ℝ) * cls F q (z - (Qn * t : ℕ)) / F.card - 1) * F.card := by
        field_simp
      rw [e1, abs_mul, abs_of_pos hFc]
      exact mul_le_mul_of_nonneg_right h1 hFc.le
    have hExb : ∀ t ∈ Ex, |(q : ℝ) * cls (P t) q z - (P t).card|
        ≤ Δ * (P t).card + (1 + Δ) * (4 : ℝ) ^ d * a := by
      intro t _
      have h1 := ih (by omega) (D t) (hDc t) (z - (Qn * t : ℕ))
      rw [hP]
      simp only
      rw [cls_blk, card_blk]
      exact h1
    have hmain : |(q : ℝ) * cls S q z - S.card|
        ≤ Δ * S.card + (Ex.card : ℝ) * ((1 + Δ) * (4 : ℝ) ^ d * a) := by
      have e1 : (q : ℝ) * cls S q z - S.card
          = ∑ t ∈ I, ((q : ℝ) * cls (P t) q z - (P t).card) := by
        rw [hScls, hSc, sum_sub_distrib, mul_sum]
      rw [e1, hsplit]
      refine le_trans (abs_add_le _ _) ?_
      have h1 := le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum hKb)
      have h2 := le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum hExb)
      refine le_trans (add_le_add h1 h2) (le_of_eq ?_)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hSc, hsplit (fun t => ((P t).card : ℝ)),
        mul_add, mul_sum, mul_sum]
      ring
    refine le_trans hmain (add_le_add le_rfl ?_)
    have h8 : (Ex.card : ℝ) ≤ 4 := by exact_mod_cast hEx4
    have h9 : 0 ≤ (1 + Δ) * (4 : ℝ) ^ d * a :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by norm_num) _)) ha0
    refine le_trans (mul_le_mul_of_nonneg_right h8 h9) (le_of_eq ?_)
    rw [pow_succ]
    ring

/-- **The interval inequality with `4`.** -/
theorem interval_four (θ : ℕ → ℝ) (r : ℝ) (p n q lo hi : ℕ) [NeZero q] (hp : 0 < p)
    (hhalf : r + 1 / (T p (n + 1) : ℝ) < 1 / 2)
    (hne : (ball θ r p n).Nonempty) (Δ : ℝ)
    (hΔ : ∀ w : ZMod q, |(q : ℝ) * cls (ball θ r p n) q w / (ball θ r p n).card - 1| ≤ Δ)
    (K : Finset ℕ)
    (hK : K = (J θ (r - 1 / (T p (n + 1) : ℝ)) p (n + 1)).filter
      (fun t => lo ≤ Q p (n + 1) * t ∧ Q p (n + 1) * (t + 1) ≤ hi))
    (hk : 0 < K.card) (z : ZMod q) :
    |(q : ℝ) * cls ((ball θ r p (n + 1)).filter (fun x => lo ≤ x ∧ x < hi)) q z
        / ((ball θ r p (n + 1)).filter (fun x => lo ≤ x ∧ x < hi)).card - 1|
      ≤ Δ + 4 * (1 + Δ) / K.card := by
  set S := (ball θ r p (n + 1)).filter (fun x => lo ≤ x ∧ x < hi) with hS
  have hΔ0 : 0 ≤ Δ := le_trans (abs_nonneg _) (hΔ 0)
  have ha : (0 : ℝ) < (ball θ r p n).card := by exact_mod_cast hne.card_pos
  have hTr : (0 : ℝ) < T p (n + 1) := by exact_mod_cast T_pos hp
  have hbase : ∀ w : ZMod q, (q : ℝ) * cls (ball θ r p n) q w
      ≤ (1 + Δ) * (ball θ r p n).card := by
    intro w
    have h1 := (abs_le.mp (hΔ w)).2
    have h2 : (q : ℝ) * cls (ball θ r p n) q w / (ball θ r p n).card ≤ 1 + Δ := by linarith
    rwa [div_le_iff₀ ha] at h2
  have hsecS : sec θ r p (n + 1) (Set.Ico lo hi) = S := by
    ext x
    simp only [sec, hS, mem_filter, Set.mem_Ico]
  have h := convex_classes4 θ r p n (n + 1) q hp Δ hΔ0
    (fun m h1 h2 => by rwa [show m = n by omega])
    (fun m h1 h2 => by rwa [show m = n by omega])
    (fun m h1 h2 w => by
      have e : m = n := by omega
      subst e
      exact hΔ w)
    hbase 1 le_rfl (Set.Ico lo hi) Set.ordConnected_Ico z
  rw [hsecS, pow_one] at h
  -- the complete blocks
  have hsw := sandwich θ r (1 / (T p (n + 1) : ℝ)) p n hp (fun j hj => by
    have h1 : T p (n + 1) ≤ T p j := Nat.pow_le_pow_right hp (by omega)
    exact one_div_le_one_div_of_le hTr (by exact_mod_cast h1)) 1
  have hQ0 : 0 < Q p (n + 1) := Q_pos hp
  have hUS : K.biUnion (blk (ball θ r p n) (Q p (n + 1))) ⊆ S := by
    intro x hx
    obtain ⟨t, ht, hx'⟩ := mem_biUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    rw [hK, mem_filter] at ht
    obtain ⟨htJ, hlo, hhi⟩ := ht
    rw [hS, mem_filter]
    refine ⟨hsw.1 (mem_image.mpr ⟨(y, t), mem_product.mpr ⟨hy, htJ⟩, rfl⟩), ?_, ?_⟩
    · exact le_trans hlo (Nat.le_add_left _ _)
    · have := ball_lt hp n y hy
      rw [Nat.mul_add, mul_one] at hhi
      omega
  have hlow : (K.card : ℝ) * (ball θ r p n).card ≤ S.card := by
    have h1 := card_le_card hUS
    rw [card_biUnion (blk_disjoint _ _ hQ0 (ball_lt hp n) K),
      sum_congr rfl (fun t _ => card_blk (ball θ r p n) (Q p (n + 1)) t), sum_const,
      smul_eq_mul] at h1
    exact_mod_cast h1
  have hkr : (0 : ℝ) < K.card := by exact_mod_cast hk
  have hSc : (0 : ℝ) < S.card := lt_of_lt_of_le (mul_pos hkr ha) hlow
  have e1 : (q : ℝ) * cls S q z / S.card - 1 = ((q : ℝ) * cls S q z - S.card) / S.card := by
    field_simp
  rw [e1, abs_div, abs_of_pos hSc, div_le_iff₀ hSc]
  refine le_trans h ?_
  have h2 : (1 + Δ) * 4 * (ball θ r p n).card ≤ 4 * (1 + Δ) / K.card * S.card := by
    have h3 := mul_le_mul_of_nonneg_left hlow
      (div_nonneg (by linarith : (0 : ℝ) ≤ 4 * (1 + Δ)) hkr.le)
    have e2 : 4 * (1 + Δ) / (K.card : ℝ) * ((K.card : ℝ) * (ball θ r p n).card)
        = (1 + Δ) * 4 * (ball θ r p n).card := by
      have : (K.card : ℝ) ≠ 0 := hkr.ne'
      field_simp
    linarith
  have e3 : (Δ + 4 * (1 + Δ) / (K.card : ℝ)) * S.card
      = Δ * S.card + 4 * (1 + Δ) / (K.card : ℝ) * S.card := by ring
  linarith

/-! ### The endpoint -/

noncomputable def Dn (α x : ℝ) : ℝ := log x - α * log (log x)

/-- the relative error of every class of the ball is `O((log N)^(α - 1))` for
`log_p q ≤ a N^2 / (log N - α log log N)` -/
def Endpoint (r : ℝ) (p : ℕ) (a α : ℝ) (Θ : (ℕ → ℝ) → Prop) : Prop :=
  ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ N : ℕ in atTop, ∀ θ, Θ θ → ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
    logb p q ≤ a * (N : ℝ) ^ 2 / Dn α N → ∀ z : ZMod q,
      |(q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card - 1| ≤ C0 * log N ^ (α - 1)

lemma tail_small (p : ℕ) (hp : 2 ≤ p) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ 2 * (p : ℝ) ^ (-√(N : ℝ)) ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := lt_trans one_pos hp1
  have hs : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (log p) (log_pos hp1)).comp hs
  filter_upwards [h.eventually_le_const one_pos] with N hN
  simp only [Function.comp] at hN
  have h1 : √(N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show √(N : ℝ) ^ 4 = (√(N : ℝ) ^ 2) ^ 2 by ring, sq_sqrt (Nat.cast_nonneg _)]
  have h2 : (p : ℝ) ^ (-√(N : ℝ)) = exp (-log p * √(N : ℝ)) := by
    rw [rpow_def_of_pos hp0]
    congr 1
    ring
  rw [h2, ← h1]
  exact hN

set_option maxHeartbeats 1000000 in
/-- the endpoint from a finite estimate of the shape of `pointwise_count` -/
theorem endpoint_of (r ρ B : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hB : 0 ≤ B) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (Θ : (ℕ → ℝ) → Prop)
    (hcount : ∃ j0 : ℕ, ∀ θ, Θ θ → ∀ (N m L P q : ℕ) [NeZero q], Nat.Coprime p q → j0 ≤ m →
      1 ≤ L → q ≤ p ^ L → 1 ≤ P → P ≤ m → m ^ 2 + 2 * P * (L + 2 * N) ≤ N ^ 2 → ∀ z : ZMod q,
        |(q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card - 1|
          ≤ exp (B * ρ ^ (2 * P) * N / (2 * P : ℕ)
              + 6 * N * (1 / (T p (m + 1) : ℝ)) / r) - 1) :
    Endpoint r p (log (1 / ρ)) α Θ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  set a := log (1 / ρ) with ha
  have ha0 : 0 < a := log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  obtain ⟨j0, hj0⟩ := hcount
  set M : ℝ := 2 * a * B * exp (4 * a) + 6 / r with hM
  have hM0 : 0 < M := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (by linarith) hB) (exp_pos _).le) (div_pos (by norm_num) hr0)
  refine ⟨2 * M, by linarith, ?_⟩
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop := tendsto_log_atTop.comp hcast
  have hll : ∀ᶠ N : ℕ in atTop, log (log N) ≤ log N / 4 := by
    have h := (isLittleO_log_id_atTop.comp_tendsto hlog).bound (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [h, hlog.eventually_ge_atTop 0] with N hN h0
    simp only [Function.comp, id, Real.norm_eq_abs] at hN
    rw [abs_of_nonneg h0] at hN
    have := le_abs_self (log (log N))
    linarith
  have hlog2 : ∀ᶠ N : ℕ in atTop, log N ^ 2 ≤ 2 * a / (4 + 3 / a) * N := by
    have hk : 0 < 2 * a / (4 + 3 / a) :=
      div_pos (by linarith) (add_pos (by norm_num) (div_pos (by norm_num) ha0))
    have h := ((isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto hcast).bound hk
    filter_upwards [h] with N hN
    simp only [Function.comp, id, Real.norm_eq_abs] at hN
    rw [Nat.abs_cast] at hN
    exact le_trans (le_abs_self _) hN
  have hsq : ∀ᶠ N : ℕ in atTop, log N ≤ 2 * a * √(N : ℝ) := by
    have h := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto
      hcast).bound (show 0 < 2 * a by linarith)
    filter_upwards [h] with N hN
    simp only [Function.comp, Real.norm_eq_abs] at hN
    rw [← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _)] at hN
    exact le_trans (le_abs_self _) hN
  have hdec : ∀ᶠ N : ℕ in atTop, M * log N ^ (α - 1) ≤ 1 := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)).comp hlog).const_mul M
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const one_pos] with N hN
    simpa only [Function.comp, neg_sub] using hN
  have hsqrtj : ∀ᶠ N : ℕ in atTop, j0 ≤ Nat.sqrt N + 1 := by
    filter_upwards [eventually_ge_atTop (j0 * j0)] with N hN
    have := Nat.le_sqrt.mpr hN
    omega
  filter_upwards [hll, hlog2, hsq, hdec, hsqrtj, tail_small p hp,
    hlog.eventually_ge_atTop (max 3 (16 * a)), eventually_ge_atTop 3]
    with N hNll hNlog2 hNsq hNdec hNj hNtail hNlog hN3 θ hθ q _ hcop hq z
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN0r : (0 : ℝ) < N := by linarith
  have hl3 : 3 ≤ log N := le_trans (le_max_left _ _) hNlog
  have hl16 : 16 * a ≤ log N := le_trans (le_max_right _ _) hNlog
  have hl0 : 0 < log N := by linarith
  have hll0 : 0 ≤ log (log N) := log_nonneg (by linarith)
  set D := Dn α N with hD
  have hDle : D ≤ log N := by
    rw [hD, Dn]
    have := mul_nonneg hα0 hll0
    linarith
  have hDge : 3 / 4 * log N ≤ D := by
    rw [hD, Dn]
    have h1 := mul_le_mul_of_nonneg_right hα1.le hll0
    linarith
  have hD0 : 0 < D := by linarith
  have hDa : log N / (2 * a) ≤ D / a - 4 := by
    have e1 : log N / (2 * a) = (log N / 2) / a := by
      field_simp
    have e2 : D / a - 4 = (D - 4 * a) / a := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) ha0.le
  have h2le : 2 ≤ log N / (2 * a) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  set P := ⌊(D / a - 2) / 2⌋₊ with hPdef
  have hPnn : 0 ≤ (D / a - 2) / 2 := by linarith
  have hPle : 2 * (P : ℝ) ≤ D / a - 2 := by
    have := Nat.floor_le hPnn
    rw [← hPdef] at this
    linarith
  have hPge : D / a - 4 ≤ 2 * (P : ℝ) := by
    have := Nat.lt_floor_add_one ((D / a - 2) / 2)
    rw [← hPdef] at this
    linarith
  have hP1 : 1 ≤ P := Nat.le_floor (by push_cast; linarith)
  set m := Nat.sqrt N + 1 with hm
  have hmsq : √(N : ℝ) ≤ (m : ℝ) := by
    have h1 : N < m ^ 2 := by
      rw [hm]
      exact Nat.lt_succ_sqrt' N
    have h2 : (N : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast h1.le
    have h3 := sqrt_le_sqrt h2
    rwa [sqrt_sq (Nat.cast_nonneg _)] at h3
  have hm4 : (m : ℝ) ^ 2 ≤ 4 * N := by
    have h1 : m ^ 2 ≤ 4 * N := by
      have h2 := Nat.sqrt_le' N
      have h3 := Nat.sqrt_le_self N
      have e : m ^ 2 = Nat.sqrt N ^ 2 + 2 * Nat.sqrt N + 1 := by
        rw [hm]
        ring
      omega
    exact_mod_cast h1
  have hPm : P ≤ m := by
    have h1 : (P : ℝ) ≤ m := by
      refine le_trans ?_ hmsq
      have h2 : (P : ℝ) ≤ D / a / 2 := by linarith
      have h3 : D / a / 2 ≤ log N / (2 * a) := by
        have e1 : D / a / 2 = D / (2 * a) := by
          field_simp
        rw [e1]
        exact div_le_div_of_nonneg_right hDle (by linarith)
      have h4 : log N / (2 * a) ≤ √(N : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    exact_mod_cast h1
  obtain ⟨L, hL1, hqL, hLle⟩ := moduli_length p q hp
  have hroom : m ^ 2 + 2 * P * (L + 2 * N) ≤ N ^ 2 := by
    have hLN : (L : ℝ) + 2 * N ≤ a * (N : ℝ) ^ 2 / D + (2 * N + 1) := by linarith
    have h1 : 2 * (P : ℝ) * ((L : ℝ) + 2 * N)
        ≤ (D / a - 2) * (a * (N : ℝ) ^ 2 / D + (2 * N + 1)) :=
      mul_le_mul hPle hLN (by positivity) (by linarith)
    have e1 : (D / a - 2) * (a * (N : ℝ) ^ 2 / D + (2 * N + 1))
        = (N : ℝ) ^ 2 - 2 * (a * (N : ℝ) ^ 2 / D) + (D / a) * (2 * N + 1) - 2 * (2 * N + 1) := by
      have a1 : D ≠ 0 := hD0.ne'
      have a2 : a ≠ 0 := ha0.ne'
      field_simp
      ring
    have h2 : (D / a) * (2 * (N : ℝ) + 1) ≤ log N / a * (3 * N) :=
      mul_le_mul (div_le_div_of_nonneg_right hDle ha0.le) (by linarith) (by positivity)
        (div_nonneg hl0.le ha0.le)
    have h3 : 4 * (N : ℝ) + log N / a * (3 * N) ≤ 2 * a * (N : ℝ) ^ 2 / log N := by
      rw [le_div_iff₀ hl0]
      have h4 : (4 + 3 / a) * log N ^ 2 ≤ 2 * a * N := by
        have h5 := mul_le_mul_of_nonneg_left hNlog2
          (add_pos (by norm_num : (0 : ℝ) < 4) (div_pos (by norm_num : (0 : ℝ) < 3) ha0)).le
        have e2 : (4 + 3 / a) * (2 * a / (4 + 3 / a) * N) = 2 * a * N := by
          have : (4 + 3 / a) ≠ 0 :=
            (add_pos (by norm_num : (0 : ℝ) < 4) (div_pos (by norm_num : (0 : ℝ) < 3) ha0)).ne'
          field_simp
        linarith
      have h6 := mul_le_mul_of_nonneg_right h4 hN0r.le
      have h7 : 4 * (N : ℝ) * log N ≤ 4 * N * log N ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
      have e3 : (4 + 3 / a) * log N ^ 2 * N
          = 4 * (N : ℝ) * log N ^ 2 + log N / a * (3 * N) * log N := by
        ring
      have e4 : (4 * (N : ℝ) + log N / a * (3 * N)) * log N
          = 4 * N * log N + log N / a * (3 * N) * log N := by ring
      have e5 : 2 * a * (N : ℝ) * N = 2 * a * (N : ℝ) ^ 2 := by ring
      linarith
    have h8 : 2 * a * (N : ℝ) ^ 2 / log N ≤ 2 * (a * (N : ℝ) ^ 2 / D) := by
      have e6 : 2 * (a * (N : ℝ) ^ 2 / D) = 2 * a * (N : ℝ) ^ 2 / D := by ring
      rw [e6]
      exact div_le_div_of_nonneg_left (by positivity) hD0 hDle
    have h9 : (m : ℝ) ^ 2 + 2 * (P : ℝ) * ((L : ℝ) + 2 * N) ≤ (N : ℝ) ^ 2 := by linarith
    exact_mod_cast h9
  have h := hj0 θ hθ N m L P q hcop hNj hL1 hqL hP1 hPm hroom z
  set y := M * log N ^ (α - 1) with hy
  have hlpow : (log N)⁻¹ ≤ log N ^ (α - 1) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hy0 : 0 ≤ y := mul_nonneg hM0.le (rpow_nonneg hl0.le _)
  have harg : B * ρ ^ (2 * P) * N / (2 * P : ℕ) + 6 * N * (1 / (T p (m + 1) : ℝ)) / r ≤ y := by
    have h1 : B * ρ ^ (2 * P) * N / (2 * P : ℕ)
        ≤ 2 * a * B * exp (4 * a) * log N ^ (α - 1) := by
      have h2 : ρ ^ (2 * P) ≤ exp (4 * a) * (log N ^ α / N) := by
        rw [rho_pow ρ hρ0, ← ha]
        have h3 : exp (-D) = log N ^ α / N := by
          rw [hD, Dn, rpow_def_of_pos hl0]
          have e1 : -(log (N : ℝ) - α * log (log N)) = log (log N) * α + -log N := by ring
          rw [e1, exp_add, exp_neg, exp_log hN0r]
          rfl
        rw [← h3, ← exp_add]
        refine exp_le_exp.mpr ?_
        have h4 := mul_le_mul_of_nonneg_right hPge ha0.le
        have e2 : (D / a - 4) * a = D - 4 * a := by
          have : a ≠ 0 := ha0.ne'
          field_simp
        push_cast
        linarith
      have h5 : log N / (2 * a) ≤ ((2 * P : ℕ) : ℝ) := by
        push_cast
        linarith
      have h6 : B * ρ ^ (2 * P) * N ≤ B * exp (4 * a) * log N ^ α := by
        have h7 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hB hN0r.le)
        have e3 : B * N * (exp (4 * a) * (log N ^ α / N)) = B * exp (4 * a) * log N ^ α := by
          have : (N : ℝ) ≠ 0 := hN0r.ne'
          field_simp
        have e4 : B * ρ ^ (2 * P) * N = B * N * ρ ^ (2 * P) := by ring
        linarith
      have h8 : B * ρ ^ (2 * P) * N / (2 * P : ℕ)
          ≤ B * exp (4 * a) * log N ^ α / (log N / (2 * a)) :=
        div_le_div₀ (mul_nonneg (mul_nonneg hB (exp_pos _).le) (rpow_nonneg hl0.le _)) h6
          (div_pos hl0 (by linarith)) h5
      refine le_trans h8 (le_of_eq ?_)
      rw [rpow_sub hl0, rpow_one]
      have a1 : log N ≠ 0 := hl0.ne'
      have a2 : a ≠ 0 := ha0.ne'
      field_simp
    have h9 : 6 * (N : ℝ) * (1 / (T p (m + 1) : ℝ)) / r ≤ 6 / r * log N ^ (α - 1) := by
      have h10 : (1 : ℝ) / (T p (m + 1) : ℝ) ≤ (p : ℝ) ^ (-√(N : ℝ)) := by
        have h11 : (p : ℝ) ^ (√(N : ℝ)) ≤ (T p (m + 1) : ℝ) := by
          have h12 : (p : ℝ) ^ (m : ℝ) ≤ (T p (m + 1) : ℝ) := by
            rw [rpow_natCast]
            have : p ^ m ≤ T p (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            exact_mod_cast this
          exact le_trans (rpow_le_rpow_of_exponent_le hp1.le hmsq) h12
        rw [rpow_neg hp0r.le, one_div]
        exact inv_anti₀ (rpow_pos_of_pos hp0r _) h11
      have h13 : (N : ℝ) * (1 / (T p (m + 1) : ℝ)) ≤ (log N)⁻¹ := by
        have h14 := mul_le_mul_of_nonneg_left h10 hN0r.le
        refine le_trans h14 ?_
        have h15 : (N : ℝ) * (p : ℝ) ^ (-√(N : ℝ)) * log N ≤ 1 := by
          have h16 : log N ≤ N := (log_le_sub_one_of_pos hN0r).trans (by linarith)
          have h17 := mul_le_mul_of_nonneg_left h16
            (mul_nonneg hN0r.le (rpow_nonneg hp0r.le (-√(N : ℝ))))
          have e5 : (N : ℝ) * (p : ℝ) ^ (-√(N : ℝ)) * N
              = (N : ℝ) ^ 2 * (p : ℝ) ^ (-√(N : ℝ)) := by ring
          linarith
        rw [inv_eq_one_div, le_div_iff₀ hl0]
        exact h15
      have h18 := mul_le_mul_of_nonneg_left (le_trans h13 hlpow)
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hr0.le)
      refine le_trans (le_of_eq (by ring)) h18
    have e6 : y = 2 * a * B * exp (4 * a) * log N ^ (α - 1) + 6 / r * log N ^ (α - 1) := by
      rw [hy, hM]
      ring
    linarith
  refine le_trans h ?_
  have h1 := exp_le_exp.mpr harg
  have h2 := abs_exp_sub_one_le (x := y) (abs_le.mpr ⟨by linarith, hNdec⟩)
  rw [abs_of_nonneg hy0] at h2
  have h3 := le_abs_self (exp y - 1)
  have e7 : 2 * M * log N ^ (α - 1) = 2 * y := by
    rw [hy]
    ring
  linarith

/-- **The endpoint for a family of targets.** -/
theorem endpoint_family {r s0 ρ : ℝ} {p : ℕ} {Θ : (ℕ → ℝ) → Prop} (F : Family r s0 ρ p Θ)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) : Endpoint r p (log (1 / ρ)) α Θ := by
  have hr0 := F.r_pos
  have hρ0 := F.rho_pos
  refine endpoint_of r ρ (40 / (r ^ 2 * ρ ^ 2)) p F.two_le hr0 hρ0 F.rho_lt
    (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) α hα0 hα1 Θ ?_
  obtain ⟨j0, hj0⟩ := F.count
  refine ⟨j0, fun θ hθ N m L P q _ hcop hm hL hqL hP _ hroom z => ?_⟩
  refine le_trans (hj0 θ hθ N m L P q hcop hm hL hqL hP hroom z) (le_of_eq ?_)
  have e1 : 40 * ρ ^ (2 * P - 2) / r ^ 2 = 40 / (r ^ 2 * ρ ^ 2) * ρ ^ (2 * P) := by
    have e2 : 2 * P = (2 * P - 2) + 2 := by omega
    have a1 : r ≠ 0 := hr0.ne'
    have a2 : ρ ≠ 0 := hρ0.ne'
    conv_rhs => rw [e2, pow_add]
    field_simp
  rw [e1]

/-! ### Short sets at the endpoint -/

lemma sq_div_Dn (α : ℝ) (hα0 : 0 ≤ α) (n m : ℕ) (hn : 3 ≤ n) (hnm : n ≤ m)
    (hDn : 1 / 2 ≤ Dn α n) (hDm : 0 < Dn α m) :
    (n : ℝ) ^ 2 / Dn α n ≤ (m : ℝ) ^ 2 / Dn α m := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hn0 : (0 : ℝ) < n := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hln : 0 < log n := log_pos (by linarith)
  have hlm : log n ≤ log m := log_le_log hn0 hmr
  have hll : log (log n) ≤ log (log m) := log_le_log (by linarith) hlm
  have h1 : Dn α m - Dn α n ≤ ((m : ℝ) - n) / n := by
    have h2 : log m - log n ≤ ((m : ℝ) - n) / n := by
      have h3 := log_le_sub_one_of_pos (div_pos hm0 hn0)
      rw [log_div hm0.ne' hn0.ne'] at h3
      have e : (m : ℝ) / n - 1 = ((m : ℝ) - n) / n := by
        field_simp
      linarith
    have h4 := mul_le_mul_of_nonneg_left hll hα0
    unfold Dn
    linarith
  have hDn0 : 0 < Dn α n := by linarith
  rw [div_le_div_iff₀ hDn0 hDm]
  have h5 : (n : ℝ) ^ 2 * Dn α m ≤ (n : ℝ) ^ 2 * Dn α n + n * (m - n) := by
    have h6 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ))
    have e : (n : ℝ) ^ 2 * (((m : ℝ) - n) / n) = n * (m - n) := by
      field_simp
    have e2 : (n : ℝ) ^ 2 * (Dn α m - Dn α n)
        = (n : ℝ) ^ 2 * Dn α m - (n : ℝ) ^ 2 * Dn α n := by ring
    linarith
  have h7 : (n : ℝ) * (m - n) ≤ ((m : ℝ) ^ 2 - n ^ 2) * Dn α n := by
    have h8 : 0 ≤ (m : ℝ) - n := by linarith
    have h9 : (n : ℝ) ≤ (m + n) * Dn α n := by
      have := mul_le_mul (show 2 * (n : ℝ) ≤ m + n by linarith) hDn (by norm_num) (by linarith)
      linarith
    have h10 := mul_le_mul_of_nonneg_left h9 h8
    have e3 : ((m : ℝ) - n) * ((m + n) * Dn α n) = ((m : ℝ) ^ 2 - n ^ 2) * Dn α n := by ring
    have e4 : ((m : ℝ) - n) * n = n * (m - n) := by ring
    linarith
  have e5 : ((m : ℝ) ^ 2 - n ^ 2) * Dn α n = (m : ℝ) ^ 2 * Dn α n - (n : ℝ) ^ 2 * Dn α n := by ring
  linarith

lemma Dn_large (α : ℝ) (hα1 : α ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ Dn α n := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop := tendsto_log_atTop.comp hcast
  have h := (isLittleO_log_id_atTop.comp_tendsto hlog).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h, hlog.eventually_ge_atTop 1] with N hN h1
  simp only [Function.comp, id, Real.norm_eq_abs] at hN
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ log N)] at hN
  have h2 := le_abs_self (log (log N))
  have h3 : 0 ≤ log (log N) := log_nonneg h1
  have h4 := mul_le_mul_of_nonneg_right hα1 h3
  unfold Dn
  linarith

set_option maxHeartbeats 1000000 in
/-- **Short sets, at the endpoint and with the constant `a κ`.** -/
theorem short_of_endpoint (r a : ℝ) (p : ℕ) (hp : 2 ≤ p) (ha : 0 < a) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (Θ : (ℕ → ℝ) → Prop) (hne : ∀ θ, Θ θ → ∀ n, (ball θ r p n).Nonempty)
    (hhalf : ∀ᶠ m : ℕ in atTop, r + 1 / (T p (m + 1) : ℝ) < 1 / 2)
    (hend : Endpoint r p a α Θ) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ᶠ N : ℕ in atTop, ∀ θ, Θ θ → ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ a * κ * (N : ℝ) ^ 2 / Dn α N → ∀ C : Set ℕ, C.OrdConnected →
        (p : ℝ) ^ (κ * (N : ℝ) ^ 2) ≤ (sec θ r p N C).card → ∀ z : ZMod q,
          |(q : ℝ) * cls (sec θ r p N C) q z / (sec θ r p N C).card - 1|
            ≤ C1 * log N ^ (α - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  have hp0 : 0 < p := by omega
  have hlp : 0 < log p := log_pos hp1
  obtain ⟨C0, hC0, hE⟩ := hend
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hE
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp hhalf
  obtain ⟨M2, hM2⟩ := eventually_atTop.mp (Dn_large α hα1.le)
  set σ := √κ with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hκ0
  have hσ2 : σ ^ 2 = κ := Real.sq_sqrt hκ0.le
  have hσ1 : σ < 1 := by
    nlinarith
  set δ := -log σ with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact neg_pos.mpr (log_neg hσ0 hσ1)
  obtain ⟨l, hl⟩ := exists_nat_gt (log 4 / (2 * σ * log p))
  have hlq : 4 / (p : ℝ) ^ (2 * (l : ℝ) * σ) < 1 := by
    rw [div_lt_one (rpow_pos_of_pos hp0r _), rpow_def_of_pos hp0r]
    have h1 : log 4 < log p * (2 * (l : ℝ) * σ) := by
      rw [div_lt_iff₀ (mul_pos (mul_pos two_pos hσ0) hlp)] at hl
      have e : (l : ℝ) * (2 * σ * log p) = log p * (2 * (l : ℝ) * σ) := by ring
      linarith
    have h2 := exp_lt_exp.mpr h1
    rwa [exp_log (by norm_num : (0 : ℝ) < 4)] at h2
  set g := 4 / (p : ℝ) ^ (2 * (l : ℝ) * σ) with hg
  have hg0 : 0 ≤ g := div_nonneg (by norm_num) (rpow_nonneg hp0r.le _)
  set C1 : ℝ := C0 * (2 : ℝ) ^ (1 - α) + 1 with hC1
  have hC10 : 0 < C1 := add_pos (mul_pos hC0 (rpow_pos_of_pos two_pos _)) one_pos
  refine ⟨C1, hC10, ?_⟩
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop := tendsto_log_atTop.comp hcast
  set n : ℕ → ℕ := fun N => ⌊σ * (N : ℝ)⌋₊ - l with hn
  have hnlow : ∀ N : ℕ, σ * (N : ℝ) - l - 1 ≤ (n N : ℝ) := by
    intro N
    have h1 := Nat.lt_floor_add_one (σ * (N : ℝ))
    rcases le_or_gt l ⌊σ * (N : ℝ)⌋₊ with h | h
    · rw [hn]
      simp only
      rw [Nat.cast_sub h]
      linarith
    · have h2 : (⌊σ * (N : ℝ)⌋₊ : ℝ) + 1 ≤ l := by exact_mod_cast h
      have h3 : (0 : ℝ) ≤ (n N : ℝ) := Nat.cast_nonneg _
      linarith
  have hnt : Tendsto n atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => ⌊σ * (N : ℝ)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (hcast.const_mul_atTop hσ0)
    exact (tendsto_sub_atTop_nat l).comp h1
  have hsqrt : ∀ᶠ N : ℕ in atTop, √(N : ℝ) ≤ (n N : ℝ) := by
    have hs : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop := tendsto_sqrt_atTop.comp hcast
    filter_upwards [hs.eventually_ge_atTop ((l + 2) / σ), hcast.eventually_ge_atTop 1]
      with N hN h1
    have h2 : (l : ℝ) + 2 ≤ σ * √(N : ℝ) := by
      rw [div_le_iff₀ hσ0] at hN
      linarith
    have h3 : (1 : ℝ) ≤ √(N : ℝ) := by
      have := sqrt_le_sqrt h1
      rwa [sqrt_one] at this
    have h4 := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg (N : ℝ))
    have h5 : σ * √(N : ℝ) * √(N : ℝ) = σ * N := by
      rw [mul_assoc, mul_self_sqrt (Nat.cast_nonneg _)]
    have h6 := hnlow N
    have h7 : (l : ℝ) + 1 ≤ ((l : ℝ) + 1) * √(N : ℝ) :=
      le_mul_of_one_le_right (by positivity) h3
    have e : ((l : ℝ) + 2) * √(N : ℝ) = ((l : ℝ) + 1) * √(N : ℝ) + √(N : ℝ) := by ring
    linarith
  have hpoly : ∀ᶠ N : ℕ in atTop,
      2 * σ * ((l : ℝ) + 1) * N * log N ≤ κ * (N : ℝ) ^ 2 * (δ / 2) := by
    have hk : 0 < κ * (δ / 2) / (2 * σ * ((l : ℝ) + 1)) :=
      div_pos (mul_pos hκ0 (by linarith)) (mul_pos (mul_pos two_pos hσ0) (by positivity))
    have h := (isLittleO_log_id_atTop.comp_tendsto hcast).bound hk
    filter_upwards [h, hlog.eventually_ge_atTop 0] with N hN h0
    simp only [Function.comp, id, Real.norm_eq_abs] at hN
    rw [abs_of_nonneg h0, Nat.abs_cast] at hN
    have h1 := mul_le_mul_of_nonneg_left hN
      (show 0 ≤ 2 * σ * ((l : ℝ) + 1) * N by positivity)
    have e : 2 * σ * ((l : ℝ) + 1) * N * (κ * (δ / 2) / (2 * σ * ((l : ℝ) + 1)) * N)
        = κ * (N : ℝ) ^ 2 * (δ / 2) := by
      have a1 : σ ≠ 0 := hσ0.ne'
      have a2 : (l : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hgeo : ∀ᶠ N : ℕ in atTop, 2 * (p : ℝ) ^ ((l : ℝ) ^ 2) * ((N : ℝ) * g ^ N) ≤ 1 := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hg0 hlq).const_mul
      (2 * (p : ℝ) ^ ((l : ℝ) ^ 2))
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  have hC0small : ∀ᶠ N : ℕ in atTop, C0 * log (n N) ^ (α - 1) ≤ 1 := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)).comp
      (hlog.comp hnt)).const_mul C0
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const one_pos] with N hN
    simpa only [Function.comp, neg_sub] using hN
  filter_upwards [hsqrt, hpoly, hgeo, hC0small,
    hnt.eventually_ge_atTop (max (max N0 M1) (max M2 9)), (hlog.comp hnt).eventually_ge_atTop 2,
    eventually_ge_atTop 9] with N hNs hNp hNg hNC hNn hNln hN9 θ hθ q _ hcop hq C hC hS z
  have hNn0 : N0 ≤ n N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNn
  have hNn1 : M1 ≤ n N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNn
  have hNn2 : M2 ≤ n N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNn
  have hn9 : 9 ≤ n N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNn
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN9
  have hN0r : (0 : ℝ) < N := by linarith
  have hlN : 0 < log N := log_pos (by linarith)
  have hln2 : 2 ≤ log (n N) := hNln
  have hn0r : (0 : ℝ) < (n N : ℝ) := by
    have : (9 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn9
    linarith
  have hnsig : (n N : ℝ) ≤ σ * N - l := by
    have hfl : (⌊σ * (N : ℝ)⌋₊ : ℝ) ≤ σ * N := Nat.floor_le (by positivity)
    have hle : l ≤ ⌊σ * (N : ℝ)⌋₊ := by
      have h1 : 9 ≤ ⌊σ * (N : ℝ)⌋₊ - l := hn9
      omega
    rw [hn]
    simp only
    rw [Nat.cast_sub hle]
    linarith
  have hnN : n N ≤ N := by
    have h1 : (n N : ℝ) ≤ N := by
      refine le_trans hnsig ?_
      have := mul_le_mul_of_nonneg_right hσ1.le hN0r.le
      have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      linarith
    exact_mod_cast h1
  have hnsN : (n N : ℝ) ≤ σ * N := le_trans hnsig (by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    linarith)
  have hlnN : log N / 2 ≤ log (n N) := by
    have h1 := log_le_log (Real.sqrt_pos.mpr hN0r) hNs
    rwa [log_sqrt hN0r.le] at h1
  have hlnle : log (n N) ≤ log N := log_le_log hn0r (by exact_mod_cast hnN)
  -- the denominators
  have hDdiff : δ / 2 ≤ Dn α N - Dn α (n N) := by
    have h1 : δ ≤ log N - log (n N) := by
      have h2 := log_le_log hn0r hnsN
      rw [log_mul hσ0.ne' hN0r.ne'] at h2
      rw [hδ]
      linarith
    have h3 : log (log N) - log (log (n N)) ≤ (log N - log (n N)) / log (n N) := by
      have h4 := log_le_sub_one_of_pos (div_pos hlN (by linarith : 0 < log (n N)))
      rw [log_div hlN.ne' (by linarith : log (n N) ≠ 0)] at h4
      have e : log N / log (n N) - 1 = (log N - log (n N)) / log (n N) := by
        have : log (n N) ≠ 0 := by linarith
        field_simp
      linarith
    have h5 : (log N - log (n N)) / log (n N) ≤ (log N - log (n N)) / 2 :=
      div_le_div_of_nonneg_left (by linarith) two_pos hln2
    have h6 : log (log (n N)) ≤ log (log N) := log_le_log (by linarith) hlnle
    have h7 : α * (log (log N) - log (log (n N))) ≤ 1 * ((log N - log (n N)) / 2) :=
      mul_le_mul hα1.le (le_trans h3 h5) (by linarith) zero_le_one
    unfold Dn
    linarith
  have hDnn : 1 / 2 ≤ Dn α (n N) := hM2 _ hNn2
  have hDN0 : 0 < Dn α N := by linarith
  have hDNle : Dn α N ≤ log N := by
    have h1 : 0 ≤ log (log N) := log_nonneg (by linarith)
    have := mul_nonneg hα0 h1
    unfold Dn
    linarith
  have hkey : κ * (N : ℝ) ^ 2 / Dn α N ≤ (n N : ℝ) ^ 2 / Dn α (n N) := by
    rw [div_le_div_iff₀ hDN0 (by linarith)]
    have h1 : κ * (N : ℝ) ^ 2 - 2 * σ * ((l : ℝ) + 1) * N ≤ (n N : ℝ) ^ 2 := by
      have h2 := hnlow N
      have h3 : 0 ≤ σ * N - l - 1 := by
        have h4 := mul_le_mul_of_nonneg_right hNs (sqrt_nonneg (N : ℝ))
        have h5 : (9 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn9
        linarith
      have h6 := pow_le_pow_left₀ h3 (show σ * (N : ℝ) - l - 1 ≤ (n N : ℝ) from h2) 2
      have e : (σ * (N : ℝ) - l - 1) ^ 2
          = σ ^ 2 * (N : ℝ) ^ 2 - 2 * σ * ((l : ℝ) + 1) * N + ((l : ℝ) + 1) ^ 2 := by ring
      rw [hσ2] at e
      have h7 : 0 ≤ ((l : ℝ) + 1) ^ 2 := sq_nonneg _
      linarith
    have h8 := mul_le_mul_of_nonneg_right h1 hDN0.le
    have h9 : κ * (N : ℝ) ^ 2 * (Dn α (n N) + δ / 2) ≤ κ * (N : ℝ) ^ 2 * Dn α N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h10 : 2 * σ * ((l : ℝ) + 1) * N * Dn α N ≤ 2 * σ * ((l : ℝ) + 1) * N * log N :=
      mul_le_mul_of_nonneg_left hDNle (by positivity)
    have e1 : (κ * (N : ℝ) ^ 2 - 2 * σ * ((l : ℝ) + 1) * N) * Dn α N
        = κ * (N : ℝ) ^ 2 * Dn α N - 2 * σ * ((l : ℝ) + 1) * N * Dn α N := by ring
    have e2 : κ * (N : ℝ) ^ 2 * (Dn α (n N) + δ / 2)
        = κ * (N : ℝ) ^ 2 * Dn α (n N) + κ * (N : ℝ) ^ 2 * (δ / 2) := by ring
    linarith
  set Δ : ℝ := C0 * log (n N) ^ (α - 1) with hΔdef
  have hΔ0 : 0 ≤ Δ := mul_nonneg hC0.le (rpow_nonneg (by linarith) _)
  have hΔ1 : Δ ≤ 1 := hNC
  have hclose : ∀ m, n N ≤ m → ∀ w : ZMod q,
      |(q : ℝ) * cls (ball θ r p m) q w / (ball θ r p m).card - 1| ≤ Δ := by
    intro m hm w
    have hDm : 0 < Dn α m := lt_of_lt_of_le (by norm_num) (hM2 m (le_trans hNn2 hm))
    have hmod : logb p q ≤ a * (m : ℝ) ^ 2 / Dn α m := by
      refine le_trans hq ?_
      have h1 := le_trans hkey (sq_div_Dn α hα0 (n N) m (le_trans (by norm_num) hn9) hm hDnn hDm)
      have h2 := mul_le_mul_of_nonneg_left h1 ha.le
      have e1 : a * (κ * (N : ℝ) ^ 2 / Dn α N) = a * κ * (N : ℝ) ^ 2 / Dn α N := by ring
      have e2 : a * ((m : ℝ) ^ 2 / Dn α m) = a * (m : ℝ) ^ 2 / Dn α m := by ring
      linarith
    refine le_trans (hN0 m (le_trans hNn0 hm) θ hθ q hcop hmod w) ?_
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    have h3 : log (n N) ≤ log m := log_le_log hn0r (by exact_mod_cast hm)
    exact rpow_le_rpow_of_nonpos (by linarith) h3 (by linarith)
  have hbase : ∀ w : ZMod q, (q : ℝ) * cls (ball θ r p (n N)) q w
      ≤ (1 + Δ) * (ball θ r p (n N)).card := by
    intro w
    have hc' : (0 : ℝ) < (ball θ r p (n N)).card := by
      exact_mod_cast (hne θ hθ (n N)).card_pos
    have h1 := (abs_le.mp (hclose (n N) le_rfl w)).2
    have h2 : (q : ℝ) * cls (ball θ r p (n N)) q w / (ball θ r p (n N)).card ≤ 1 + Δ := by
      linarith
    rwa [div_le_iff₀ hc'] at h2
  have h := convex_classes4 θ r p (n N) N q hp0 Δ hΔ0
    (fun m hm _ => hM1 m (le_trans hNn1 hm)) (fun m _ _ => hne θ hθ m)
    (fun m hm _ w => hclose m hm w) hbase (N - n N) (by omega) C hC z
  rw [Nat.add_sub_cancel' hnN] at h
  set S := sec θ r p N C with hSdef
  have hScard : (0 : ℝ) < S.card := lt_of_lt_of_le (rpow_pos_of_pos hp0r _) hS
  have hpieces : (1 + Δ) * (4 : ℝ) ^ (N - n N) * (ball θ r p (n N)).card
      ≤ (N : ℝ)⁻¹ * S.card := by
    have h1 : ((ball θ r p (n N)).card : ℝ) ≤ (p : ℝ) ^ (κ * (N : ℝ) ^ 2)
        * ((p : ℝ) ^ (-(2 * (l : ℝ) * σ * N)) * (p : ℝ) ^ ((l : ℝ) ^ 2)) := by
      have h2 : (ball θ r p (n N)).card ≤ p ^ ((n N) ^ 2) := by
        have h3 : ball θ r p (n N) ⊆ range (p ^ ((n N) ^ 2)) :=
          fun x hx => mem_range.mpr (ball_lt_pow hp0 hx)
        simpa using card_le_card h3
      have h4 : ((ball θ r p (n N)).card : ℝ) ≤ (p : ℝ) ^ ((n N) ^ 2) := by exact_mod_cast h2
      refine le_trans h4 ?_
      rw [← rpow_natCast (p : ℝ) ((n N) ^ 2), ← rpow_add hp0r, ← rpow_add hp0r]
      refine rpow_le_rpow_of_exponent_le hp1.le ?_
      push_cast
      have h5 := pow_le_pow_left₀ hn0r.le hnsig 2
      have e : (σ * (N : ℝ) - l) ^ 2
          = σ ^ 2 * (N : ℝ) ^ 2 - 2 * (l : ℝ) * σ * N + (l : ℝ) ^ 2 := by ring
      rw [hσ2] at e
      linarith
    have h6 : (4 : ℝ) ^ (N - n N) ≤ (4 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have h7 : (4 : ℝ) ^ N * (p : ℝ) ^ (-(2 * (l : ℝ) * σ * N)) = g ^ N := by
      rw [hg, div_pow, ← rpow_natCast ((p : ℝ) ^ (2 * (l : ℝ) * σ)) N, ← rpow_mul hp0r.le,
        rpow_neg hp0r.le, div_eq_mul_inv]
    have h8 : (1 + Δ) * (4 : ℝ) ^ (N - n N) * (ball θ r p (n N)).card
        ≤ 2 * (4 : ℝ) ^ N * ((p : ℝ) ^ (κ * (N : ℝ) ^ 2)
            * ((p : ℝ) ^ (-(2 * (l : ℝ) * σ * N)) * (p : ℝ) ^ ((l : ℝ) ^ 2))) :=
      mul_le_mul (mul_le_mul (by linarith) h6 (pow_nonneg (by norm_num) _) (by norm_num)) h1
        (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
    have e1 : 2 * (4 : ℝ) ^ N * ((p : ℝ) ^ (κ * (N : ℝ) ^ 2)
          * ((p : ℝ) ^ (-(2 * (l : ℝ) * σ * N)) * (p : ℝ) ^ ((l : ℝ) ^ 2)))
        = (2 * (p : ℝ) ^ ((l : ℝ) ^ 2) * g ^ N) * (p : ℝ) ^ (κ * (N : ℝ) ^ 2) := by
      rw [← h7]
      ring
    have h9 : 2 * (p : ℝ) ^ ((l : ℝ) ^ 2) * g ^ N ≤ (N : ℝ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hN0r]
      have e2 : 2 * (p : ℝ) ^ ((l : ℝ) ^ 2) * g ^ N * N
          = 2 * (p : ℝ) ^ ((l : ℝ) ^ 2) * ((N : ℝ) * g ^ N) := by ring
      linarith
    refine le_trans h8 ?_
    rw [e1]
    exact mul_le_mul h9 hS (rpow_nonneg hp0r.le _) (inv_nonneg.mpr hN0r.le)
  have hinvN : (N : ℝ)⁻¹ ≤ log N ^ (α - 1) := by
    have h1 : log N ≤ N := (log_le_sub_one_of_pos hN0r).trans (by linarith)
    refine le_trans (inv_anti₀ hlN h1) ?_
    rw [← rpow_neg_one]
    refine rpow_le_rpow_of_exponent_le ?_ (by linarith)
    have h2 : 2 ≤ log N := le_trans hln2 hlnle
    linarith
  have hΔle : Δ ≤ C0 * (2 : ℝ) ^ (1 - α) * log N ^ (α - 1) := by
    have h1 : log (n N) ^ (α - 1) ≤ (log N / 2) ^ (α - 1) :=
      rpow_le_rpow_of_nonpos (by linarith) hlnN (by linarith)
    have e : (log N / 2) ^ (α - 1) = (2 : ℝ) ^ (1 - α) * log N ^ (α - 1) := by
      rw [div_rpow hlN.le two_pos.le, show 1 - α = -(α - 1) by ring, rpow_neg two_pos.le,
        div_eq_inv_mul]
    rw [hΔdef, mul_assoc, ← e]
    exact mul_le_mul_of_nonneg_left h1 hC0.le
  have htot : |(q : ℝ) * cls S q z - S.card| ≤ C1 * log N ^ (α - 1) * S.card := by
    refine le_trans h (le_trans (add_le_add le_rfl hpieces) ?_)
    have h1 := mul_le_mul_of_nonneg_right hΔle hScard.le
    have h2 := mul_le_mul_of_nonneg_right hinvN hScard.le
    have e : C1 * log N ^ (α - 1) * S.card
        = C0 * (2 : ℝ) ^ (1 - α) * log N ^ (α - 1) * S.card + log N ^ (α - 1) * S.card := by
      rw [hC1]
      ring
    linarith
  have e2 : (q : ℝ) * cls S q z / S.card - 1 = ((q : ℝ) * cls S q z - S.card) / S.card := by
    field_simp
  rw [e2, abs_div, abs_of_pos hScard, div_le_iff₀ hScard]
  exact htot

/-! ### Linear depths: an upper bound -/

theorem short_upper {r s0 ρ : ℝ} {p : ℕ} {Θ : (ℕ → ℝ) → Prop} (F : Family r s0 ρ p Θ)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ θ, Θ θ → ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c * (N : ℝ) ^ 2 → ∀ C : Set ℕ, C.OrdConnected →
        (p : ℝ) ^ (κ * (N : ℝ) ^ 2) ≤ (sec θ r p N C).card → ∀ z : ZMod q,
          (q : ℝ) * cls (sec θ r p N C) q z ≤ exp (η * N) * (sec θ r p N C).card := by
  have hp1 : (1 : ℝ) < p := F.one_lt_p
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  have hp0 : 0 < p := by
    have := F.two_le
    omega
  have hlp : 0 < log p := log_pos hp1
  obtain ⟨c0, hc0, hE⟩ := pointwise_comparable F (η / 2) (by linarith)
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hE
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp F.large
  set σ : ℝ := √κ / 2 with hσ
  have hσ0 : 0 < σ := div_pos (Real.sqrt_pos.mpr hκ0) two_pos
  have hσ2 : σ ^ 2 = κ / 4 := by
    rw [hσ, div_pow, Real.sq_sqrt hκ0.le]
    ring
  have hσ1 : σ ≤ 1 / 2 := by
    have h1 : √κ ≤ 1 := by
      have := Real.sqrt_le_sqrt hκ1
      rwa [Real.sqrt_one] at this
    rw [hσ]
    linarith
  refine ⟨c0 * σ ^ 2, mul_pos hc0 (pow_pos hσ0 _), ?_⟩
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnat : Tendsto (fun N : ℕ => ⌈σ * (N : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (hcast.const_mul_atTop hσ0)
  have hpoly : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * log 4 + log p * (2 * σ * N + 1) ≤ log p * (κ / 2) * (N : ℝ) ^ 2 := by
    set A := log 4 + log p * (2 * σ + 1) with hA
    have hk : 0 < log p * (κ / 2) := mul_pos hlp (by linarith)
    filter_upwards [hcast.eventually_ge_atTop (max 1 (A / (log p * (κ / 2))))] with N hN
    have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
    have h2 : A ≤ log p * (κ / 2) * N := by
      have h3 := le_trans (le_max_right _ _) hN
      rw [div_le_iff₀ hk] at h3
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ N)
    have h5 : log p * (2 * σ * N + 1) ≤ log p * (2 * σ + 1) * N := by
      have h6 : 2 * σ * N + 1 ≤ (2 * σ + 1) * N := by
        have e1 : (2 * σ + 1) * (N : ℝ) = 2 * σ * N + N := by ring
        linarith
      have := mul_le_mul_of_nonneg_left h6 hlp.le
      have e2 : log p * ((2 * σ + 1) * (N : ℝ)) = log p * (2 * σ + 1) * N := by ring
      linarith
    have e3 : A * (N : ℝ) = (N : ℝ) * log 4 + log p * (2 * σ + 1) * N := by
      rw [hA]
      ring
    have e4 : log p * (κ / 2) * (N : ℝ) * N = log p * (κ / 2) * (N : ℝ) ^ 2 := by ring
    linarith
  filter_upwards [hpoly, hnat.eventually_ge_atTop (max M0 M1),
    hcast.eventually_ge_atTop (2 / η * log 2), eventually_ge_atTop 2]
    with N hNp hNn hNl hN2 θ hθ q _ hcop hq C hC hS z
  set n := ⌈σ * (N : ℝ)⌉₊ with hn
  have hNn0 : M0 ≤ n := le_trans (le_max_left _ _) hNn
  have hNn1 : M1 ≤ n := le_trans (le_max_right _ _) hNn
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0r : (0 : ℝ) < N := by linarith
  have hnge : σ * N ≤ (n : ℝ) := Nat.le_ceil _
  have hnle : (n : ℝ) ≤ σ * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hnN : n ≤ N := by
    refine Nat.ceil_le.mpr ?_
    have := mul_le_mul_of_nonneg_right hσ1 hN0r.le
    linarith
  set Δ : ℝ := exp (η / 2 * N) - 1 with hΔdef
  have hΔ0 : 0 ≤ Δ := by
    have : (1 : ℝ) ≤ exp (η / 2 * N) := one_le_exp (mul_nonneg (by linarith) hN0r.le)
    linarith
  have hclose : ∀ m, n ≤ m → m ≤ N → ∀ w : ZMod q,
      |(q : ℝ) * cls (ball θ r p m) q w / (ball θ r p m).card - 1| ≤ Δ := by
    intro m hm hmN w
    have hmod : logb p q ≤ c0 * (m : ℝ) ^ 2 := by
      refine le_trans hq ?_
      have h1 : σ * N ≤ (m : ℝ) := le_trans hnge (by exact_mod_cast hm)
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 := mul_le_mul_of_nonneg_left h2 hc0.le
      have e : c0 * (σ * (N : ℝ)) ^ 2 = c0 * σ ^ 2 * (N : ℝ) ^ 2 := by ring
      linarith
    refine le_trans (hM0 m (le_trans hNn0 hm) θ hθ q hcop hmod w) (sub_le_sub_right ?_ 1)
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hmN) (by linarith))
  have hbase : ∀ w : ZMod q, (q : ℝ) * cls (ball θ r p n) q w
      ≤ (1 + Δ) * (ball θ r p n).card := by
    intro w
    have hc' : (0 : ℝ) < (ball θ r p n).card := by
      exact_mod_cast (F.nonempty θ hθ n).card_pos
    have h1 := (abs_le.mp (hclose n le_rfl hnN w)).2
    have h2 : (q : ℝ) * cls (ball θ r p n) q w / (ball θ r p n).card ≤ 1 + Δ := by linarith
    rwa [div_le_iff₀ hc'] at h2
  have h := convex_classes4 θ r p n N q hp0 Δ hΔ0
    (fun m hm _ => (hM1 m (le_trans hNn1 hm)).2.1) (fun m _ _ => F.nonempty θ hθ m)
    (fun m hm hmN w => hclose m hm hmN.le w) hbase (N - n) (by omega) C hC z
  rw [Nat.add_sub_cancel' hnN] at h
  set S := sec θ r p N C with hSdef
  have hScard : (0 : ℝ) < S.card := lt_of_lt_of_le (rpow_pos_of_pos hp0r _) hS
  have hrest : (4 : ℝ) ^ (N - n) * (ball θ r p n).card ≤ S.card := by
    refine le_trans ?_ hS
    have h1 : ((ball θ r p n).card : ℝ) ≤ (p : ℝ) ^ ((σ * (N : ℝ) + 1) ^ 2) := by
      have h2 : (ball θ r p n).card ≤ p ^ (n ^ 2) := by
        have h3 : ball θ r p n ⊆ range (p ^ (n ^ 2)) :=
          fun x hx => mem_range.mpr (ball_lt_pow hp0 hx)
        simpa using card_le_card h3
      have h4 : ((ball θ r p n).card : ℝ) ≤ (p : ℝ) ^ (n ^ 2) := by exact_mod_cast h2
      refine le_trans h4 ?_
      rw [← rpow_natCast (p : ℝ) (n ^ 2)]
      refine rpow_le_rpow_of_exponent_le hp1.le ?_
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnle 2
    have h5 : (4 : ℝ) ^ (N - n) ≤ (4 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    refine le_trans (mul_le_mul h5 h1 (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) ?_
    have e1 : (4 : ℝ) ^ N = exp (N * log 4) := by
      rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [e1, rpow_def_of_pos hp0r, rpow_def_of_pos hp0r, ← exp_add]
    refine exp_le_exp.mpr ?_
    have e2 : log p * ((σ * (N : ℝ) + 1) ^ 2)
        = log p * (κ / 4) * (N : ℝ) ^ 2 + log p * (2 * σ * N + 1) := by
      have e3 : (σ * (N : ℝ) + 1) ^ 2 = σ ^ 2 * (N : ℝ) ^ 2 + (2 * σ * N + 1) := by ring
      rw [e3, hσ2]
      ring
    have h6 : 0 ≤ log p * (κ / 4) * (N : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg hlp.le (by linarith)) (sq_nonneg _)
    have e4 : log p * (κ * (N : ℝ) ^ 2)
        = log p * (κ / 2) * (N : ℝ) ^ 2 + 2 * (log p * (κ / 4) * (N : ℝ) ^ 2) := by ring
    linarith
  have h2le : 2 ≤ exp (η / 2 * N) := by
    have h1 : log 2 ≤ η / 2 * N := by
      have h2 := mul_le_mul_of_nonneg_left hNl (show 0 ≤ η / 2 by linarith)
      have e : η / 2 * (2 / η * log 2) = log 2 := by
        have : η ≠ 0 := hη.ne'
        field_simp
      linarith
    have h3 := exp_le_exp.mpr h1
    rwa [exp_log two_pos] at h3
  have h1 := (abs_le.mp h).2
  have h2 : (1 + Δ) * (4 : ℝ) ^ (N - n) * (ball θ r p n).card ≤ (1 + Δ) * S.card := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hrest (by linarith)
  have h3 : (q : ℝ) * cls S q z ≤ 2 * (1 + Δ) * S.card := by
    have e : 2 * (1 + Δ) * (S.card : ℝ) = (S.card : ℝ) + Δ * S.card + (1 + Δ) * S.card := by ring
    linarith
  have h4 : 2 * (1 + Δ) ≤ exp (η * N) := by
    have e1 : 1 + Δ = exp (η / 2 * N) := by
      rw [hΔdef]
      ring
    have e2 : exp (η * N) = exp (η / 2 * N) * exp (η / 2 * N) := by
      rw [← exp_add]
      congr 1
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h2le (exp_pos _).le
  exact le_trans h3 (mul_le_mul_of_nonneg_right h4 hScard.le)

/-! ### Initial segments are balls of smaller depth -/

lemma initial_ball (r : ℝ) (p n N : ℕ) (hp : 0 < p) (_hr0 : 0 < r) (hnN : n ≤ N)
    (hsmall : 1 / (T p (n + 1) : ℝ) < r) :
    sec (fun _ => 0) r p N (Set.Iio (p ^ (n ^ 2))) = ball (fun _ => 0) r p n := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  ext x
  rw [mem_sec, mem_ball_iff _ r p hp, mem_ball_iff _ r p hp, Set.mem_Iio]
  constructor
  · rintro ⟨⟨_, h⟩, hx⟩
    refine ⟨hx, fun j hj => h j ?_⟩
    rw [mem_Icc] at hj ⊢
    omega
  · rintro ⟨hx, h⟩
    refine ⟨⟨lt_of_lt_of_le hx (Nat.pow_le_pow_right hp (Nat.pow_le_pow_left hnN 2)),
      fun j hj => ?_⟩, hx⟩
    rw [mem_Icc] at hj
    rcases le_or_gt j n with h1 | h1
    · exact h j (mem_Icc.mpr ⟨hj.1, h1⟩)
    have hjp : (0 : ℝ) < (p : ℝ) ^ (j ^ 2) := pow_pos hpr _
    have h2 : (x : ℝ) / (p : ℝ) ^ (j ^ 2) ≤ 1 / (T p (n + 1) : ℝ) := by
      have hTr : (0 : ℝ) < T p (n + 1) := by exact_mod_cast T_pos hp
      rw [div_le_div_iff₀ hjp hTr, one_mul]
      have h3 : x * T p (n + 1) ≤ p ^ (j ^ 2) := by
        have h4 : p ^ (n ^ 2) * T p (n + 1) = p ^ ((n + 1) ^ 2) := by
          unfold T
          rw [← pow_add]
          congr 1
          have e : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
          rw [e]
          ring
        have h5 : p ^ ((n + 1) ^ 2) ≤ p ^ (j ^ 2) :=
          Nat.pow_le_pow_right hp (Nat.pow_le_pow_left (by omega) 2)
        exact le_trans (le_trans (Nat.mul_le_mul_right _ hx.le) (le_of_eq h4)) h5
      exact_mod_cast h3
    have h6 : nd ((x : ℝ) / (p : ℝ) ^ (j ^ 2) - 0) ≤ |(x : ℝ) / (p : ℝ) ^ (j ^ 2)| := by
      have := nd_le ((x : ℝ) / (p : ℝ) ^ (j ^ 2) - 0) 0
      simpa using this
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hjp.le)] at h6
    exact lt_of_le_of_lt h6 (lt_of_le_of_lt h2 hsmall)

lemma ball_card_lower (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∃ j0 : ℕ, ∀ n, j0 ≤ n →
      r ^ (n - j0) * (p : ℝ) ^ (n ^ 2 - j0 ^ 2) ≤ ((ball (fun _ => 0) r p n).card : ℝ) := by
  have hp0 : 0 < p := by omega
  obtain ⟨j0, hj0⟩ := eventually_atTop.mp (eventually_level r p hp hr0)
  refine ⟨j0, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one]
    have h1 : (ball (fun _ => 0) r p j0).Nonempty := ⟨0, zero_mem_ball r p hp0 hr0 j0⟩
    exact_mod_cast h1.card_pos
  | succ n hn ih =>
    have hT := hj0 (n + 1) (by omega)
    have h1 := card_ball_succ_ge (fun _ => 0) r p n hp0 hr (by linarith)
    have h2 : r * (T p (n + 1) : ℝ) ≤ 2 * r * (T p (n + 1) : ℝ) - 1 := by linarith
    have h3 := mul_le_mul ih h2 (by linarith) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) (le_trans h3 h1)
    have e1 : n + 1 - j0 = (n - j0) + 1 := by omega
    have e2 : (n + 1) ^ 2 - j0 ^ 2 = (n ^ 2 - j0 ^ 2) + (2 * (n + 1) - 1) := by
      have h4 : j0 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
      have h5 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    rw [e1, e2, pow_succ, pow_add]
    unfold T
    push_cast
    ring

set_option maxHeartbeats 1000000 in
/-- **Intervals cannot have more moduli than the ball of the corresponding depth.** -/
theorem short_limit (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (κ δ : ℝ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hδ : 0 < δ) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ N : ℕ in atTop, ∃ q : ℕ, ∃ _ : NeZero q, Nat.Coprime p q
      ∧ logb p q ≤ (κ / 2 + δ) * (N : ℝ) ^ 2
      ∧ ∃ C : Set ℕ, C.OrdConnected
        ∧ (p : ℝ) ^ (κ * (N : ℝ) ^ 2) ≤ (sec (fun _ => 0) r p N C).card
        ∧ ∃ z : ZMod q, c0 ≤ |(q : ℝ) * cls (sec (fun _ => 0) r p N C) q z
            / (sec (fun _ => 0) r p N C).card - 1| := by
  have hp0 : 0 < p := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  have hlp : 0 < log p := log_pos hp1
  have hsinc : 0 < sinc 1 r := by
    unfold sinc
    push_cast
    rw [mul_one]
    have h1 : 0 < 2 * π * r := by positivity
    refine div_pos (sin_pos_of_pos_of_lt_pi h1 ?_) h1
    have := mul_lt_mul_of_pos_left hr (show 0 < 2 * π by positivity)
    linarith
  set s := sinc 1 r with hs
  set τ := min (δ / 4) (min ((1 - κ) / 2) (1 / 4)) with hτ
  have hτ0 : 0 < τ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hτδ : τ ≤ δ / 4 := min_le_left _ _
  have hτκ : τ ≤ (1 - κ) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hτ4 : τ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set κ' := κ + τ with hκ'
  have hκ'0 : 0 < κ' := by linarith
  have hκ'1 : κ' < 1 := by linarith
  set σ := √κ' with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hκ'0
  have hσ2 : σ ^ 2 = κ' := Real.sq_sqrt hκ'0.le
  have hσ1 : σ ≤ 1 := by
    nlinarith
  set ϑ := √(1 / 2 + τ) with hϑ
  have hϑ0 : 0 < ϑ := Real.sqrt_pos.mpr (by linarith)
  have hϑ2 : ϑ ^ 2 = 1 / 2 + τ := Real.sq_sqrt (by linarith)
  have hϑ1 : ϑ < 1 := by
    nlinarith
  refine ⟨s / 2, by linarith, ?_⟩
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  set n : ℕ → ℕ := fun N => ⌈σ * (N : ℝ)⌉₊ with hn
  set K : ℕ → ℕ := fun N => max 1 ⌈ϑ * (n N : ℝ)⌉₊ with hK
  have hnt : Tendsto n atTop atTop := tendsto_nat_ceil_atTop.comp (hcast.const_mul_atTop hσ0)
  have hncast : Tendsto (fun N => (n N : ℝ)) atTop atTop := hcast.comp hnt
  have hKt : Tendsto K atTop atTop :=
    tendsto_atTop_mono (fun N => le_max_right _ _)
      (tendsto_nat_ceil_atTop.comp (hncast.const_mul_atTop hϑ0))
  have hKn : ∀ᶠ N in atTop, K N ≤ n N := by
    filter_upwards [hnt.eventually_ge_atTop 1] with N hN
    refine max_le hN (Nat.ceil_le.mpr ?_)
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hϑ1.le
  have hKge : ∀ N, ϑ * (n N : ℝ) ≤ (K N : ℝ) := fun N =>
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  have hgap : Tendsto (fun N => 2 * (K N : ℝ) ^ 2 - (n N : ℝ) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun N => 2 * τ * (n N : ℝ) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp hncast).const_mul_atTop (by linarith)
    refine tendsto_atTop_mono (fun N => ?_) h1
    have h2 := pow_le_pow_left₀ (mul_nonneg hϑ0.le (Nat.cast_nonneg (n N))) (hKge N) 2
    have e : (ϑ * (n N : ℝ)) ^ 2 = (1 / 2 + τ) * (n N : ℝ) ^ 2 := by
      rw [mul_pow, hϑ2]
    have e2 : 2 * ((1 / 2 + τ) * (n N : ℝ) ^ 2) - (n N : ℝ) ^ 2 = 2 * τ * (n N : ℝ) ^ 2 := by ring
    linarith
  have hKpos : ∀ N, 0 < K N := fun N => lt_max_of_lt_left Nat.one_pos
  set q : ℕ → ℕ := fun N => p ^ ((K N) ^ 2) - 1 with hqdef
  have hq1 : ∀ N, 1 ≤ q N := by
    intro N
    have h1 : 1 ≤ (K N) ^ 2 := Nat.one_le_pow _ _ (hKpos N)
    have h2 : p ^ 1 ≤ p ^ ((K N) ^ 2) := Nat.pow_le_pow_right hp0 h1
    rw [pow_one] at h2
    simp only [hqdef]
    omega
  have : ∀ N, NeZero (q N) := fun N => ⟨by have := hq1 N; omega⟩
  have hdist := (distance_ge r p hp hr0 hr K n hKt hKn hgap q (fun _ => rfl) (s / 2)
    (by linarith)).2
  have hsmall : ∀ᶠ N in atTop, 1 / (T p (n N + 1) : ℝ) < r := by
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt hp1).eventually_gt_atTop (1 / r)
    filter_upwards [hnt.eventually h1] with N hN
    have h2 : (p : ℝ) ^ (n N) ≤ (T p (n N + 1) : ℝ) := by
      have : p ^ (n N) ≤ T p (n N + 1) := Nat.pow_le_pow_right hp0 (by omega)
      exact_mod_cast this
    have h3 : 1 / r < (T p (n N + 1) : ℝ) := lt_of_lt_of_le hN h2
    have h4 := one_div_lt_one_div_of_lt (one_div_pos.mpr hr0) h3
    rwa [one_div_one_div] at h4
  obtain ⟨j0, hj0⟩ := ball_card_lower r p hp hr0 hr
  have hcardN : ∀ᶠ N : ℕ in atTop, (N : ℝ) * (-log r) + (j0 : ℝ) ^ 2 * log p
      ≤ τ * (N : ℝ) ^ 2 * log p := by
    have hlr : 0 ≤ -log r := neg_nonneg.mpr (log_nonpos hr0.le (by linarith))
    set A := -log r + (j0 : ℝ) ^ 2 * log p with hA
    have hk : 0 < τ * log p := mul_pos hτ0 hlp
    filter_upwards [hcast.eventually_ge_atTop (max 1 (A / (τ * log p)))] with N hN
    have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
    have h2 : A ≤ τ * log p * N := by
      have h3 := le_trans (le_max_right _ _) hN
      rw [div_le_iff₀ hk] at h3
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ N)
    have h5 : (j0 : ℝ) ^ 2 * log p ≤ (j0 : ℝ) ^ 2 * log p * N :=
      le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hlp.le) hN1
    have e1 : A * (N : ℝ) = (N : ℝ) * (-log r) + (j0 : ℝ) ^ 2 * log p * N := by
      rw [hA]
      ring
    have e2 : τ * log p * (N : ℝ) * N = τ * (N : ℝ) ^ 2 * log p := by ring
    linarith
  have hmodN : ∀ᶠ N : ℕ in atTop, 4 * ϑ * σ * N + 4 ≤ (δ / 2) * (N : ℝ) ^ 2 := by
    filter_upwards [hcast.eventually_ge_atTop (max 1 ((4 * ϑ * σ + 4) / (δ / 2)))] with N hN
    have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
    have h2 : 4 * ϑ * σ + 4 ≤ δ / 2 * N := by
      have h3 := le_trans (le_max_right _ _) hN
      rw [div_le_iff₀ (by linarith : 0 < δ / 2)] at h3
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ N)
    have e1 : (4 * ϑ * σ + 4) * (N : ℝ) = 4 * ϑ * σ * N + 4 * N := by ring
    have e2 : δ / 2 * (N : ℝ) * N = δ / 2 * (N : ℝ) ^ 2 := by ring
    linarith
  filter_upwards [hdist, hsmall, hnt.eventually_ge_atTop j0, hcardN, hmodN]
    with N hNd hNs hNj hNc hNm
  have hnN : n N ≤ N := by
    refine Nat.ceil_le.mpr ?_
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hσ1
  have hnge : σ * N ≤ (n N : ℝ) := Nat.le_ceil _
  have hnle : (n N : ℝ) ≤ σ * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hsec := initial_ball r p (n N) N hp0 hr0 hnN hNs
  have hcop : Nat.Coprime p (q N) := by
    have h1 : 1 ≤ (K N) ^ 2 := Nat.one_le_pow _ _ (hKpos N)
    have h2 : q N + 1 = p ^ ((K N) ^ 2) := by
      have := hq1 N
      simp only [hqdef] at this ⊢
      omega
    have h3 : Nat.Coprime (q N) (p ^ ((K N) ^ 2)) := by
      rw [← h2]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact (Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) h3).symm
  have hlogq : logb p (q N) ≤ (κ / 2 + δ) * (N : ℝ) ^ 2 := by
    have hqr : (0 : ℝ) < q N := by exact_mod_cast hq1 N
    have h1 : logb p (q N) ≤ ((K N) ^ 2 : ℕ) := by
      have h2 : ((q N : ℕ) : ℝ) ≤ (p : ℝ) ^ ((K N) ^ 2) := by
        have : q N ≤ p ^ ((K N) ^ 2) := Nat.sub_le _ _
        exact_mod_cast this
      have h3 := logb_le_logb_of_le hp1 hqr h2
      rwa [logb_pow, logb_self_eq_one hp1, mul_one] at h3
    have hKle : (K N : ℝ) ≤ ϑ * σ * N + 2 := by
      have h4 : (K N : ℝ) ≤ ϑ * (n N : ℝ) + 1 := by
        rw [hK]
        simp only
        rw [Nat.cast_max]
        refine max_le ?_ (Nat.ceil_lt_add_one (mul_nonneg hϑ0.le (Nat.cast_nonneg _))).le
        have : 0 ≤ ϑ * (n N : ℝ) := mul_nonneg hϑ0.le (Nat.cast_nonneg _)
        push_cast
        linarith
      have h5 := mul_le_mul_of_nonneg_left hnle hϑ0.le
      have e : ϑ * (σ * (N : ℝ) + 1) = ϑ * σ * N + ϑ := by ring
      linarith
    have h6 := pow_le_pow_left₀ (Nat.cast_nonneg (K N)) hKle 2
    have e : (ϑ * σ * (N : ℝ) + 2) ^ 2 = ϑ ^ 2 * σ ^ 2 * (N : ℝ) ^ 2 + (4 * ϑ * σ * N + 4) := by
      ring
    rw [hϑ2, hσ2] at e
    have h7 : (1 / 2 + τ) * κ' ≤ κ / 2 + δ / 2 := by
      have h8 : τ * (1 / 2 + κ + τ) ≤ τ * 2 := mul_le_mul_of_nonneg_left (by linarith) hτ0.le
      have e3 : (1 / 2 + τ) * κ' = κ / 2 + τ * (1 / 2 + κ + τ) := by
        rw [hκ']
        ring
      linarith
    have h9 := mul_le_mul_of_nonneg_right h7 (sq_nonneg (N : ℝ))
    push_cast at h1
    have e4 : (κ / 2 + δ / 2) * (N : ℝ) ^ 2 + δ / 2 * (N : ℝ) ^ 2 = (κ / 2 + δ) * (N : ℝ) ^ 2 := by
      ring
    linarith
  have hcard : (p : ℝ) ^ (κ * (N : ℝ) ^ 2) ≤ (ball (fun _ => 0) r p (n N)).card := by
    refine le_trans ?_ (hj0 (n N) hNj)
    have h1 : j0 ^ 2 ≤ (n N) ^ 2 := Nat.pow_le_pow_left hNj 2
    have h2 : r ^ N ≤ r ^ (n N - j0) :=
      pow_le_pow_of_le_one hr0.le (by linarith) (le_trans (Nat.sub_le _ _) hnN)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (pow_nonneg hp0r.le _))
    have e1 : r ^ N = exp (N * log r) := by rw [exp_nat_mul, exp_log hr0]
    have e2 : (p : ℝ) ^ ((n N) ^ 2 - j0 ^ 2)
        = exp (log p * (((n N : ℝ)) ^ 2 - (j0 : ℝ) ^ 2)) := by
      rw [← rpow_natCast, rpow_def_of_pos hp0r, Nat.cast_sub h1]
      push_cast
      rfl
    rw [e1, e2, ← exp_add, rpow_def_of_pos hp0r]
    refine exp_le_exp.mpr ?_
    have h3 : κ' * (N : ℝ) ^ 2 ≤ (n N : ℝ) ^ 2 := by
      have h4 := pow_le_pow_left₀ (mul_nonneg hσ0.le (Nat.cast_nonneg N)) hnge 2
      rwa [mul_pow, hσ2] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 hlp.le
    have e3 : log p * (κ' * (N : ℝ) ^ 2)
        = log p * (κ * (N : ℝ) ^ 2) + τ * (N : ℝ) ^ 2 * log p := by
      rw [hκ']
      ring
    have e4 : log p * (((n N : ℝ)) ^ 2 - (j0 : ℝ) ^ 2)
        = log p * (n N : ℝ) ^ 2 - (j0 : ℝ) ^ 2 * log p := by ring
    linarith
  refine ⟨q N, this N, hcop, hlogq, Set.Iio (p ^ ((n N) ^ 2)), Set.ordConnected_Iio, ?_⟩
  rw [hsec]
  refine ⟨hcard, ?_⟩
  set A := ball (fun _ => 0) r p (n N) with hA
  have hAne : A.Nonempty := ⟨0, zero_mem_ball r p hp0 hr0 (n N)⟩
  have hqr : (0 : ℝ) < q N := by exact_mod_cast hq1 N
  by_contra hc
  push Not at hc
  have h1 : s / 2 ≤ E A (q N) := by
    have h2 : s - s / 2 ≤ E A (q N) := hNd
    linarith
  have h3 : E A (q N) < s / 2 := by
    unfold E
    have h4 : ∀ z : ZMod (q N), |prR A (q N) z - 1 / (q N : ℝ)| < s / 2 / (q N : ℝ) := by
      intro z
      have h5 := hc z
      have e : (q N : ℝ) * cls A (q N) z / A.card - 1
          = (prR A (q N) z - 1 / (q N : ℝ)) * (q N : ℝ) := by
        rw [cls_eq A (q N) z hAne]
        have a1 : (A.card : ℝ) ≠ 0 := by exact_mod_cast hAne.card_pos.ne'
        have a2 : (q N : ℝ) ≠ 0 := hqr.ne'
        field_simp
      rw [e, abs_mul, abs_of_pos hqr] at h5
      rwa [lt_div_iff₀ hqr]
    have h6 := sum_lt_sum_of_nonempty (univ_nonempty (α := ZMod (q N))) (fun z _ => h4 z)
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h6
    have e : (q N : ℝ) * (s / 2 / (q N : ℝ)) = s / 2 := by
      have : (q N : ℝ) ≠ 0 := hqr.ne'
      field_simp
    linarith
  linarith

end ThreePrimesRefineM69
