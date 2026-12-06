import LeanCheck.ThreePrimesIntervalsM67

/-!
# ThreePrimesShortM68: every residue class on short intervals

The decomposition of `ThreePrimesIntervalsM67` can be repeated inside the incomplete blocks: an
incomplete block of the ball of depth `m + 1` is a translate of the part of the ball of depth `m`
which lies in an interval.  Going down from depth `N` to depth `n` leaves at most `8 ^ (N - n)`
pieces which are not translates of a whole ball.  Hence every interval which carries many more than
`8 ^ (N - n)` times as many elements as the ball of depth `n` has its share in every residue class.

* `convex_classes`: the finite inequality, for every order-connected set of integers.
* `short_classes`: for `log_p q <= c n^2 / log n` and every `N >= n`.
* `short_power`: intervals with at least `p ^ (κ N^2)` elements of the ball of depth `N`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesShortM68

open Finset Real Filter Topology ThreePrimesAllBlocksM54 ThreePrimesSegmentsM56
  ThreePrimesHolderM65 ThreePrimesPointwiseM66 ThreePrimesIntervalsM67
open scoped Classical

/-- the elements of the ball of depth `m` in the set `C` -/
noncomputable def sec (θ : ℕ → ℝ) (r : ℝ) (p m : ℕ) (C : Set ℕ) : Finset ℕ :=
  (ball θ r p m).filter (fun x => x ∈ C)

lemma mem_sec {θ : ℕ → ℝ} {r : ℝ} {p m x : ℕ} {C : Set ℕ} :
    x ∈ sec θ r p m C ↔ x ∈ ball θ r p m ∧ x ∈ C := by
  unfold sec
  rw [mem_filter]

/-- the condition on the digit `t` of level `j`, as a condition on the lower part `y` -/
def adm (θ : ℕ → ℝ) (r : ℝ) (p j t y : ℕ) : Prop :=
  nd (((t : ℝ) + (y : ℝ) / Q p j) / T p j - θ j) < r

/-- this condition holds on an interval of values of `y` -/
lemma adm_convex (θ : ℕ → ℝ) (r : ℝ) (p j t y1 y y2 : ℕ) (hp : 0 < p)
    (hhalf : r + 1 / (T p j : ℝ) < 1 / 2) (h1 : y1 ≤ y) (h2 : y ≤ y2) (hy2 : y2 < Q p j)
    (a1 : adm θ r p j t y1) (a2 : adm θ r p j t y2) : adm θ r p j t y := by
  have hTr : (0 : ℝ) < T p j := by exact_mod_cast T_pos hp
  have hQr : (0 : ℝ) < Q p j := by exact_mod_cast Q_pos hp
  set v : ℕ → ℝ := fun u => ((t : ℝ) + (u : ℝ) / Q p j) / T p j - θ j with hv
  have hmono : ∀ u w : ℕ, u ≤ w → v u ≤ v w := by
    intro u w huw
    rw [hv]
    simp only
    have h3 : (u : ℝ) / Q p j ≤ (w : ℝ) / Q p j :=
      div_le_div_of_nonneg_right (by exact_mod_cast huw) hQr.le
    have := div_le_div_of_nonneg_right (add_le_add (le_refl (t : ℝ)) h3) hTr.le
    linarith
  have hspread : v y2 - v y1 ≤ 1 / (T p j : ℝ) := by
    rw [hv]
    simp only
    have e1 : ((t : ℝ) + (y2 : ℝ) / Q p j) / T p j - θ j
        - (((t : ℝ) + (y1 : ℝ) / Q p j) / T p j - θ j)
        = ((y2 : ℝ) / Q p j - (y1 : ℝ) / Q p j) / T p j := by ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hTr.le
    have h3 : (y2 : ℝ) / Q p j ≤ 1 := by
      rw [div_le_one hQr]
      exact_mod_cast hy2.le
    have h4 : (0 : ℝ) ≤ (y1 : ℝ) / Q p j := by positivity
    linarith
  unfold adm at a1 a2 ⊢
  change nd (v y1) < r at a1
  change nd (v y2) < r at a2
  change nd (v y) < r
  rw [nd_lt_iff] at a1 a2 ⊢
  obtain ⟨l1, hl1⟩ := a1
  obtain ⟨l2, hl2⟩ := a2
  rw [abs_lt] at hl1 hl2
  have h12 := hmono y1 y2 (le_trans h1 h2)
  have hl : l1 = l2 := by
    have h5 : |((l1 - l2 : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]
      push_cast
      constructor <;> linarith [hl1.1, hl1.2, hl2.1, hl2.2]
    have h6 : |l1 - l2| < 1 := by exact_mod_cast h5
    have h7 := Int.abs_lt_one_iff.mp h6
    omega
  refine ⟨l1, ?_⟩
  rw [abs_lt]
  have h8 := hmono y1 y h1
  have h9 := hmono y y2 h2
  rw [← hl] at hl2
  constructor <;> linarith [hl1.1, hl2.2]

/-- **The finite inequality on every order-connected set.** -/
theorem convex_classes (θ : ℕ → ℝ) (r : ℝ) (p n N q : ℕ) [NeZero q] (hp : 0 < p) (Δ : ℝ)
    (hΔ0 : 0 ≤ Δ)
    (hhalf : ∀ m, n ≤ m → m < N → r + 1 / (T p (m + 1) : ℝ) < 1 / 2)
    (hbig : ∀ m, n ≤ m → m < N → 1 < (r - 1 / (T p (m + 1) : ℝ)) * (T p (m + 1) : ℝ))
    (hne : ∀ m, n ≤ m → m < N → (ball θ r p m).Nonempty)
    (hΔ : ∀ m, n ≤ m → m < N → ∀ w : ZMod q,
      |(q : ℝ) * cls (ball θ r p m) q w / (ball θ r p m).card - 1| ≤ Δ)
    (hbase : ∀ w : ZMod q, (q : ℝ) * cls (ball θ r p n) q w ≤ (1 + Δ) * (ball θ r p n).card)
    (d : ℕ) (hd : n + d ≤ N) (C : Set ℕ) (hC : C.OrdConnected) (z : ZMod q) :
    |(q : ℝ) * cls (sec θ r p (n + d) C) q z - (sec θ r p (n + d) C).card|
      ≤ Δ * (sec θ r p (n + d) C).card + (1 + Δ) * (8 : ℝ) ^ d * (ball θ r p n).card := by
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
    set ε : ℝ := 1 / (T p (m + 1) : ℝ) with hε
    set Qn := Q p (m + 1) with hQn
    set F := ball θ r p m with hF
    set S := sec θ r p (m + 1) C with hS
    have hQ0 : 0 < Qn := Q_pos hp
    have hFlt : ∀ y ∈ F, y < Qn := ball_lt hp m
    have hTn : 0 < T p (m + 1) := T_pos hp
    have hTr : (0 : ℝ) < T p (m + 1) := by exact_mod_cast hTn
    have hhm := hhalf m hnm hdN
    have hbm := hbig m hnm hdN
    have hε0 : 0 ≤ ε := by positivity
    have hεT : ε * (T p (m + 1) : ℝ) = 1 := by
      rw [hε]
      field_simp
    have hsw := sandwich θ r ε p m hp (fun j hj => by
      have h1 : T p (m + 1) ≤ T p j := Nat.pow_le_pow_right hp (by omega)
      exact one_div_le_one_div_of_le hTr (by exact_mod_cast h1)) 1
    have hext : ∀ s : ℝ, ThreePrimesAllBlocksM54.ext θ s p (ball θ r p m) m 1
        = (F ×ˢ J θ s p (m + 1)).image (fun yt => yt.1 + Qn * yt.2) := fun s => rfl
    rw [hext, hext] at hsw
    set D : ℕ → Set ℕ := fun t => {y | y < Qn ∧ y + Qn * t ∈ C ∧ adm θ r p (m + 1) t y} with hD
    have hDc : ∀ t, (D t).OrdConnected := by
      intro t
      refine ⟨fun y1 h1 y2 h2 y hy => ?_⟩
      obtain ⟨_, hC1, a1⟩ := h1
      obtain ⟨hlt2, hC2, a2⟩ := h2
      refine ⟨lt_of_le_of_lt hy.2 hlt2, ?_, adm_convex θ r p (m + 1) t y1 y y2 hp hhm hy.1 hy.2
        hlt2 a1 a2⟩
      exact hC.out hC1 hC2 ⟨Nat.add_le_add_right hy.1 _, Nat.add_le_add_right hy.2 _⟩
    -- the part of `S` with top digit `t`
    set P : ℕ → Finset ℕ := fun t => blk (sec θ r p m (D t)) Qn t with hP
    set I := (J θ (r + ε) p (m + 1)).filter (fun t => (P t).Nonempty) with hI
    have hSP : S = I.biUnion P := by
      ext x
      rw [mem_biUnion]
      constructor
      · intro hx
        rw [hS, mem_sec] at hx
        obtain ⟨hxA, hxC⟩ := hx
        have hx2 := hsw.2 hxA
        obtain ⟨⟨y2, t2⟩, hyt2, h2⟩ := mem_image.mp hx2
        rw [ball, mem_image] at hxA
        obtain ⟨⟨y, t⟩, hyt, h1⟩ := hxA
        rw [mem_filter, mem_product] at hyt
        obtain ⟨⟨hy, _⟩, hH⟩ := hyt
        rw [mem_product] at hyt2
        simp only at h1 h2 hy hH hyt2
        have hylt := hFlt y hy
        have hylt2 := hFlt y2 hyt2.1
        have ht : t2 = t := by
          have h3 := congrArg (fun w => w / Qn) (h2.trans h1.symm)
          simpa only [← hQn, Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt hylt,
            Nat.div_eq_of_lt hylt2, zero_add] using h3
        have hmem : x ∈ P t := by
          rw [hP]
          refine mem_image.mpr ⟨y, mem_sec.mpr ⟨hy, hylt, ?_, ?_⟩, h1⟩
          · rw [← hQn] at h1
            rw [h1]
            exact hxC
          · rw [H, Win, mem_filter] at hH
            exact hH.2
        refine ⟨t, ?_, hmem⟩
        rw [hI, mem_filter]
        exact ⟨ht ▸ hyt2.2, ⟨x, hmem⟩⟩
      · rintro ⟨t, ht, hx⟩
        rw [hI, mem_filter] at ht
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        rw [mem_sec] at hy
        obtain ⟨hyF, _, hyC, hadm⟩ := hy
        have htT : t < T p (m + 1) := by
          have h1 := ht.1
          rw [J, Win, mem_filter, mem_range] at h1
          exact h1.1
        rw [hS, mem_sec]
        refine ⟨?_, hyC⟩
        rw [ball, mem_image]
        refine ⟨(y, t), ?_, rfl⟩
        rw [mem_filter, mem_product]
        refine ⟨⟨hyF, mem_range.mpr htT⟩, ?_⟩
        rw [H, Win, mem_filter]
        exact ⟨mem_range.mpr htT, hadm⟩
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
    -- complete blocks and the others
    set Good : ℕ → Prop := fun t => t ∈ J θ (r - ε) p (m + 1) ∧
      Qn * t ∈ C ∧ Qn * t + (Qn - 1) ∈ C with hGood
    set K := I.filter Good with hK
    set Ex := I.filter (fun t => ¬ Good t) with hEx
    have hKP : ∀ t ∈ K, P t = blk F Qn t := by
      intro t ht
      rw [hK, mem_filter] at ht
      obtain ⟨_, htJ, hC1, hC2⟩ := ht
      rw [hP]
      simp only
      congr 1
      ext y
      rw [mem_sec]
      refine ⟨fun h => h.1, fun hy => ⟨hy, hFlt y hy, ?_, ?_⟩⟩
      · have hylt := hFlt y hy
        exact hC.out hC1 hC2 ⟨by omega, by omega⟩
      · have h1 := hsw.1 (mem_image.mpr ⟨(y, t), mem_product.mpr ⟨hy, htJ⟩, rfl⟩)
        rw [ball, mem_image] at h1
        obtain ⟨⟨y', t'⟩, hyt, h2⟩ := h1
        rw [mem_filter, mem_product] at hyt
        obtain ⟨⟨hy', _⟩, hH⟩ := hyt
        simp only at h2 hy' hH
        rw [← hQn] at h2
        have hylt := hFlt y hy
        have hylt' := hFlt y' hy'
        have ht' : t' = t := by
          have h3 := congrArg (fun w => w / Qn) h2
          simpa only [Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt hylt,
            Nat.div_eq_of_lt hylt', zero_add] using h3
        have hyy : y' = y := by
          rw [ht'] at h2
          omega
        rw [H, Win, mem_filter, ht', hyy] at hH
        exact hH.2
    have hsubJ : J θ (r - ε) p (m + 1) ⊆ J θ (r + ε) p (m + 1) := by
      intro t ht
      rw [J, Win, mem_filter] at ht ⊢
      exact ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩
    have hEx8 : Ex.card ≤ 8 := by
      have h1 : (J θ (r + ε) p (m + 1) \ J θ (r - ε) p (m + 1)).card ≤ 6 := by
        have hpos : 1 < (r + ε) * (T p (m + 1) : ℝ) :=
          lt_of_lt_of_le hbm (mul_le_mul_of_nonneg_right (by linarith) hTr.le)
        have h2 := (card_Win_bounds (N := T p (m + 1)) (r := r + ε) (θ := θ (m + 1)) (s := 0) hTn
          hhm hpos).2
        have h3 := (card_Win_bounds (N := T p (m + 1)) (r := r - ε) (θ := θ (m + 1)) (s := 0) hTn
          (by linarith) hbm).1
        have h4 : ((J θ (r + ε) p (m + 1)).card : ℝ) ≤ (J θ (r - ε) p (m + 1)).card + 6 := by
          unfold J
          have e1 : 2 * (r + ε) * (T p (m + 1) : ℝ) = 2 * (r - ε) * (T p (m + 1) : ℝ) + 4 := by
            linear_combination 4 * hεT
          linarith
        have h5 : (J θ (r + ε) p (m + 1)).card ≤ (J θ (r - ε) p (m + 1)).card + 6 := by
          exact_mod_cast h4
        rw [card_sdiff_of_subset hsubJ]
        omega
      set Cut := I.filter (fun t => t ∈ J θ (r - ε) p (m + 1) ∧ ¬ Good t) with hCut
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
          have c1 : x1 < Qn * t :=
            lt_of_lt_of_le b1.2.1 (Nat.mul_le_mul_left _ hlo)
          have c2 : Qn * (t + 1) ≤ x2 :=
            le_trans (Nat.mul_le_mul_left _ hhi) b2.1
          have c3 : Qn * (t + 1) = Qn * t + Qn := by rw [Nat.mul_add, mul_one]
          rw [hCut, mem_filter] at ht
          refine ht.2.2 ⟨ht.2.1, ?_, ?_⟩
          · exact hC.out b1.2.2 b2.2.2 ⟨c1.le, by omega⟩
          · exact hC.out b1.2.2 b2.2.2 ⟨by omega, by omega⟩
        exact le_trans (card_le_card hsub) card_le_two
      have h6 : Ex ⊆ (J θ (r + ε) p (m + 1) \ J θ (r - ε) p (m + 1)) ∪ Cut := by
        intro t ht
        rw [hEx, mem_filter] at ht
        rw [mem_union]
        by_cases h : t ∈ J θ (r - ε) p (m + 1)
        · right
          rw [hCut, mem_filter]
          exact ⟨ht.1, h, ht.2⟩
        · left
          have h7 := ht.1
          rw [hI, mem_filter] at h7
          exact mem_sdiff.mpr ⟨h7.1, h⟩
      refine le_trans (card_le_card h6) (le_trans (card_union_le _ _) ?_)
      omega
    -- the sum over the top digits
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
        ≤ Δ * (P t).card + (1 + Δ) * (8 : ℝ) ^ d * a := by
      intro t _
      have h1 := ih (by omega) (D t) (hDc t) (z - (Qn * t : ℕ))
      rw [hP]
      simp only
      rw [cls_blk, card_blk]
      exact h1
    have hmain : |(q : ℝ) * cls S q z - S.card|
        ≤ Δ * S.card + (Ex.card : ℝ) * ((1 + Δ) * (8 : ℝ) ^ d * a) := by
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
    have h8 : (Ex.card : ℝ) ≤ 8 := by exact_mod_cast hEx8
    have h9 : 0 ≤ (1 + Δ) * (8 : ℝ) ^ d * a :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by norm_num) _)) ha0
    refine le_trans (mul_le_mul_of_nonneg_right h8 h9) (le_of_eq ?_)
    rw [pow_succ]
    ring

/-! ### Ranges -/

lemma sq_div_log_mono (n m : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m) :
    (n : ℝ) ^ 2 / log n ≤ (m : ℝ) ^ 2 / log m := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hn0 : (0 : ℝ) < n := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hln : 0 < log n := log_pos (by linarith)
  have hlm : 0 < log m := log_pos (by linarith)
  rw [div_le_div_iff₀ hln hlm]
  have h1 : log m ≤ log n + ((m : ℝ) / n - 1) := by
    have h2 := log_le_sub_one_of_pos (div_pos hm0 hn0)
    rw [log_div hm0.ne' hn0.ne'] at h2
    linarith
  have h3 : (1 : ℝ) / 2 ≤ log n := by
    have h4 := one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
    have h5 := log_le_log two_pos hnr
    have e0 : (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    linarith
  have h6 : (m : ℝ) / n - 1 = (m - n) / n := by
    field_simp
  have h7 : (n : ℝ) ^ 2 * log m ≤ (n : ℝ) ^ 2 * log n + n * (m - n) := by
    have h8 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ))
    have e1 : (n : ℝ) ^ 2 * (log n + ((m : ℝ) / n - 1))
        = (n : ℝ) ^ 2 * log n + n * (m - n) := by
      rw [h6]
      field_simp
    linarith
  have h9 : (n : ℝ) * (m - n) ≤ ((m : ℝ) ^ 2 - n ^ 2) * log n := by
    have h10 : 0 ≤ (m : ℝ) - n := by linarith
    have h11 : (n : ℝ) ≤ (m + n) * log n := by
      have := mul_le_mul (show 2 * (n : ℝ) ≤ m + n by linarith) h3 (by norm_num) (by linarith)
      linarith
    have h12 := mul_le_mul_of_nonneg_left h11 h10
    have e2 : ((m : ℝ) - n) * ((m + n) * log n) = ((m : ℝ) ^ 2 - n ^ 2) * log n := by ring
    have e3 : ((m : ℝ) - n) * n = n * (m - n) := by ring
    linarith
  have e4 : ((m : ℝ) ^ 2 - n ^ 2) * log n = (m : ℝ) ^ 2 * log n - (n : ℝ) ^ 2 * log n := by ring
  linarith

/-- **Short intervals.**  For `log_p q ≤ c n^2 / log n`, every `N ≥ n` and every order-connected
set `C`: the error in each class is `ε` times the number of elements, plus `8 ^ (N - n)` balls of
depth `n`. -/
theorem short_classes {r s0 ρ : ℝ} {p : ℕ} {Θ : (ℕ → ℝ) → Prop}
    (F : Family r s0 ρ p Θ) (c : ℝ) (hc0 : 0 < c) (hc : c < log (1 / ρ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N, n ≤ N → ∀ θ, Θ θ → ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c * (n : ℝ) ^ 2 / log n → ∀ C : Set ℕ, C.OrdConnected → ∀ z : ZMod q,
        |(q : ℝ) * cls (sec θ r p N C) q z - (sec θ r p N C).card|
          ≤ ε * (sec θ r p N C).card + (1 + ε) * (8 : ℝ) ^ (N - n) * (ball θ r p n).card := by
  have hp0 : 0 < p := by
    have := F.two_le
    omega
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp (pointwise_limit F c hc0 hc ε hε)
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp F.large
  filter_upwards [eventually_ge_atTop M0, eventually_ge_atTop M1, eventually_ge_atTop 2]
    with n hn0 hn1 hn2 N hnN θ hθ q _ hcop hq C hC z
  have hclose : ∀ m, n ≤ m → ∀ w : ZMod q,
      |(q : ℝ) * cls (ball θ r p m) q w / (ball θ r p m).card - 1| ≤ ε := by
    intro m hm w
    refine hM0 m (le_trans hn0 hm) θ hθ q hcop (le_trans hq ?_) w
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sq_div_log_mono n m hn2 hm) hc0.le
  have hside : ∀ m, n ≤ m → r + 1 / (T p (m + 1) : ℝ) < 1 / 2
      ∧ 1 < (r - 1 / (T p (m + 1) : ℝ)) * (T p (m + 1) : ℝ) := by
    intro m hm
    obtain ⟨h1, h2, _, h4⟩ := hM1 m (le_trans hn1 hm)
    refine ⟨h2, ?_⟩
    have h5 := h4 (m + 1) (Nat.lt_succ_self m)
    have hTr : (0 : ℝ) < T p (m + 1) := by exact_mod_cast T_pos hp0
    have e1 : (r - 1 / (T p (m + 1) : ℝ)) * (T p (m + 1) : ℝ) = r * (T p (m + 1) : ℝ) - 1 := by
      field_simp
    rw [e1]
    linarith
  have hbase : ∀ w : ZMod q, (q : ℝ) * cls (ball θ r p n) q w
      ≤ (1 + ε) * (ball θ r p n).card := by
    intro w
    have hc' : (0 : ℝ) < (ball θ r p n).card := by
      exact_mod_cast (F.nonempty θ hθ n).card_pos
    have h1 := (abs_le.mp (hclose n le_rfl w)).2
    have h2 : (q : ℝ) * cls (ball θ r p n) q w / (ball θ r p n).card ≤ 1 + ε := by linarith
    rwa [div_le_iff₀ hc'] at h2
  have h := convex_classes θ r p n N q hp0 ε hε.le (fun m hm _ => (hside m hm).1)
    (fun m hm _ => (hside m hm).2) (fun m _ _ => F.nonempty θ hθ m)
    (fun m hm _ w => hclose m hm w) hbase (N - n) (by omega) C hC z
  rwa [Nat.add_sub_cancel' hnN] at h

/-- **Intervals with at least `p ^ (κ N^2)` elements of the ball.** -/
theorem short_power {r s0 ρ : ℝ} {p : ℕ} {Θ : (ℕ → ℝ) → Prop}
    (F : Family r s0 ρ p Θ) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ θ, Θ θ → ∀ (q : ℕ) [NeZero q],
      Nat.Coprime p q → logb p q ≤ c * (N : ℝ) ^ 2 / log N → ∀ C : Set ℕ, C.OrdConnected →
        (p : ℝ) ^ (κ * (N : ℝ) ^ 2) ≤ (sec θ r p N C).card → ∀ z : ZMod q,
          |(q : ℝ) * cls (sec θ r p N C) q z / (sec θ r p N C).card - 1| ≤ ε := by
  have hp1 : (1 : ℝ) < p := F.one_lt_p
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  have hlam : 0 < log (1 / ρ) := by
    refine log_pos ?_
    rw [lt_div_iff₀ F.rho_pos]
    linarith [F.rho_lt]
  set c1 := log (1 / ρ) / 2 with hc1
  have hc10 : 0 < c1 := by linarith
  -- the depth of the pieces
  set τ : ℝ := κ / 4 with hτ
  have hτ0 : 0 < τ := by linarith
  have hτ1 : τ ≤ 1 / 4 := by linarith
  set σ : ℝ := √τ with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hτ0
  have hσ2 : σ ^ 2 = τ := Real.sq_sqrt hτ0.le
  have hσ1 : σ ≤ 1 / 2 := by
    nlinarith
  refine ⟨c1 * τ, mul_pos hc10 hτ0, fun ε hε => ?_⟩
  set ε1 : ℝ := min (ε / 3) 1 with hε1
  have hε10 : 0 < ε1 := lt_min (by linarith) one_pos
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnat : Tendsto (fun N : ℕ => ⌈σ * (N : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (hcast.const_mul_atTop hσ0)
  have hsc := hnat.eventually (short_classes F c1 hc10 (by linarith) ε1 hε10)
  -- the pieces are negligible
  have hneg : ∀ᶠ N : ℕ in atTop, (1 + ε1) * ((8 : ℝ) ^ N
      * (p : ℝ) ^ ((σ * (N : ℝ) + 1) ^ 2)) ≤ ε / 3 * (p : ℝ) ^ (κ * (N : ℝ) ^ 2) := by
    have hlp : 0 < log p := log_pos hp1
    have hbig : ∀ᶠ N : ℕ in atTop,
        log (6 / ε) + (N : ℝ) * log 8 + log p * (2 * σ * N + 1) ≤ log p * (κ / 2) * (N : ℝ) ^ 2 := by
      set A := |log (6 / ε)| + log 8 + log p * (2 * σ + 1) with hA
      filter_upwards [hcast.eventually_ge_atTop (max 1 (A / (log p * (κ / 2))))] with N hN
      have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
      have hk : 0 < log p * (κ / 2) := mul_pos hlp (by linarith)
      have h2 : A ≤ log p * (κ / 2) * N := by
        have h3 := le_trans (le_max_right _ _) hN
        rw [div_le_iff₀ hk] at h3
        linarith
      have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ N)
      have h5 : log (6 / ε) + (N : ℝ) * log 8 + log p * (2 * σ * N + 1) ≤ A * N := by
        have h6 : log (6 / ε) ≤ |log (6 / ε)| * N :=
          le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hN1)
        have h7 : log p * (2 * σ * N + 1) ≤ log p * (2 * σ + 1) * N := by
          have h8 : 2 * σ * N + 1 ≤ (2 * σ + 1) * N := by
            have e1 : (2 * σ + 1) * (N : ℝ) = 2 * σ * N + N := by ring
            linarith
          have := mul_le_mul_of_nonneg_left h8 hlp.le
          have e2 : log p * ((2 * σ + 1) * (N : ℝ)) = log p * (2 * σ + 1) * N := by ring
          linarith
        have e3 : A * (N : ℝ)
            = |log (6 / ε)| * N + N * log 8 + log p * (2 * σ + 1) * N := by
          rw [hA]
          ring
        linarith
      have e4 : log p * (κ / 2) * (N : ℝ) * N = log p * (κ / 2) * (N : ℝ) ^ 2 := by ring
      linarith
    filter_upwards [hbig] with N hN
    have h8 : (0 : ℝ) < 8 := by norm_num
    have h6ε : 0 < 6 / ε := div_pos (by norm_num) hε
    have h1 : (1 + ε1) ≤ 2 := by
      have : ε1 ≤ 1 := min_le_right _ _
      linarith
    have h2 : (6 / ε) * ((8 : ℝ) ^ N * (p : ℝ) ^ ((σ * (N : ℝ) + 1) ^ 2))
        ≤ (p : ℝ) ^ (κ * (N : ℝ) ^ 2) := by
      have e1 : (8 : ℝ) ^ N = exp (N * log 8) := by rw [exp_nat_mul, exp_log h8]
      have e2 : (6 / ε) = exp (log (6 / ε)) := (exp_log h6ε).symm
      rw [e1, rpow_def_of_pos hp0r, rpow_def_of_pos hp0r]
      conv_lhs => rw [e2]
      rw [← exp_add, ← exp_add]
      refine exp_le_exp.mpr ?_
      have e3 : log p * ((σ * (N : ℝ) + 1) ^ 2)
          = log p * (κ / 4) * (N : ℝ) ^ 2 + log p * (2 * σ * N + 1) := by
        have e4 : (σ * (N : ℝ) + 1) ^ 2 = σ ^ 2 * (N : ℝ) ^ 2 + (2 * σ * N + 1) := by ring
        rw [e4, hσ2, hτ]
        ring
      have h3 : 0 ≤ log p * (κ / 4) * (N : ℝ) ^ 2 :=
        mul_nonneg (mul_nonneg hlp.le (by linarith)) (sq_nonneg _)
      have e5 : log p * (κ * (N : ℝ) ^ 2)
          = log p * (κ / 2) * (N : ℝ) ^ 2 + 2 * (log p * (κ / 4) * (N : ℝ) ^ 2) := by ring
      linarith
    set w := (8 : ℝ) ^ N * (p : ℝ) ^ ((σ * (N : ℝ) + 1) ^ 2) with hw
    have hw0 : 0 ≤ w := mul_nonneg (pow_nonneg h8.le _) (rpow_nonneg hp0r.le _)
    have h4 : (1 + ε1) * w ≤ 2 * w := mul_le_mul_of_nonneg_right h1 hw0
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ε / 3 by linarith)
    have e6 : ε / 3 * (6 / ε * w) = 2 * w := by
      have : ε ≠ 0 := hε.ne'
      field_simp
      ring
    linarith
  have hlogs : ∀ᶠ N : ℕ in atTop, 2 ≤ ⌈σ * (N : ℝ)⌉₊ ∧ ⌈σ * (N : ℝ)⌉₊ ≤ N := by
    filter_upwards [hnat.eventually_ge_atTop 2, eventually_ge_atTop 2] with N h1 h2
    refine ⟨h1, Nat.ceil_le.mpr ?_⟩
    have := mul_le_mul_of_nonneg_right hσ1 (Nat.cast_nonneg (α := ℝ) N)
    have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  filter_upwards [hsc, hneg, hlogs] with N hN hNneg hNn θ hθ q _ hcop hq C hC hS z
  set n := ⌈σ * (N : ℝ)⌉₊ with hn
  obtain ⟨hn2, hnN⟩ := hNn
  have hnge : σ * N ≤ (n : ℝ) := Nat.le_ceil _
  have hnle : (n : ℝ) ≤ σ * N + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hσ0.le (Nat.cast_nonneg _))).le
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hlogn : 0 < log n := log_pos (by linarith)
  have hq' : logb p q ≤ c1 * (n : ℝ) ^ 2 / log n := by
    refine le_trans hq ?_
    have h1 : c1 * τ * (N : ℝ) ^ 2 ≤ c1 * (n : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (mul_nonneg hσ0.le (Nat.cast_nonneg N)) hnge 2
      have e1 : (σ * (N : ℝ)) ^ 2 = τ * (N : ℝ) ^ 2 := by
        rw [mul_pow, hσ2]
      have := mul_le_mul_of_nonneg_left h2 hc10.le
      have e2 : c1 * (σ * (N : ℝ)) ^ 2 = c1 * τ * (N : ℝ) ^ 2 := by
        rw [e1]
        ring
      linarith
    have h3 : log n ≤ log N := log_le_log (by linarith) hNr
    exact div_le_div₀ (mul_nonneg hc10.le (sq_nonneg _)) h1 hlogn h3
  have h := hN N hnN θ hθ q hcop hq' C hC z
  set S := sec θ r p N C with hSdef
  have hScard : (0 : ℝ) < S.card := lt_of_lt_of_le (rpow_pos_of_pos hp0r _) hS
  have hpieces : (1 + ε1) * (8 : ℝ) ^ (N - n) * (ball θ r p n).card ≤ ε / 3 * S.card := by
    have h1 : ((ball θ r p n).card : ℝ) ≤ (p : ℝ) ^ ((σ * (N : ℝ) + 1) ^ 2) := by
      have h2 : (ball θ r p n).card ≤ p ^ (n ^ 2) := by
        have h3 : ball θ r p n ⊆ range (p ^ (n ^ 2)) :=
          fun x hx => mem_range.mpr (ball_lt_pow (by have := F.two_le; omega) hx)
        simpa using card_le_card h3
      have h4 : ((ball θ r p n).card : ℝ) ≤ (p : ℝ) ^ (n ^ 2) := by exact_mod_cast h2
      refine le_trans h4 ?_
      rw [← rpow_natCast (p : ℝ) (n ^ 2)]
      refine rpow_le_rpow_of_exponent_le hp1.le ?_
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnle 2
    have h5 : (8 : ℝ) ^ (N - n) ≤ (8 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have h6 := mul_le_mul h5 h1 (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1 + ε1 by linarith)
    have h8 := mul_le_mul_of_nonneg_left hS (show 0 ≤ ε / 3 by linarith)
    have e1 : (1 + ε1) * (8 : ℝ) ^ (N - n) * (ball θ r p n).card
        = (1 + ε1) * ((8 : ℝ) ^ (N - n) * (ball θ r p n).card) := by ring
    linarith
  have htot : |(q : ℝ) * cls S q z - S.card| ≤ ε * S.card := by
    refine le_trans h (le_trans (add_le_add le_rfl hpieces) ?_)
    have h1 : ε1 ≤ ε / 3 := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hScard.le
    have h3 : 0 ≤ ε / 3 * (S.card : ℝ) := mul_nonneg (by linarith) hScard.le
    have e1 : ε * (S.card : ℝ) = 3 * (ε / 3 * S.card) := by ring
    linarith
  have e2 : (q : ℝ) * cls S q z / S.card - 1 = ((q : ℝ) * cls S q z - S.card) / S.card := by
    field_simp
  rw [e2, abs_div, abs_of_pos hScard, div_le_iff₀ hScard]
  exact htot

end ThreePrimesShortM68
