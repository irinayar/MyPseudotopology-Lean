import LeanCheck.ThreePrimesPointwiseM66

/-!
# ThreePrimesIntervalsM67: every residue class on intervals

The ball of depth `n + 1` is, apart from a bounded number of incomplete blocks, a disjoint union of
translates of the ball of depth `n`.  So if every residue class of the ball of depth `n` has its
share up to the relative error `Δ`, then on every interval which contains `k ≥ 1` complete blocks
every class of the ball of depth `n + 1` has its share up to `Δ + 8 (1 + Δ) / k`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesIntervalsM67

open Finset ThreePrimesAllBlocksM54 ThreePrimesSegmentsM56 ThreePrimesHolderM65
  ThreePrimesPointwiseM66
open scoped Classical

/-- the translate of the lower ball by `Q t` -/
def blk (F : Finset ℕ) (Qn t : ℕ) : Finset ℕ := F.image (fun y => y + Qn * t)

lemma card_blk (F : Finset ℕ) (Qn t : ℕ) : (blk F Qn t).card = F.card :=
  card_image_of_injective _ (add_left_injective _)

lemma cls_blk (F : Finset ℕ) (Qn t q : ℕ) (z : ZMod q) :
    cls (blk F Qn t) q z = cls F q (z - (Qn * t : ℕ)) := by
  unfold cls blk
  rw [filter_image, card_image_of_injective _ (add_left_injective _)]
  congr 1
  refine filter_congr (fun y _ => ?_)
  rw [Nat.cast_add]
  exact eq_sub_iff_add_eq.symm

lemma blk_disjoint (F : Finset ℕ) (Qn : ℕ) (hQ : 0 < Qn) (hF : ∀ y ∈ F, y < Qn) (K : Finset ℕ) :
    (K : Set ℕ).PairwiseDisjoint (blk F Qn) := by
  intro s _ t _ hst
  rw [Function.onFun, disjoint_left]
  intro x hs ht
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
  obtain ⟨y', hy', h⟩ := mem_image.mp ht
  have h1 := congrArg (fun w => w / Qn) h
  simp only [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt (hF y hy),
    Nat.div_eq_of_lt (hF y' hy'), zero_add] at h1
  exact hst h1.symm

/-- **Every residue class on an interval.** -/
theorem interval_classes (θ : ℕ → ℝ) (r : ℝ) (p n q lo hi : ℕ) [NeZero q] (hp : 0 < p)
    (hhalf : r + 1 / (T p (n + 1) : ℝ) < 1 / 2)
    (hbig : 1 < (r - 1 / (T p (n + 1) : ℝ)) * (T p (n + 1) : ℝ))
    (hne : (ball θ r p n).Nonempty) (Δ : ℝ)
    (hΔ : ∀ w : ZMod q, |(q : ℝ) * cls (ball θ r p n) q w / (ball θ r p n).card - 1| ≤ Δ)
    (K : Finset ℕ)
    (hK : K = (J θ (r - 1 / (T p (n + 1) : ℝ)) p (n + 1)).filter
      (fun t => lo ≤ Q p (n + 1) * t ∧ Q p (n + 1) * (t + 1) ≤ hi))
    (hk : 0 < K.card) (z : ZMod q) :
    |(q : ℝ) * cls ((ball θ r p (n + 1)).filter (fun x => lo ≤ x ∧ x < hi)) q z
        / ((ball θ r p (n + 1)).filter (fun x => lo ≤ x ∧ x < hi)).card - 1|
      ≤ Δ + 8 * (1 + Δ) / K.card := by
  set ε : ℝ := 1 / (T p (n + 1) : ℝ) with hε
  set Qn := Q p (n + 1) with hQn
  set F := ball θ r p n with hF
  set S := (ball θ r p (n + 1)).filter (fun x => lo ≤ x ∧ x < hi) with hS
  have hQ0 : 0 < Qn := Q_pos hp
  have hFlt : ∀ y ∈ F, y < Qn := ball_lt hp n
  have hTn : 0 < T p (n + 1) := T_pos hp
  have hTr : (0 : ℝ) < T p (n + 1) := by exact_mod_cast hTn
  have hε0 : 0 ≤ ε := by positivity
  have hεT : ε * (T p (n + 1) : ℝ) = 1 := by
    rw [hε]
    field_simp
  have hsw := sandwich θ r ε p n hp (fun j hj => by
    have h1 : T p (n + 1) ≤ T p j := Nat.pow_le_pow_right hp (by omega)
    exact one_div_le_one_div_of_le hTr (by exact_mod_cast h1)) 1
  have hext : ∀ s : ℝ, ThreePrimesAllBlocksM54.ext θ s p (ball θ r p n) n 1
      = (F ×ˢ J θ s p (n + 1)).image (fun yt => yt.1 + Qn * yt.2) := fun s => rfl
  rw [hext, hext] at hsw
  -- complete blocks lie in the set
  set U := K.biUnion (blk F Qn) with hU
  have hUS : U ⊆ S := by
    intro x hx
    obtain ⟨t, ht, hx'⟩ := mem_biUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    rw [hK, mem_filter] at ht
    obtain ⟨htJ, hlo, hhi⟩ := ht
    rw [hS, mem_filter]
    refine ⟨hsw.1 (mem_image.mpr ⟨(y, t), mem_product.mpr ⟨hy, htJ⟩, rfl⟩), ?_, ?_⟩
    · exact le_trans hlo (Nat.le_add_left _ _)
    · have := hFlt y hy
      rw [Nat.mul_add, mul_one] at hhi
      omega
  -- the set lies in the complete blocks and at most eight others
  set Ex := (J θ (r + ε) p (n + 1) \ J θ (r - ε) p (n + 1)) ∪ {lo / Qn, (hi - 1) / Qn} with hEx
  have hSV : S ⊆ (K ∪ Ex).biUnion (blk F Qn) := by
    intro x hx
    rw [hS, mem_filter] at hx
    obtain ⟨hxA, hlo, hhi⟩ := hx
    obtain ⟨⟨y, t⟩, hyt, rfl⟩ := mem_image.mp (hsw.2 hxA)
    rw [mem_product] at hyt
    obtain ⟨hy, htJ⟩ := hyt
    simp only at hlo hhi hy htJ ⊢
    have hylt := hFlt y hy
    refine mem_biUnion.mpr ⟨t, ?_, mem_image.mpr ⟨y, hy, rfl⟩⟩
    rw [mem_union]
    by_cases h1 : t ∈ J θ (r - ε) p (n + 1)
    swap
    · right
      rw [hEx, mem_union]
      exact Or.inl (mem_sdiff.mpr ⟨htJ, h1⟩)
    have hmul : Qn * (t + 1) = Qn * t + Qn := by rw [Nat.mul_add, mul_one]
    by_cases h2 : Qn * t < lo
    · right
      rw [hEx, mem_union, mem_insert]
      refine Or.inr (Or.inl ?_)
      exact (Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
        (by rw [Nat.mul_comm, hmul]; omega)).symm
    by_cases h3 : hi < Qn * (t + 1)
    · right
      rw [hEx, mem_union, mem_insert, mem_singleton]
      refine Or.inr (Or.inr ?_)
      exact (Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
        (by rw [Nat.mul_comm]; omega)).symm
    left
    rw [hK, mem_filter]
    exact ⟨h1, by omega, by omega⟩
  have hsubJ : J θ (r - ε) p (n + 1) ⊆ J θ (r + ε) p (n + 1) := by
    intro t ht
    rw [J, Win, mem_filter] at ht ⊢
    exact ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩
  have hEx8 : Ex.card ≤ 8 := by
    have h1 : (J θ (r + ε) p (n + 1) \ J θ (r - ε) p (n + 1)).card ≤ 6 := by
      have hpos : 1 < (r + ε) * (T p (n + 1) : ℝ) :=
        lt_of_lt_of_le hbig (mul_le_mul_of_nonneg_right (by linarith) hTr.le)
      have h2 := (card_Win_bounds (N := T p (n + 1)) (r := r + ε) (θ := θ (n + 1)) (s := 0) hTn
        hhalf hpos).2
      have h3 := (card_Win_bounds (N := T p (n + 1)) (r := r - ε) (θ := θ (n + 1)) (s := 0) hTn
        (by linarith) hbig).1
      have h4 : ((J θ (r + ε) p (n + 1)).card : ℝ) ≤ (J θ (r - ε) p (n + 1)).card + 6 := by
        unfold J
        have e1 : 2 * (r + ε) * (T p (n + 1) : ℝ) = 2 * (r - ε) * (T p (n + 1) : ℝ) + 4 := by
          linear_combination 4 * hεT
        linarith
      have h5 : (J θ (r + ε) p (n + 1)).card ≤ (J θ (r - ε) p (n + 1)).card + 6 := by
        exact_mod_cast h4
      rw [card_sdiff_of_subset hsubJ]
      omega
    have h6 : ({lo / Qn, (hi - 1) / Qn} : Finset ℕ).card ≤ 2 := card_le_two
    refine le_trans (card_union_le _ _) ?_
    omega
  -- counting
  have hdis : ∀ L : Finset ℕ, (L : Set ℕ).PairwiseDisjoint (blk F Qn) :=
    fun L => blk_disjoint F Qn hQ0 hFlt L
  have hcard : ∀ L : Finset ℕ, (L.biUnion (blk F Qn)).card = L.card * F.card := by
    intro L
    rw [card_biUnion (hdis L), sum_congr rfl (fun t _ => card_blk F Qn t), sum_const, smul_eq_mul]
  have hcls : ∀ L : Finset ℕ, cls (L.biUnion (blk F Qn)) q z
      = ∑ t ∈ L, cls F q (z - (Qn * t : ℕ)) := by
    intro L
    unfold cls
    rw [filter_biUnion, card_biUnion]
    · exact sum_congr rfl (fun t _ => cls_blk F Qn t q z)
    · intro s hs t ht hst
      exact disjoint_filter_filter (hdis L hs ht hst)
  have ha : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hΔ0 : 0 ≤ Δ := le_trans (abs_nonneg _) (hΔ 0)
  set a : ℝ := (F.card : ℝ) with haa
  have hone : ∀ w : ZMod q, (1 - Δ) * a ≤ q * cls F q w ∧ q * cls F q w ≤ (1 + Δ) * a := by
    intro w
    have h1 := abs_le.mp (hΔ w)
    have e1 : (q : ℝ) * cls F q w = (q : ℝ) * cls F q w / a * a := by
      field_simp
    constructor
    · rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith [h1.1]) ha.le
    · rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith [h1.2]) ha.le
  set k : ℝ := (K.card : ℝ) with hkk
  have hk0 : (0 : ℝ) < k := by
    rw [hkk]
    exact_mod_cast hk
  have hSlow : k * a ≤ S.card := by
    have h1 := card_le_card hUS
    rw [hU, hcard] at h1
    rw [hkk, haa]
    exact_mod_cast h1
  have hKE : ((K ∪ Ex).card : ℝ) ≤ k + 8 := by
    have h1 := card_union_le K Ex
    have h2 : (K ∪ Ex).card ≤ K.card + 8 := by omega
    rw [hkk]
    exact_mod_cast h2
  have hSup : (S.card : ℝ) ≤ (k + 8) * a := by
    have h1 := card_le_card hSV
    rw [hcard] at h1
    have h2 : (S.card : ℝ) ≤ ((K ∪ Ex).card : ℝ) * a := by
      rw [haa]
      exact_mod_cast h1
    exact le_trans h2 (mul_le_mul_of_nonneg_right hKE ha.le)
  have hClow : k * ((1 - Δ) * a) ≤ q * cls S q z := by
    have h1 := cls_mono hUS q z
    rw [hU, hcls] at h1
    have h2 : (∑ t ∈ K, (cls F q (z - (Qn * t : ℕ)) : ℝ)) ≤ cls S q z := by exact_mod_cast h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hq.le)
    rw [mul_sum, hkk, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun t _ => (hone _).1)
  have hCup : q * cls S q z ≤ (k + 8) * ((1 + Δ) * a) := by
    have h1 := cls_mono hSV q z
    rw [hcls] at h1
    have h2 : (cls S q z : ℝ) ≤ ∑ t ∈ K ∪ Ex, (cls F q (z - (Qn * t : ℕ)) : ℝ) := by
      exact_mod_cast h1
    refine le_trans (mul_le_mul_of_nonneg_left h2 hq.le) ?_
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun t _ => (hone _).2)) ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hKE (mul_nonneg (by linarith) ha.le)
  have hScard : (0 : ℝ) < S.card := lt_of_lt_of_le (mul_pos hk0 ha) hSlow
  set c : ℝ := (S.card : ℝ) with hc
  set V : ℝ := (q : ℝ) * cls S q z / c with hV
  have hV0 : 0 ≤ V := div_nonneg (mul_nonneg hq.le (Nat.cast_nonneg _)) hScard.le
  have hVc : (q : ℝ) * cls S q z = V * c := by
    rw [hV]
    field_simp
  have hup : V * k ≤ (1 + Δ) * (k + 8) := by
    have h1 : V * (k * a) ≤ V * c := mul_le_mul_of_nonneg_left hSlow hV0
    have h2 : (V * k) * a ≤ ((1 + Δ) * (k + 8)) * a := by
      have e1 : V * (k * a) = V * k * a := by ring
      have e2 : (k + 8) * ((1 + Δ) * a) = (1 + Δ) * (k + 8) * a := by ring
      linarith
    exact le_of_mul_le_mul_right h2 ha
  have hlow : (1 - Δ) * k ≤ V * (k + 8) := by
    have h1 : V * c ≤ V * ((k + 8) * a) := mul_le_mul_of_nonneg_left hSup hV0
    have h2 : ((1 - Δ) * k) * a ≤ (V * (k + 8)) * a := by
      have e1 : V * ((k + 8) * a) = V * (k + 8) * a := by ring
      have e2 : k * ((1 - Δ) * a) = (1 - Δ) * k * a := by ring
      linarith
    exact le_of_mul_le_mul_right h2 ha
  have hw : 8 * (1 + Δ) / k * k = 8 * (1 + Δ) := by field_simp
  have hw0 : 0 ≤ 8 * (1 + Δ) / k := div_nonneg (by linarith) hk0.le
  set w : ℝ := 8 * (1 + Δ) / k with hwdef
  rw [abs_le]
  constructor
  · -- `V ≥ 1 - Δ - w`
    have h1 : (1 - Δ - w) * (k + 8) ≤ (1 - Δ) * k := by
      have e1 : (1 - Δ - w) * (k + 8) = (1 - Δ) * k + 8 * (1 - Δ) - w * k - 8 * w := by ring
      linarith
    have h2 := le_of_mul_le_mul_right (le_trans h1 hlow) (by linarith : (0 : ℝ) < k + 8)
    linarith
  · have h1 : V * k ≤ (1 + Δ + w) * k := by
      have e1 : (1 + Δ + w) * k = (1 + Δ) * k + w * k := by ring
      have e2 : (1 + Δ) * (k + 8) = (1 + Δ) * k + 8 * (1 + Δ) := by ring
      linarith
    have h2 := le_of_mul_le_mul_right h1 hk0
    linarith

end ThreePrimesIntervalsM67
