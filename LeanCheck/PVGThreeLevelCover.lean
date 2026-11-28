import LeanCheck.PVGThreeCover
import LeanCheck.PVGThreeLevelBase

/-!
# PVGthree: coverings by levels and a generic obstruction

This new module formalizes the neighbourhood construction behind Theorem 4.21.
Levels start at one, as in the article; construction indices remain zero based.
The abstract predicate `good` permits reuse for the tail condition of Theorem 4.23.
-/

open Filter Topology Set
open scoped Pointwise

namespace PVG
namespace Three
open Two Q95 Lac

/-- The positions detected at the `r`-th accuracy. -/
noncomputable def badPositions (P : ℕ → Finset ℕ) (x : ℝ) (r c : ℕ) : Finset ℕ := by
  classical
  exact (P c).filter fun p => ((4 : ℝ) ^ (r + 1))⁻¹ ≤ dint (x / 2 ^ (p + 1))


/-- The topology obstruction, parametrized by the goodness assigned to each level. -/
theorem not_rig_of_level_scheme (L : ℕ → ℕ) (P : ℕ → Finset ℕ)
    (good : ℕ → ℕ → Finset ℕ → Prop)
    (hsep : ∀ c c' : ℕ, ∀ p ∈ P c, ∀ q ∈ P c', p < q → p + 2 ≤ q)
    (hinc : ∀ c c' : ℕ, c < c' → ∀ p ∈ P c, ∀ q ∈ P c', p < q)
    (hout : ∀ g : ℕ, ∀ᶠ c in atTop, ∀ p ∈ P c, Out L g p)
    (hcov : ∀ᶠ c in atTop, ¬ LevelCov (good c) 0 c (P c))
    (hgood_dilate : ∀ a : ℝ, InA (dyseq L) sT a → ∀ r : ℕ,
      ∀ᶠ c in atTop, ∀ n : ℕ,
        good c (r + 1) (badPositions P (a * sT n) (r + 1) c)) :
    ¬ Rig (dyseq L) := by
  classical
  intro hrig
  set B : ℝ → ℕ → ℕ → Finset ℕ := fun x r c =>
    badPositions P x r c with hB
  set Vr : ℕ → Set ℝ := fun r => {x | ∀ c, LevelCov (good c) r c (B x r c)} with hVr
  have hmemB : ∀ x r c p, p ∈ B x r c ↔ p ∈ P c ∧ ((4 : ℝ) ^ (r + 1))⁻¹ ≤ dint (x / 2 ^ (p + 1)) := by
    intro x r c p
    rw [hB]
    exact Finset.mem_filter
  have h4pos : ∀ r : ℕ, (0 : ℝ) < ((4 : ℝ) ^ (r + 1))⁻¹ := fun r => by positivity
  have h4anti : ∀ a b : ℕ, a ≤ b → ((4 : ℝ) ^ (b + 1))⁻¹ ≤ ((4 : ℝ) ^ (a + 1))⁻¹ := fun a b hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h4half : ∀ r : ℕ, 2 * ((4 : ℝ) ^ (r + 1 + 1))⁻¹ ≤ ((4 : ℝ) ^ (r + 1))⁻¹ := by
    intro r
    have h1 := h4pos r
    have e : ((4 : ℝ) ^ (r + 1 + 1))⁻¹ = ((4 : ℝ) ^ (r + 1))⁻¹ / 4 := by
      rw [pow_succ (4 : ℝ) (r + 1), mul_inv]
      ring
    rw [e]
    linarith
  -- the filter basis
  have hVmono : ∀ a b : ℕ, a ≤ b → Vr b ⊆ Vr a := by
    intro a b hab x hx c
    refine levelCov_mono hab ?_ (hx c)
    intro p hp
    obtain ⟨h1, h2⟩ := (hmemB _ _ _ _).1 hp
    exact (hmemB _ _ _ _).2 ⟨h1, (h4anti a b hab).trans h2⟩
  have hempty : ∀ x r c, (∀ p ∈ P c, dint (x / 2 ^ (p + 1)) < ((4 : ℝ) ^ (r + 1))⁻¹) →
      LevelCov (good c) r c (B x r c) := by
    intro x r c hx
    have : B x r c = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨h1, h2⟩ := (hmemB _ _ _ _).1 hp
      exact absurd h2 (not_le.2 (hx p h1))
    rw [this]
    exact levelCov_empty _ _ _
  have hsum : ∀ (x y z : ℝ) (r c : ℕ), (∀ u : ℝ, dint (z / u) ≤ dint (x / u) + dint (y / u)) →
      ∀ p ∈ B z r c, p ∈ B x (r + 1) c ∪ B y (r + 1) c := by
    intro x y z r c hz p hp
    obtain ⟨h1, h2⟩ := (hmemB _ _ _ _).1 hp
    rw [Finset.mem_union, hmemB, hmemB]
    by_contra hc
    push Not at hc
    have ha := hc.1 h1
    have hb := hc.2 h1
    have := hz (2 ^ (p + 1))
    have := h4half r
    linarith
  have h0mem : ∀ r, (0 : ℝ) ∈ Vr r := by
    intro r c
    refine hempty _ _ _ fun p _ => ?_
    rw [zero_div]
    exact lt_of_le_of_lt ((dint_le_abs _).trans (by simp)) (h4pos r)
  have hneg : ∀ r, ∀ x ∈ Vr r, -x ∈ Vr r := by
    intro r x hx c
    have : B (-x) r c = B x r c := by
      ext p
      rw [hmemB, hmemB, neg_div, dint_neg]
    rw [this]
    exact hx c
  have hadd : ∀ r, ∀ x ∈ Vr (r + 1), ∀ y ∈ Vr (r + 1), x + y ∈ Vr r := by
    intro r x hx y hy c
    refine levelCov_mono (le_refl r) (hsum x y (x + y) r c fun u => ?_)
      (levelCov_union_step (hx c) (hy c))
    rw [add_div]
    exact dint_add_le' _ _
  let sets : Set (Set ℝ) := range Vr
  let basis : AddGroupFilterBasis ℝ := addGroupFilterBasisOfComm sets ⟨Vr 0, 0, rfl⟩
    (by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨Vr (max a b), ⟨_, rfl⟩, subset_inter (hVmono _ _ (le_max_left _ _)) (hVmono _ _ (le_max_right _ _))⟩)
    (by
      rintro _ ⟨r, rfl⟩
      exact h0mem r)
    (by
      rintro _ ⟨r, rfl⟩
      refine ⟨Vr (r + 1), ⟨_, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact hadd r x hx y hy)
    (by
      rintro _ ⟨r, rfl⟩
      exact ⟨Vr r, ⟨_, rfl⟩, fun x hx => hneg r x hx⟩)
  set γ : TopologicalSpace ℝ := basis.topology with hγ
  have hg : @IsTopologicalAddGroup ℝ γ _ := basis.isTopologicalAddGroup
  have hnh : ∀ U : Set ℝ, U ∈ @nhds ℝ γ 0 ↔ ∃ r, Vr r ⊆ U := by
    intro U
    rw [hγ, basis.nhds_zero_hasBasis.mem_iff]
    constructor
    · rintro ⟨V, ⟨r, rfl⟩, hV⟩
      exact ⟨r, hV⟩
    · rintro ⟨r, hr⟩
      exact ⟨Vr r, ⟨r, rfl⟩, hr⟩
  have heu : euclidNhds 0 ≤ @nhds ℝ γ 0 := by
    intro U hU
    obtain ⟨r, hr⟩ := (hnh U).1 hU
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) (h4pos r)) fun x hx => hr fun c => ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    refine hempty _ _ _ fun p _ => lt_of_le_of_lt ((dint_le_abs _).trans ?_) hx
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ (p + 1) by positivity)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ one_le_two)
  have htb : ∀ a : ℝ, InA (dyseq L) sT a → Tb (@nhds ℝ γ 0) (dil a Sset) := by
    intro a ha U hU
    obtain ⟨r, hr⟩ := (hnh U).1 hU
    obtain ⟨c0', hc0'⟩ := eventually_atTop.1 (hgood_dilate a ha r)
    set c0 := c0' + r + 1 with hc0
    have hgood : ∀ c, c0 ≤ c → ∀ n : ℕ,
        good c (r + 1) (B (a * sT n) (r + 1) c) := by
      intro c hc n
      exact hc0' c (by omega) n
    -- the finitely many small blocks are handled by compactness
    set Pf : Finset ℕ := (Finset.range c0).biUnion P with hPf
    obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, ∀ n : ℕ, ∃ n' ∈ R, ∀ p ∈ Pf,
        dint ((a * sT n - a * sT n') / 2 ^ (p + 1)) < ((4 : ℝ) ^ (r + 1))⁻¹ := by
      exact finite_net Pf (fun n => a * sT n) _ (h4pos r)
    set Fp : Finset ℝ := R.image (fun n' => a * sT n') with hFp
    refine ⟨insert 0 (Fp ∪ Fp.image fun y => -y), fun y hy => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hy
    have hmain : ∀ n : ℕ, ∃ n' ∈ R, a * sT n - a * sT n' ∈ Vr r := by
      intro n
      obtain ⟨n', hn', hclose⟩ := hR n
      refine ⟨n', hn', fun c => ?_⟩
      rcases lt_or_ge c c0 with hc | hc
      · exact hempty _ _ _ fun p hp => hclose p (Finset.mem_biUnion.2 ⟨c, Finset.mem_range.2 hc, hp⟩)
      · have hp : LevelCov (good c) r c
            (B (a * sT n) (r + 1) c ∪ B (a * sT n') (r + 1) c) :=
          levelCov_pair (by omega) (hgood c hc n) (hgood c hc n')
        refine levelCov_mono (le_refl r)
          (hsum (a * sT n) (a * sT n') _ r c fun u => ?_) hp
        have e : (a * sT n - a * sT n') / u = a * sT n / u + -(a * sT n' / u) := by ring
        rw [e]
        refine (dint_add_le' _ _).trans ?_
        rw [dint_neg]
    have h0U : (0 : ℝ) ∈ U := hr (h0mem r)
    rcases hs with rfl | ⟨n, hn, rfl | rfl⟩
    · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
      simpa using h0U
    · have e : sS n = sT (n - 1) := by
        show sS n = sS (n - 1 + 1)
        rw [Nat.sub_add_cancel hn]
      obtain ⟨n', hn', h1⟩ := hmain (n - 1)
      refine ⟨a * sT n', Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn')), ?_⟩
      simp only
      rw [e]
      exact hr h1
    · have e : sS n = sT (n - 1) := by
        show sS n = sS (n - 1 + 1)
        rw [Nat.sub_add_cancel hn]
      obtain ⟨n', hn', h1⟩ := hmain (n - 1)
      refine ⟨-(a * sT n'), Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem _ hn'))), ?_⟩
      have h2 : -(a * sT (n - 1) - a * sT n') ∈ U := hr (hneg r _ h1)
      simp only
      rw [e]
      have e2 : a * -sT (n - 1) - -(a * sT n') = -(a * sT (n - 1) - a * sT n') := by ring
      rw [e2]
      exact h2
  -- rigidity fails
  have hW : Vr 1 ∈ @nhds ℝ γ 0 := (hnh _).2 ⟨1, Subset.rfl⟩
  obtain ⟨ε, hε, F, hF⟩ := hrig γ hg heu htb _ hW
  obtain ⟨g, hg'⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div, inv_pow] at hg'
  obtain ⟨c3, hc3⟩ := eventually_atTop.1 ((hout g).and hcov)
  set x : ℕ → ℝ := fun c => ∑ p ∈ P c, (2 : ℝ) ^ p with hx
  have hxU : ∀ c, c3 ≤ c → ∀ k, dint (dyseq L k * x c) ≤ ε := by
    intro c hc k
    rw [dyseq_mul, hx]
    refine (dint_sum_pow (P c) (L k) g fun p hp => ?_).trans hg'.le
    by_contra hcon
    push Not at hcon
    exact (hc3 c hc).1 p hp k hcon.2 hcon.1
  have hcovF : ∀ i : ℕ, ∃ f : F, x (c3 + i) - f.1 ∈ Vr 1 := by
    intro i
    obtain ⟨f, hf, h1⟩ := hF _ (hxU _ (Nat.le_add_right _ _))
    exact ⟨⟨f, hf⟩, h1⟩
  choose f hf using hcovF
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact ⟨a, b, h', he⟩
    · exact ⟨b, a, h', he.symm⟩
  set c := c3 + i with hc
  set c' := c3 + j with hc'
  have hcc : c < c' := by omega
  have hmem : x c' - x c ∈ Vr 0 := by
    have h1 := hf i
    have h2 := hf j
    rw [← heq] at h2
    have e : x c' - x c = (x c' - (f i).1) + -(x c - (f i).1) := by ring
    rw [e]
    exact hadd 0 _ h2 _ (hneg 1 _ h1)
  refine (hc3 c' (by omega)).2 (levelCov_mono (le_refl 0) ?_ (hmem c'))
  intro p hp
  refine (hmemB _ _ _ _).2 ⟨hp, ?_⟩
  have h4 : ((4 : ℝ) ^ (0 + 1))⁻¹ ≤ 1 / 3 := by norm_num
  refine h4.trans ?_
  -- the value at `p` is `1/2` plus two small terms, up to an integer
  set lo := (P c').filter (fun q => q < p) with hlo
  set hi := (P c').filter (fun q => p < q) with hhi
  have hsplit : x c' = (∑ q ∈ lo, (2 : ℝ) ^ q) + 2 ^ p + ∑ q ∈ hi, (2 : ℝ) ^ q := by
    have e1 : P c' = insert p (lo ∪ hi) := by
      ext q
      rw [Finset.mem_insert, Finset.mem_union, hlo, hhi, Finset.mem_filter, Finset.mem_filter]
      constructor
      · intro hq
        rcases lt_trichotomy q p with h' | h' | h'
        exacts [Or.inr (Or.inl ⟨hq, h'⟩), Or.inl h', Or.inr (Or.inr ⟨hq, h'⟩)]
      · rintro (rfl | h' | h')
        exacts [hp, h'.1, h'.1]
    have h5 : p ∉ lo ∪ hi := by
      rw [Finset.mem_union, hlo, hhi, Finset.mem_filter, Finset.mem_filter]
      omega
    have h6 : Disjoint lo hi := Finset.disjoint_left.2 fun q h1 h2 => by
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2
      omega
    show ∑ q ∈ P c', (2 : ℝ) ^ q = _
    conv_lhs => rw [e1]
    rw [Finset.sum_insert h5, Finset.sum_union h6]
    ring
  have hhi_int : (∑ q ∈ hi, (2 : ℝ) ^ q) / 2 ^ (p + 1) = ((∑ q ∈ hi, (2 : ℤ) ^ (q - (p + 1)) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega : p + 1 ≤ q)]
  have hlo_le : (∑ q ∈ lo, (2 : ℝ) ^ q) / 2 ^ (p + 1) ≤ 1 / 6 := by
    have h1 : 3 * ∑ q ∈ lo, 2 ^ q ≤ 2 ^ p := by
      refine three_sum_le lo (fun a ha b hb => hsep c' c' a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1)
        p fun q hq => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      exact hsep c' c' q h1 p hp h2
    have h2 : 3 * (∑ q ∈ lo, (2 : ℝ) ^ q) ≤ 2 ^ p := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity), pow_succ]
    linarith
  have hxc_le : x c / 2 ^ (p + 1) ≤ 1 / 6 := by
    have h1 : 3 * ∑ q ∈ P c, 2 ^ q ≤ 2 ^ p := by
      refine three_sum_le (P c) (fun a ha b hb => hsep c c a ha b hb) p fun q hq => ?_
      exact hsep c c' q hq p hp (hinc c c' hcc q hq p hp)
    have h2 : 3 * x c ≤ 2 ^ p := by
      rw [hx]
      simp only
      exact_mod_cast h1
    rw [div_le_iff₀ (by positivity), pow_succ]
    linarith
  have hhalf : (2 : ℝ) ^ p / 2 ^ (p + 1) = 1 / 2 := by
    rw [pow_succ]
    field_simp
  have hxc0 : 0 ≤ x c / 2 ^ (p + 1) := by rw [hx]; positivity
  have hlo0 : 0 ≤ (∑ q ∈ lo, (2 : ℝ) ^ q) / 2 ^ (p + 1) := by positivity
  have e2 : (x c' - x c) / 2 ^ (p + 1) =
      (1 / 2 + (∑ q ∈ lo, (2 : ℝ) ^ q) / 2 ^ (p + 1) - x c / 2 ^ (p + 1)) -
        ((-(∑ q ∈ hi, (2 : ℤ) ^ (q - (p + 1))) : ℤ) : ℝ) := by
    rw [hsplit, sub_div, add_div, add_div, hhalf, hhi_int]
    push_cast
    ring
  rw [e2, dint_sub_int]
  exact third_le_dint _ (by linarith) (by linarith)



/-- For coefficient dilates, the detected positions are eventually good at every fixed width. -/
lemma goodC_bad_eventually (L : ℕ → ℕ) (hL : StrictMono L) (h : ℕ)
    (P : ℕ → Finset ℕ)
    (hfar : ∀ B : ℕ, ∀ᶠ c in atTop, ∀ p ∈ P c, B ≤ p)
    (a : ℝ) (ha : InA (dyseq L) sT a) (r : ℕ) :
    ∀ᶠ c in atTop, ∀ n : ℕ,
      GoodC L h c (badPositions P (a * sT n) (r + 1) c) := by
  classical
  let B : ℝ → ℕ → ℕ → Finset ℕ := badPositions P
  have hmemB : ∀ x r c p, p ∈ B x r c ↔
      p ∈ P c ∧ ((4 : ℝ) ^ (r + 1))⁻¹ ≤ dint (x / 2 ^ (p + 1)) := by
    intro x r c p
    exact Finset.mem_filter
  set θ : ℝ := ((4 : ℝ) ^ (r + 1 + 1))⁻¹ with hθ
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ha (θ / 2 ^ (h + 1)) (by positivity))
  obtain ⟨c1, hc1⟩ := pow_unbounded_of_one_lt (|a| / θ) (one_lt_two (α := ℝ))
  obtain ⟨c2, hc2⟩ := eventually_atTop.1 (hfar (L K + 1))
  set c0 := c1 + c2 + 4 ^ (r + 1) with hc0
  -- the exceptional positions of a dilate form one served set when `c` is large
  have hgood : ∀ c, c0 ≤ c → ∀ n : ℕ, GoodC L h c (B (a * sT n) (r + 1) c) := by
    intro c hc n
    have hc1c : c1 ≤ c := le_trans (le_trans (Nat.le_add_right c1 c2) (Nat.le_add_right _ _)) hc
    have hc2c : c2 ≤ c := le_trans (le_trans (Nat.le_add_left c2 c1) (Nat.le_add_right _ _)) hc
    refine ⟨n, fun p hp => ?_⟩
    obtain ⟨hpP, hpθ⟩ := (hmemB _ _ _ _).1 hp
    have hsT : sT n = (2 : ℝ) ^ ((n + 1) ^ 2) := rfl
    refine ⟨?_, fun k m q hnm hbal hlo hhi => ?_⟩
    · by_contra hcon
      have h1 : dint (a * sT n / 2 ^ (p + 1)) < θ := by
        refine lt_of_le_of_lt (dint_le_abs _) ?_
        rw [abs_div, abs_mul, hsT, abs_of_pos (show (0 : ℝ) < 2 ^ ((n + 1) ^ 2) by positivity),
          abs_of_pos (show (0 : ℝ) < 2 ^ (p + 1) by positivity), div_lt_iff₀ (by positivity)]
        have h2 : |a| < θ * 2 ^ c1 := by
          rw [div_lt_iff₀ hθ0] at hc1
          linarith
        have h3 : (2 : ℝ) ^ c1 * 2 ^ ((n + 1) ^ 2) ≤ 2 ^ (p + 1) := by
          rw [← pow_add]
          refine pow_le_pow_right₀ one_le_two ?_
          have h4 := not_le.1 hcon
          exact le_trans (Nat.add_le_add_right hc1c _) (by rw [Nat.add_comm]; exact le_trans h4.le (Nat.le_succ _))
        calc |a| * 2 ^ ((n + 1) ^ 2) < θ * 2 ^ c1 * 2 ^ ((n + 1) ^ 2) :=
              mul_lt_mul_of_pos_right h2 (by positivity)
          _ = θ * (2 ^ c1 * 2 ^ ((n + 1) ^ 2)) := by ring
          _ ≤ θ * 2 ^ (p + 1) := mul_le_mul_of_nonneg_left h3 hθ0.le
      exact absurd hpθ (not_le.2 h1)
    · have hpK : L K + 1 ≤ p := hc2 c hc2c p hpP
      have hsq : (n + 1) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hKk : K < k := by
        by_contra hc'
        have := hL.monotone (not_lt.1 hc')
        omega
      obtain ⟨s, hs⟩ : ∃ s, L k = q + s := ⟨L k - q, by omega⟩
      have hs1 : 1 ≤ s := by omega
      have hsh : s ≤ h := by omega
      have h1 := hK k hKk.le m
      have hsm : sT m = (2 : ℝ) ^ ((m + 1) ^ 2) := rfl
      have e1 : a * sT n / 2 ^ (p + 1) = ((2 ^ (s - 1) : ℕ) : ℝ) * (a * dyseq L k * sT m) := by
        have h3 : (s - 1) + (m + 1) ^ 2 + (p + 1) = (n + 1) ^ 2 + L k := by omega
        rw [hsT, hsm]
        unfold dyseq
        push_cast
        rw [div_eq_iff (by positivity)]
        have h5 : (2 : ℝ) ^ (s - 1) * 2 ^ ((m + 1) ^ 2) * 2 ^ (p + 1) = 2 ^ ((n + 1) ^ 2) * 2 ^ L k := by
          rw [← pow_add, ← pow_add, ← pow_add, h3]
        field_simp
        linear_combination (-a) * h5
      have h6 : dint (a * sT n / 2 ^ (p + 1)) < θ := by
        rw [e1]
        refine lt_of_le_of_lt (dint_nat_mul_le _ _) ?_
        have h7 : ((2 ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ h := by
          push_cast
          exact pow_le_pow_right₀ one_le_two (by omega)
        refine lt_of_le_of_lt (mul_le_mul h7 h1 (by
          unfold dint; exact norm_nonneg _) (by positivity)) ?_
        have e2 : (2 : ℝ) ^ h * (θ / 2 ^ (h + 1)) = θ / 2 := by
          rw [pow_succ]
          field_simp
        rw [e2]
        linarith
      exact absurd hpθ (not_le.2 h6)
  exact eventually_atTop.2 ⟨c0, hgood⟩

/-- **Theorem 4.21.** The covering-by-levels obstruction to rigidity. -/
theorem not_rig_of_level_covers (L : ℕ → ℕ) (hL : StrictMono L)
    (h : ℕ → ℕ) (P : ℕ → Finset ℕ)
    (hsep : ∀ c c' : ℕ, ∀ p ∈ P c, ∀ q ∈ P c', p < q → p + 2 ≤ q)
    (hinc : ∀ c c' : ℕ, c < c' → ∀ p ∈ P c, ∀ q ∈ P c', p < q)
    (hfar : ∀ B : ℕ, ∀ᶠ c in atTop, ∀ p ∈ P c, B ≤ p)
    (hout : ∀ g : ℕ, ∀ᶠ c in atTop, ∀ p ∈ P c, Out L g p)
    (hcov : ∀ᶠ c in atTop, ¬ LevelCov (fun i => GoodC L (h i) c) 0 c (P c)) :
    ¬ Rig (dyseq L) := by
  exact not_rig_of_level_scheme L P (fun c i => GoodC L (h i) c) hsep hinc hout hcov
    (fun a ha r => goodC_bad_eventually L hL (h (r + 1)) P hfar a ha r)

end Three
end PVG
