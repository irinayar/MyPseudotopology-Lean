import Mathlib
import LeanCheck.PVGFourDuality

/-!
# No rigidity with countably many coefficients (Lean check)

`s n > 0` is monotone with `s n / s (n+1) → 0`, `α` enumerates a countable additive subgroup `A ≠ 0` of `ℝ`,
and `δ k → 0` with `A ⊆ A(δ)`, that is, `‖α i * δ k * s n‖ → 0` as `k → ∞`, uniformly in `n`.

`not_rigid`: it is **not** true that for every neighbourhood `O` of `0` in `G_A` there are `ε > 0` and a finite
set `F` such that every `x` with all `‖δ k * x‖ ≤ ε` has `e (x - f) ∈ O` for some `f ∈ F`. So the topology that
`e` induces on `ℝ` from `G_A` violates the condition in the definition of rigidity.

`isCompact_scaled` records that the images in `G_A` of the sets `a S`, `a ∈ A`, lie in compact subsets of `G_A`;
so these sets are totally bounded for the induced topology on `ℝ` (they are not relatively compact in `ℝ`).

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires mathematical review.
-/

namespace PVGFour
namespace Rigid

open Filter Topology Set Metric
open PVGFour.Reflexive PVGFour.Duality

variable {s α : ℕ → ℝ}

lemma E_mem_Gsub (x : ℝ) : E x ∈ Gsub s α := by
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact (mem_Gsub s α).2 ⟨n, E_mem_C s α hn⟩

/-- The canonical map of the line into `G_A`. -/
def e (x : ℝ) : Coh s α := Coh.mk (E x) (E_mem_Gsub x)

lemma val_e (x : ℝ) : (e x : Coh s α).val = E x := rfl

lemma e_add (x y : ℝ) : (e (x + y) : Coh s α) = e x + e y := val_injective (E_add x y)

lemma E_injective : Function.Injective E := by
  intro t u h
  by_contra hne
  have hsub : t - u ≠ 0 := sub_ne_zero.2 hne
  have h1 : (((t - u) * ((1 / 2) / (t - u)) : ℝ) : T) = 0 := by
    have h2 : E t ((1 / 2) / (t - u)) = E u ((1 / 2) / (t - u)) := congrFun h _
    simp only [E] at h2
    rw [sub_mul, AddCircle.coe_sub, h2, sub_self]
  rw [mul_div_cancel₀ _ hsub] at h1
  have h3 := eq_zero_of_coe h1 (by norm_num [abs_of_pos])
  norm_num at h3

/-- The sets `a S` with `a = α i` are mapped into a compact subset of `G_A`. -/
lemma isCompact_scaled (i : ℕ) : ∃ K : Set (Coh s α), IsCompact K ∧ ∀ x ∈ Sset s, e (α i * x) ∈ K := by
  refine ⟨range (incl s α (i + 1)), ?_, fun x hx => ?_⟩
  · have : CompactSpace (C s α (i + 1)) := isCompact_iff_compactSpace.1 (isCompact_C s α (i + 1))
    exact isCompact_range (continuous_incl (i + 1))
  · have h1 : (fun y => E x (α i * y)) ∈ C s α (i + 1) :=
      term_mem_C s α i (subset_closure ⟨x, hx, rfl⟩)
    refine ⟨⟨_, h1⟩, val_injective ?_⟩
    funext y
    show E x (α i * y) = E (α i * x) y
    simp only [E]
    congr 1
    ring

/-! ## A Baire theorem for closed subsets of compact × complete -/

lemma baire_compact_complete {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MetricSpace Z] [CompleteSpace Z] (H : Set (X × Z)) (hH : IsClosed H) (hne : H.Nonempty)
    (F : ℕ → Set (X × Z)) (hF : ∀ n, IsClosed (F n)) (hcov : H ⊆ ⋃ n, F n) :
    ∃ n, ∃ U : Set (X × Z), IsOpen U ∧ (U ∩ H).Nonempty ∧ U ∩ H ⊆ F n := by
  classical
  by_contra hcon
  push Not at hcon
  -- boxes meeting `H`
  let Box := {b : Set X × Z × ℝ // IsOpen b.1 ∧ 0 < b.2.2 ∧ ((b.1 ×ˢ ball b.2.1 b.2.2) ∩ H).Nonempty}
  have step : ∀ (n : ℕ) (b : Box), ∃ c : Box, closure c.1.1 ⊆ b.1.1 ∧ c.1.2.2 ≤ b.1.2.2 / 2 ∧
      closedBall c.1.2.1 c.1.2.2 ⊆ closedBall b.1.2.1 b.1.2.2 ∧
      ∀ p : X × Z, p.1 ∈ closure c.1.1 → p.2 ∈ closedBall c.1.2.1 c.1.2.2 → p ∉ F n := by
    rintro n ⟨⟨A, z, r⟩, hA, hr, hbne⟩
    have hU : IsOpen (A ×ˢ ball z r) := hA.prod isOpen_ball
    obtain ⟨p, ⟨hpU, hpH⟩, hpF⟩ := not_subset.1 (hcon n _ hU hbne)
    have hW : IsOpen ((A ×ˢ ball z r) ∩ (F n)ᶜ) := hU.inter (hF n).isOpen_compl
    obtain ⟨A1, B1, hA1, hB1, hpA, hpB, hsub⟩ := isOpen_prod_iff.1 hW p.1 p.2 ⟨hpU, hpF⟩
    obtain ⟨t, ht, htc, htA⟩ := exists_mem_nhds_isClosed_subset (hA1.mem_nhds hpA)
    obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB1 p.2 hpB
    have hdist : dist p.2 z < r := hpU.2
    obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = min (ρ / 2) (min (r / 2) ((r - dist p.2 z) / 2)) := ⟨_, rfl⟩
    have hr'0 : 0 < r' := by
      rw [hr']
      exact lt_min (half_pos hρ) (lt_min (half_pos hr) (half_pos (sub_pos.2 hdist)))
    have h1 : r' ≤ ρ / 2 := by rw [hr']; exact min_le_left _ _
    have h2 : r' ≤ r / 2 := by rw [hr']; exact (min_le_right _ _).trans (min_le_left _ _)
    have h3 : r' ≤ (r - dist p.2 z) / 2 := by
      rw [hr']; exact (min_le_right _ _).trans (min_le_right _ _)
    have hpint : p.1 ∈ interior t := mem_interior_iff_mem_nhds.2 ht
    refine ⟨⟨(interior t, p.2, r'), isOpen_interior, hr'0,
      p, ⟨⟨hpint, mem_ball_self hr'0⟩, hpH⟩⟩, ?_, h2, ?_, ?_⟩
    · exact (closure_minimal interior_subset htc).trans
        (htA.trans fun x hx => (hsub (mk_mem_prod hx hpB)).1.1)
    · intro w hw
      rw [mem_closedBall] at hw ⊢
      have := dist_triangle w p.2 z
      linarith
    · intro q hq1 hq2
      have hqA : q.1 ∈ A1 := htA (closure_minimal interior_subset htc hq1)
      have hqB : q.2 ∈ B1 := by
        refine hρB (lt_of_le_of_lt (mem_closedBall.1 hq2) ?_)
        linarith
      exact (hsub (mk_mem_prod hqA hqB)).2
  choose next hn1 hn2 hn3 hn4 using step
  obtain ⟨p0, hp0⟩ := hne
  let b0 : Box := ⟨(univ, p0.2, 1), isOpen_univ, one_pos, p0, ⟨⟨mem_univ _, mem_ball_self one_pos⟩, hp0⟩⟩
  let b : ℕ → Box := fun n => Nat.rec (motive := fun _ => Box) b0 (fun m bm => next m bm) n
  have hbs : ∀ n, b (n + 1) = next n (b n) := fun n => rfl
  have hrad : ∀ n, (b n).1.2.2 ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [b, b0]
    | succ n ih =>
      rw [hbs, pow_succ]
      exact (hn2 n (b n)).trans (by linarith)
  have hballs : Antitone fun n => closedBall (b n).1.2.1 (b n).1.2.2 :=
    antitone_nat_of_succ_le fun n => by
      rw [hbs]
      exact hn3 n (b n)
  have hAs : Antitone fun n => closure (b n).1.1 :=
    antitone_nat_of_succ_le fun n => by
      rw [hbs]
      exact (hn1 n (b n)).trans subset_closure
  have hmem : ∀ n, (b n).1.2.1 ∈ closedBall (b n).1.2.1 (b n).1.2.2 :=
    fun n => mem_closedBall_self (b n).2.2.1.le
  have hcauchy : CauchySeq fun n => (b n).1.2.1 := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n => ?_
    have h1 := mem_closedBall.1 (hballs (Nat.le_succ n) (hmem (n + 1)))
    rw [dist_comm, one_mul]
    exact h1.trans (hrad n)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzball : ∀ n, z ∈ closedBall (b n).1.2.1 (b n).1.2.2 := fun n =>
    isClosed_closedBall.mem_of_tendsto hz
      (eventually_atTop.2 ⟨n, fun m hm => hballs hm (hmem m)⟩)
  let S : ℕ → Set X := fun n => closure (b n).1.1 ∩ {x | (x, z) ∈ H}
  have hSc : ∀ n, IsClosed (S n) := fun n =>
    isClosed_closure.inter (hH.preimage (continuous_id.prodMk continuous_const))
  have hSne : ∀ n, (S n).Nonempty := by
    intro n
    have hpts : ∀ m, ∃ p : X × Z, p ∈ ((b m).1.1 ×ˢ ball (b m).1.2.1 (b m).1.2.2) ∩ H :=
      fun m => (b m).2.2.2
    choose q hq using hpts
    have hqz : Tendsto (fun m => (q m).2) atTop (𝓝 z) := by
      refine tendsto_of_tendsto_of_dist hz ?_
      refine squeeze_zero (fun _ => dist_nonneg) (g := fun m => (1 / 2 : ℝ) ^ m) (fun m => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [dist_comm]
      exact (le_of_lt (hq m).1.2).trans (hrad m)
    obtain ⟨V, hV⟩ : ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop :=
      ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
    obtain ⟨x, -, hx⟩ := (isCompact_univ (X := X)).ultrafilter_le_nhds
      (V.map fun m => (q m).1) (by simp)
    have hx' : Tendsto (fun m => (q m).1) (V : Filter ℕ) (𝓝 x) := hx
    refine ⟨x, ?_, ?_⟩
    · refine isClosed_closure.mem_of_tendsto hx' ?_
      have : ∀ᶠ m in (V : Filter ℕ), n ≤ m := hV (eventually_ge_atTop n)
      filter_upwards [this] with m hm
      exact hAs hm (subset_closure (hq m).1.1)
    · exact hH.mem_of_tendsto (hx'.prodMk_nhds (hqz.mono_left hV))
        (Eventually.of_forall fun m => (hq m).2)
  have hSanti : ∀ n, S (n + 1) ⊆ S n := fun n x hx => ⟨hAs (Nat.le_succ n) hx.1, hx.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hSanti hSne
    (hSc 0).isCompact hSc
  rw [mem_iInter] at hx
  have hxH : (x, z) ∈ H := (hx 0).2
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hxH)
  have h1 := (hx (n + 1)).1
  have h2 := hzball (n + 1)
  rw [hbs] at h1 h2
  exact hn4 n (b n) (x, z) h1 h2 hn

/-! ## The points `y j` -/

lemma exists_points (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0))
    (hα : range α = (A : Set ℝ)) (hA : A ≠ ⊥) :
    ∃ (i0 : ℕ) (y : ℕ → ℝ) (N : ℕ → ℕ), (∀ j, |y j| ≤ 1 / ((j : ℝ) + 1)) ∧ (∀ j, j ≤ N j) ∧
      (∀ j m n, m ≤ j → n ≠ N j → ‖((α m * y j * s n : ℝ) : T)‖ ≤ 1 / ((j : ℝ) + 1)) ∧
      ∀ j, 1 / 4 ≤ ‖((α i0 * y j * s (N j) : ℝ) : T)‖ := by
  classical
  obtain ⟨⟨a0, ha0⟩, ha0ne'⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hA
  have ha0ne : a0 ≠ 0 := fun h => ha0ne' (Subtype.ext h)
  obtain ⟨i0, hi0⟩ : a0 ∈ range α := by rw [hα]; exact ha0
  have key : ∀ j : ℕ, ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∃ y : ℝ, |y| ≤ 1 / ((j : ℝ) + 1) ∧
      (∀ m n, m ≤ j → n ≠ N → ‖((α m * y * s n : ℝ) : T)‖ ≤ 1 / ((j : ℝ) + 1)) ∧
      1 / 4 ≤ ‖((α i0 * y * s N : ℝ) : T)‖ := by
    intro j
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = j + i0 := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : Submodule ℤ ℝ, M = Submodule.span ℤ (α '' Iic k) := ⟨_, rfl⟩
    have hfin : Module.Finite ℤ M := by
      rw [hM]
      exact Module.Finite.span_of_finite ℤ ((finite_Iic k).image α)
    have hmemM : ∀ m ≤ k, α m ∈ M := fun m hm => by
      rw [hM]
      exact Submodule.subset_span ⟨m, hm, rfl⟩
    have : Module.Free ℤ M := by infer_instance
    have hi0k : i0 ≤ k := by omega
    have hrank : 0 < Module.finrank ℤ M := by
      refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨α i0, hmemM i0 hi0k⟩, fun h => ?_⟩
      apply ha0ne
      rw [← hi0]
      exact congrArg Subtype.val h
    obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℤ M = d + 1 := ⟨Module.finrank ℤ M - 1, by omega⟩
    let bs : Module.Basis (Fin (d + 1)) ℤ M := (Module.finBasis ℤ M).reindex (finCongr hd)
    let b : Fin (d + 1) → ℝ := fun c => (bs c : ℝ)
    have hbZ : LinearIndependent ℤ b := by
      have := bs.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
      exact this
    have hbQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hbZ
    let w : ℕ → Fin (d + 1) → ℤ := fun m c =>
      if h : α m ∈ M then bs.repr ⟨α m, h⟩ c else 0
    have hw : ∀ m ≤ k, α m = ∑ c, (w m c : ℝ) * b c := by
      intro m hm
      have h1 := congrArg Subtype.val (bs.sum_repr ⟨α m, hmemM m hm⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      refine h1.symm.trans (Finset.sum_congr rfl fun c _ => ?_)
      simp only [w, dif_pos (hmemM m hm), b]
      rw [Submodule.coe_smul_of_tower, zsmul_eq_mul]
    obtain ⟨c0, hc0⟩ : ∃ c0, w i0 c0 ≠ 0 := by
      by_contra h
      push Not at h
      apply ha0ne
      rw [← hi0, hw i0 hi0k]
      exact Finset.sum_eq_zero fun c _ => by rw [h c]; simp
    obtain ⟨Wt, hWt⟩ : ∃ x : ℝ, x = 1 + ∑ m ∈ Finset.range (k + 1), ∑ c, |(w m c : ℝ)| := ⟨_, rfl⟩
    have hWt1 : 1 ≤ Wt := by
      have : (0 : ℝ) ≤ ∑ m ∈ Finset.range (k + 1), ∑ c, |(w m c : ℝ)| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hWtpos : 0 < Wt := by linarith
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    obtain ⟨ε, hε⟩ : ∃ x : ℝ, x = 1 / (12 * ((j : ℝ) + 1) * Wt) := ⟨_, rfl⟩
    have hεpos : 0 < ε := by rw [hε]; positivity
    have hεW : Wt * ε = 1 / (12 * ((j : ℝ) + 1)) := by
      rw [hε]
      have : Wt ≠ 0 := hWtpos.ne'
      field_simp
    have h12 : 1 / (12 * ((j : ℝ) + 1)) ≤ 1 / 12 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have h12j : 1 / (12 * ((j : ℝ) + 1)) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le hj1 (by linarith)
    have hεj : ε ≤ 1 / ((j : ℝ) + 1) := by
      refine le_trans ?_ (hεW.le.trans h12j)
      exact le_mul_of_one_le_left hεpos.le hWt1
    -- phases of an integer combination
    have hphase : ∀ m ≤ k, ∀ (y : ℝ) (n : ℕ),
        ((α m * y * s n : ℝ) : T) = ∑ c, w m c • ((b c * y * s n : ℝ) : T) := by
      intro m hm y n
      let φ : ℝ →+ T := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
      have h0 : α m * y * s n = ∑ c, (w m c) • (b c * y * s n) := by
        rw [hw m hm, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [zsmul_eq_mul]
        ring
      change φ (α m * y * s n) = ∑ c, w m c • φ (b c * y * s n)
      rw [h0, map_sum]
      exact Finset.sum_congr rfl fun c _ => map_zsmul φ _ _
    have hcomb : ∀ m ≤ k, ∀ f : Fin (d + 1) → T, (∀ c, ‖f c‖ ≤ ε) →
        ‖∑ c, w m c • f c‖ ≤ Wt * ε := by
      intro m hm f hf
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ c ∈ (Finset.univ : Finset (Fin (d + 1))),
          ‖w m c • f c‖ ≤ |(w m c : ℝ)| * ε := by
        intro c _
        refine (norm_zsmul_le _ _).trans ?_
        rw [Int.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hf c) (abs_nonneg _)
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hεpos.le
      have h3 : ∑ c, |(w m c : ℝ)| ≤ ∑ m ∈ Finset.range (k + 1), ∑ c, |(w m c : ℝ)| :=
        Finset.single_le_sum (f := fun m => ∑ c, |(w m c : ℝ)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
      linarith
    obtain ⟨N0, happ⟩ := PVGFour.Countable.approximation b hbQ hpos hmono hq ε hεpos
    refine ⟨N0, fun N hN => ?_⟩
    obtain ⟨t, ht⟩ : ∃ t : T, t = (((1 / 3) / (w i0 c0 : ℝ) : ℝ) : T) := ⟨_, rfl⟩
    let v : Fin (d + 1) → ℕ → T := fun c n => if c = c0 ∧ n = N then t else 0
    obtain ⟨y, hy1, hy2, hy3⟩ := happ v
    have hother : ∀ c n, n ≠ N → ‖((b c * y * s n : ℝ) : T)‖ ≤ ε := by
      intro c n hn
      rcases lt_or_ge n N0 with h | h
      · exact hy2 c n h
      · have := hy3 c n h
        simpa [v, hn] using this
    refine ⟨y, hy1.trans hεj, fun m n hm hn => ?_, ?_⟩
    · have hmk : m ≤ k := by omega
      rw [hphase m hmk]
      refine (hcomb m hmk _ fun c => hother c n hn).trans ?_
      exact hεW.le.trans h12j
    · rw [hphase i0 hi0k]
      let f : Fin (d + 1) → T := fun c => ((b c * y * s N : ℝ) : T) - v c N
      have hf : ∀ c, ‖f c‖ ≤ ε := fun c => hy3 c N hN
      have hsplit : ∑ c, w i0 c • ((b c * y * s N : ℝ) : T)
          = ∑ c, w i0 c • v c N + ∑ c, w i0 c • f c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← zsmul_add]
        simp only [f, add_sub_cancel]
      have hmain : ∑ c, w i0 c • v c N = ((1 / 3 : ℝ) : T) := by
        rw [Finset.sum_eq_single c0]
        · have h1 : v c0 N = t := by simp [v]
          rw [h1, ht, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀]
          exact_mod_cast hc0
        · intro c _ hc
          have : v c N = 0 := by simp [v, hc]
          rw [this, zsmul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have h13 : ‖((1 / 3 : ℝ) : T)‖ = 1 / 3 := by
        rw [norm_rep (by rw [abs_of_pos] <;> norm_num), abs_of_pos]
        norm_num
      have herr : ‖∑ c, w i0 c • f c‖ ≤ 1 / 12 :=
        (hcomb i0 hi0k f hf).trans (hεW.le.trans h12)
      rw [hsplit, hmain]
      have h2 := norm_sub_norm_le ((1 / 3 : ℝ) : T) (-(∑ c, w i0 c • f c))
      rw [sub_neg_eq_add, norm_neg, h13] at h2
      linarith
  choose N0 hN0 using key
  let N : ℕ → ℕ := fun j => N0 j + j
  have hN : ∀ j, N0 j ≤ N j := fun j => Nat.le_add_right _ _
  choose y hy1 hy2 hy3 using fun j => hN0 j (N j) (hN j)
  exact ⟨i0, y, N, hy1, fun j => Nat.le_add_left _ _, fun j m n hm hn => hy2 j m n hm hn, hy3⟩

/-! ## The points tend to `0` on every element of `G_A` -/

lemma norm_KS_le {h : ℝ → T} (hh : h ∈ KS s) (N : ℕ) (x r : ℝ) (hr : 0 ≤ r)
    (hx : ∀ n, n ≠ N → ‖((x * s n : ℝ) : T)‖ ≤ r) (h1 : h ≠ E (s N)) (h2 : h ≠ E (-s N)) :
    ‖h x‖ ≤ r := by
  have hsub : E '' Sset s ⊆ E '' (Sset s \ {s N, -s N}) ∪ {E (s N), E (-s N)} := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hc : t ∈ ({s N, -s N} : Set ℝ)
    · right
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · rw [mem_singleton_iff] at hc
        exact Or.inr (by rw [hc]; rfl)
    · exact Or.inl ⟨t, ⟨ht, hc⟩, rfl⟩
  have h3 := closure_mono hsub hh
  rw [closure_union, ((finite_singleton (E (-s N))).insert (E (s N))).isClosed.closure_eq] at h3
  rcases h3 with h3 | h3
  · have hcl : IsClosed {g : ℝ → T | ‖g x‖ ≤ r} :=
      isClosed_le (continuous_apply x).norm continuous_const
    refine closure_minimal ?_ hcl h3
    rintro _ ⟨t, ⟨ht, htn⟩, rfl⟩
    show ‖((t * x : ℝ) : T)‖ ≤ r
    rcases ht with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · simpa using hr
    · have hn : n ≠ N := fun h => htn (Or.inl (by rw [h]))
      rw [mul_comm]
      exact hx n hn
    · have hn : n ≠ N := fun h => htn (Or.inr (by rw [h]; rfl))
      have h4 : ((-s n * x : ℝ) : T) = -((x * s n : ℝ) : T) := by
        rw [← AddCircle.coe_neg]
        congr 1
        ring
      rw [h4, norm_neg]
      exact hx n hn
  · rcases h3 with h3 | h3
    · exact absurd h3 h1
    · exact absurd h3 h2

lemma tendsto_on_G (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hsinf : Tendsto s atTop atTop) (y : ℕ → ℝ) (N : ℕ → ℕ)
    (hy : ∀ j, |y j| ≤ 1 / ((j : ℝ) + 1)) (hN : ∀ j, j ≤ N j)
    (hsmall : ∀ j m n, m ≤ j → n ≠ N j → ‖((α m * y j * s n : ℝ) : T)‖ ≤ 1 / ((j : ℝ) + 1))
    {g : ℝ → T} (hg : g ∈ Gsub s α) : Tendsto (fun j => g (y j)) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := (mem_Gsub s α).1 hg
  obtain ⟨p, hp, rfl⟩ := hm
  have hk : ∀ j i, p.2 j i ∈ KS s := fun j i => hp.2 j (mem_univ _) i (mem_univ _)
  have hone : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hy0 : Tendsto y atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact hy j) hone
  have hE : Tendsto (fun j => E p.1 (y j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => p.1 * y j) atTop (𝓝 0) := by
      simpa using hy0.const_mul p.1
    have h2 := ((AddCircle.continuous_mk' (1 : ℝ)).tendsto 0).comp h1
    rwa [show ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) 0 : T) = 0 from
      map_zero _] at h2
  have hterm : ∀ jj, ∀ i < m, Tendsto (fun j => p.2 jj i (α i * y j)) atTop (𝓝 0) := by
    intro jj i hi
    refine squeeze_zero_norm' (a := fun j : ℕ => 1 / ((j : ℝ) + 1)) ?_ hone
    have hne : ∀ᶠ j in atTop, p.2 jj i ≠ E (s (N j)) ∧ p.2 jj i ≠ E (-s (N j)) := by
      by_cases hc : p.2 jj i ∈ range E
      · obtain ⟨c, hc⟩ := hc
        have h1 : ∀ᶠ j in atTop, |c| < s (N j) := by
          have h2 := hsinf.eventually_gt_atTop |c|
          obtain ⟨n0, hn0⟩ := eventually_atTop.1 h2
          exact eventually_atTop.2 ⟨n0, fun j hj => hn0 _ (hj.trans (hN j))⟩
        filter_upwards [h1] with j hj
        constructor
        · intro h
          rw [← hc] at h
          rw [E_injective h, abs_of_pos (hpos _)] at hj
          exact lt_irrefl _ hj
        · intro h
          rw [← hc] at h
          rw [E_injective h, abs_neg, abs_of_pos (hpos _)] at hj
          exact lt_irrefl _ hj
      · exact Eventually.of_forall fun j => ⟨fun h => hc ⟨_, h.symm⟩, fun h => hc ⟨_, h.symm⟩⟩
    filter_upwards [hne, eventually_ge_atTop m] with j hj hjm
    refine norm_KS_le (hk jj i) (N j) _ _ (by positivity) (fun n hn => ?_) hj.1 hj.2
    exact hsmall j i n (by omega) hn
  have hsum : Tendsto (fun j => ∑ jj ∈ Finset.range m, ∑ i ∈ Finset.range m,
      p.2 jj i (α i * y j)) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.range m) (fun jj _ =>
      tendsto_finsetSum (Finset.range m) (fun i hi => hterm jj i (Finset.mem_range.1 hi)))
    simpa using h1
  have := hE.add hsum
  rw [add_zero] at this
  exact this

/-! ## The theorem -/

theorem not_rigid (A : AddSubgroup ℝ) (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0))
    (hα : range α = (A : Set ℝ)) (hA : A ≠ ⊥)
    (δ : ℕ → ℝ)
    (hAδ : ∀ i, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ n, ‖((α i * δ k * s n : ℝ) : T)‖ ≤ ε) :
    ¬ ∀ O ∈ 𝓝 (0 : Coh s α), ∃ ε > (0 : ℝ), ∃ F : Finset ℝ,
        ∀ x : ℝ, (∀ k, ‖((δ k * x : ℝ) : T)‖ ≤ ε) → ∃ f ∈ F, (e (x - f) : Coh s α) ∈ O := by
  classical
  intro hR
  -- `G_A` is a topological group
  let ι : Coh s α →+ C(Rnu s α, T) := AddMonoidHom.mk' toNu (fun a b => rfl)
  have hind : IsInducing ι := (isEmbedding_Coh A hpos hmono hq hα hA).isInducing
  have : IsTopologicalAddGroup (Coh s α) := topologicalAddGroup_induced ι |> fun h => by
    rw [hind.eq_induced]
    exact h
  -- neighbourhoods of `0` in `G_A` contain neighbourhoods for `γ_δ`
  have stepA : ∀ O ∈ 𝓝 (0 : Coh s α), ∃ η > (0 : ℝ), ∃ W ∈ 𝓝 (0 : ℝ → T),
      ∀ x : ℝ, E x ∈ W → (∀ k, ‖((δ k * x : ℝ) : T)‖ ≤ η) → (e x : Coh s α) ∈ O := by
    intro O hO
    obtain ⟨O1, hO1, hOO⟩ := exists_nhds_zero_half hO
    obtain ⟨O2, hO2sub, hO2o, h02⟩ := mem_nhds_iff.1 hO1
    obtain ⟨Y, -, hpol, hopen⟩ := quasi_convex A hpos hmono hq hα hA O2 hO2o h02
    let P : Set (Coh s α) := {g | ∀ y ∈ Y, ‖g.val y.val‖ ≤ 1 / 4}
    have hP : P ∈ 𝓝 (0 : Coh s α) := by
      refine Filter.mem_of_superset (hopen.mem_nhds fun y _ => ?_) fun g hg y hy => (hg y hy).le
      rw [val_zero, Pi.zero_apply, norm_zero]
      norm_num
    obtain ⟨ε, hε, F, hF⟩ := hR P hP
    let Z : ℝ → Set (ℝ → T) := fun f => {k | ∀ y ∈ Y, ‖k y.val - E f y.val‖ ≤ 1 / 4}
    have hZc : ∀ f, IsClosed (Z f) := by
      intro f
      have : Z f = ⋂ y ∈ Y, {k : ℝ → T | ‖k y.val - E f y.val‖ ≤ 1 / 4} := by
        ext k
        simp [Z]
      rw [this]
      exact isClosed_biInter fun y _ =>
        isClosed_le ((continuous_apply y.val).sub continuous_const).norm continuous_const
    let F0 : Finset ℝ := F.filter fun f => (e f : Coh s α) ∉ P
    have hW : (⋂ f ∈ F0, (Z f)ᶜ) ∈ 𝓝 (0 : ℝ → T) := by
      refine (isOpen_biInter_finset fun f _ => (hZc f).isOpen_compl).mem_nhds
        (mem_iInter₂.2 fun f hf h => ?_)
      apply (Finset.mem_filter.1 hf).2
      intro y hy
      have := h y hy
      rw [Pi.zero_apply, zero_sub, norm_neg] at this
      exact this
    refine ⟨ε, hε, _, hW, fun x hx hxδ => ?_⟩
    obtain ⟨f, hfF, hf⟩ := hF x hxδ
    have hfP : (e f : Coh s α) ∈ P := by
      by_contra hc
      have h1 : E x ∈ (Z f)ᶜ := mem_iInter₂.1 hx f (Finset.mem_filter.2 ⟨hfF, hc⟩)
      apply h1
      intro y hy
      have h2 : E x y.val - E f y.val = (e (x - f) : Coh s α).val y.val := by
        rw [val_e, sub_eq_add_neg x f, E_add, E_neg, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
      rw [h2]
      exact hf y hy
    have h3 : (e x : Coh s α) = e (x - f) + e f := by
      rw [← e_add, sub_add_cancel]
    rw [h3]
    exact hOO _ (hO2sub (hpol _ hf)) _ (hO2sub (hpol _ hfP))
  -- the completion of `(ℝ, γ_δ)`
  have hz : ∀ x : ℝ, ∃ z : BoundedContinuousFunction ℕ T, ∀ k, z k = ((δ k * x : ℝ) : T) := by
    intro x
    refine ⟨BoundedContinuousFunction.mkOfDiscrete (fun k => ((δ k * x : ℝ) : T)) 1
      (fun a b => ?_), fun k => rfl⟩
    rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ∀ t : T, ‖t‖ ≤ 1 / 2 := fun t => by
      have := AddCircle.norm_le_half_period (1 : ℝ) (x := t) one_ne_zero
      simpa using this
    have h2 := h1 ((δ a * x : ℝ) : T)
    have h3 := h1 ((δ b * x : ℝ) : T)
    linarith
  choose z hzk using hz
  let φ : ℝ →+ (ℝ → T) × BoundedContinuousFunction ℕ T :=
    AddMonoidHom.mk' (fun x => (E x, z x)) (fun a b => by
      refine Prod.ext (E_add a b) (BoundedContinuousFunction.ext fun k => ?_)
      show z (a + b) k = z a k + z b k
      rw [hzk, hzk, hzk, ← AddCircle.coe_add, mul_add])
  let H : AddSubgroup ((ℝ → T) × BoundedContinuousFunction ℕ T) := φ.range.topologicalClosure
  have hHc : IsClosed (H : Set ((ℝ → T) × BoundedContinuousFunction ℕ T)) :=
    φ.range.isClosed_topologicalClosure
  have hHcl : (H : Set ((ℝ → T) × BoundedContinuousFunction ℕ T)) = closure (range φ) := by
    show closure (φ.range : Set ((ℝ → T) × BoundedContinuousFunction ℕ T)) = closure (range φ)
    rw [AddMonoidHom.coe_range]
  -- every point of the completion is a character of `ν_A`
  have hmemG : ∀ h ∈ H, h.1 ∈ Gsub s α := by
    intro h hh
    have hh' : h ∈ closure (range φ) := by rw [← hHcl]; exact hh
    have hadd : ∀ a b, h.1 (a + b) = h.1 a + h.1 b := by
      have hcl : IsClosed {p : (ℝ → T) × BoundedContinuousFunction ℕ T |
          ∀ a b, p.1 (a + b) = p.1 a + p.1 b} := by
        simp only [setOf_forall]
        exact isClosed_iInter fun a => isClosed_iInter fun b =>
          isClosed_eq ((continuous_apply _).comp continuous_fst)
            (((continuous_apply a).comp continuous_fst).add
              ((continuous_apply b).comp continuous_fst))
      refine closure_minimal ?_ hcl hh'
      rintro _ ⟨x, rfl⟩ a b
      show E x (a + b) = E x a + E x b
      simp only [E]
      rw [← AddCircle.coe_add, mul_add]
    refine (continuous_iff_mem A hpos hmono hq hα hA h.1).1 ⟨hadd, ?_⟩
    have : FirstCountableTopology (Rnu s α) := by
      refine ⟨fun a => ?_⟩
      have h1 : (𝓝 (0 : Rnu s α)).IsCountablyGenerated :=
        (nhds_zero_nu s α).isCountablyGenerated
      rw [← map_add_left_nhds_zero a]
      infer_instance
    refine continuous_iff_seqContinuous.2 ?_
    intro yn y0 hyn
    have hval : Tendsto (fun n => (yn n).val) atTop (𝓝 y0.val) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
      filter_upwards [hyn (nhds_nu s α y0 k)] with n hn
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hn.1 hk
    let Y : Set (Rnu s α) := insert y0 (range yn)
    have hYc : IsCompact Y := hyn.isCompact_insert_range
    show Tendsto (fun n => h.1 (yn n).val) atTop (𝓝 (h.1 y0.val))
    rw [Metric.tendsto_nhds]
    intro r hr
    have hO : {g : Coh s α | MapsTo (toNu g) Y (ball (0 : T) (r / 4))} ∈ 𝓝 (0 : Coh s α) := by
      have h1 : IsOpen {g : Coh s α | MapsTo (toNu g) Y (ball (0 : T) (r / 4))} :=
        (ContinuousMap.isOpen_setOf_mapsTo hYc isOpen_ball).preimage
          (isEmbedding_Coh A hpos hmono hq hα hA).continuous
      refine h1.mem_nhds fun y _ => ?_
      show (0 : T) ∈ ball (0 : T) (r / 4)
      exact mem_ball_self (by linarith)
    obtain ⟨η, hη, W, hW, hstep⟩ := stepA _ hO
    obtain ⟨W1, hW1, hW1sub⟩ : ∃ W1 ∈ 𝓝 (0 : ℝ → T), ∀ a ∈ W1, ∀ b ∈ W1, a - b ∈ W := by
      have h1 : Tendsto (fun p : (ℝ → T) × (ℝ → T) => p.1 - p.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
        rw [← nhds_prod_eq]
        have h2 : Continuous fun p : (ℝ → T) × (ℝ → T) => p.1 - p.2 :=
          continuous_fst.sub continuous_snd
        exact h2.tendsto' (0, 0) 0 (sub_self 0)
      obtain ⟨t, ht, hts⟩ := mem_prod_same_iff.1 (h1 hW)
      exact ⟨t, ht, fun a ha b hb => hts (mk_mem_prod ha hb)⟩
    let N0 : Set ((ℝ → T) × BoundedContinuousFunction ℕ T) :=
      {p | p.1 - h.1 ∈ W1} ∩ {p | dist p.2 h.2 < η / 2}
    have hN0 : N0 ∈ 𝓝 h := by
      refine inter_mem ?_ ?_
      · have h1 : Tendsto (fun p : (ℝ → T) × BoundedContinuousFunction ℕ T => p.1 - h.1)
            (𝓝 h) (𝓝 0) := by
          have h2 : Continuous fun p : (ℝ → T) × BoundedContinuousFunction ℕ T => p.1 - h.1 :=
            continuous_fst.sub continuous_const
          exact h2.tendsto' h 0 (sub_self _)
        exact h1 hW1
      · exact (continuous_snd.dist continuous_const).tendsto h
          (Iio_mem_nhds (by simpa using half_pos hη))
    obtain ⟨_, hx'N, x', rfl⟩ := mem_closure_iff_nhds.1 hh' N0 hN0
    have hnear : ∀ y ∈ Y, ‖h.1 y.val - E x' y.val‖ ≤ r / 4 := by
      intro y hy
      have hcl : IsClosed {p : (ℝ → T) × BoundedContinuousFunction ℕ T |
          ‖p.1 y.val - E x' y.val‖ ≤ r / 4} :=
        isClosed_le (((continuous_apply y.val).comp continuous_fst).sub continuous_const).norm
          continuous_const
      have h1 : h ∈ closure (N0 ∩ range φ) := by
        rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨p, hp, hpr⟩ := mem_closure_iff_nhds.1 hh' (t ∩ N0) (inter_mem ht hN0)
        exact ⟨p, hp.1, hp.2, hpr⟩
      refine closure_minimal ?_ hcl h1
      rintro _ ⟨hxN, x, rfl⟩
      have hE : E (x - x') ∈ W := by
        have h2 : E (x - x') = (E x - h.1) - (E x' - h.1) := by
          rw [sub_eq_add_neg x x', E_add, E_neg]
          abel
        rw [h2]
        exact hW1sub _ hxN.1 _ hx'N.1
      have hδx : ∀ k, ‖((δ k * (x - x') : ℝ) : T)‖ ≤ η := by
        intro k
        have h2 : ((δ k * (x - x') : ℝ) : T) = z x k - z x' k := by
          rw [hzk, hzk, ← AddCircle.coe_sub, mul_sub]
        rw [h2, ← dist_eq_norm]
        have h3 : dist (z x k) (z x' k) ≤ dist (z x) (z x') :=
          BoundedContinuousFunction.dist_coe_le_dist k
        have h4 := dist_triangle (z x) h.2 (z x')
        have h5 : dist (z x) h.2 < η / 2 := hxN.2
        have h6 : dist (z x') h.2 < η / 2 := hx'N.2
        rw [dist_comm h.2] at h4
        linarith
      have h7 := hstep _ hE hδx hy
      change (E (x - x')) y.val ∈ ball (0 : T) (r / 4) at h7
      rw [mem_ball, dist_zero_right, sub_eq_add_neg x x', E_add, E_neg, Pi.add_apply,
        Pi.neg_apply, ← sub_eq_add_neg] at h7
      exact h7.le
    have hcont : Tendsto (fun n => E x' (yn n).val) atTop (𝓝 (E x' y0.val)) := by
      have h1 : Continuous (E x') :=
        (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_id)
      exact (h1.tendsto _).comp hval
    filter_upwards [Metric.tendsto_nhds.1 hcont (r / 4) (by linarith)] with n hn
    have h1 := hnear (yn n) (mem_insert_of_mem _ (mem_range_self n))
    have h2 := hnear y0 (mem_insert _ _)
    rw [← dist_eq_norm] at h1 h2
    have h3 := dist_triangle4 (h.1 (yn n).val) (E x' (yn n).val) (E x' y0.val) (h.1 y0.val)
    rw [dist_comm (E x' y0.val)] at h3
    linarith
  -- the points `y j`
  obtain ⟨i0, y, N, hy1, hN, hsmall, hbig⟩ := exists_points A hpos hmono hq hα hA
  have hsinf : Tendsto s atTop atTop := by
    obtain ⟨n0, hn0⟩ := eventually_atTop.1
      (hq.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
    have h1 : ∀ k, (2 : ℝ) ^ k * s n0 ≤ s (n0 + k) := by
      intro k
      have h2 := PVGFour.Countable.recip_le hpos hn0 n0 k le_rfl
      rw [div_pow, one_pow, div_mul_div_comm, one_mul,
        div_le_div_iff₀ (hpos _) (mul_pos (pow_pos two_pos _) (hpos _))] at h2
      linarith
    refine tendsto_atTop_atTop.2 fun R => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / s n0) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n0 + k, fun n hn => ?_⟩
    have h3 : R < 2 ^ k * s n0 := by rwa [div_lt_iff₀ (hpos _)] at hk
    exact h3.le.trans ((h1 k).trans (hmono hn))
  have htend : ∀ g ∈ Gsub s α, Tendsto (fun j => g (y j)) atTop (𝓝 0) := fun g hg =>
    tendsto_on_G hpos hmono hsinf y N hy1 hN hsmall hg
  -- Baire
  let Fc : ℕ → Set ((ℝ → T) × BoundedContinuousFunction ℕ T) := fun M =>
    {p | ∀ j, M ≤ j → ‖p.1 (y j)‖ ≤ 1 / 64}
  have hFc : ∀ M, IsClosed (Fc M) := by
    intro M
    have : Fc M = ⋂ j, ⋂ (_ : M ≤ j), {p : (ℝ → T) × BoundedContinuousFunction ℕ T |
        ‖p.1 (y j)‖ ≤ 1 / 64} := by
      ext p
      simp [Fc]
    rw [this]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply (y j)).comp continuous_fst).norm continuous_const
  have hcov : (H : Set ((ℝ → T) × BoundedContinuousFunction ℕ T)) ⊆ ⋃ M, Fc M := by
    intro h hh
    have h1 := htend h.1 (hmemG h hh)
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 h1 (1 / 64) (by norm_num))
    refine mem_iUnion.2 ⟨M, fun j hj => ?_⟩
    have := hM j hj
    rw [dist_zero_right] at this
    exact this.le
  obtain ⟨M, U, hU, ⟨h0, h0U, h0H⟩, hUF⟩ :=
    baire_compact_complete (H : Set _) hHc ⟨0, H.zero_mem⟩ Fc hFc hcov
  have hU0 : (fun p => p + h0) ⁻¹' U ∈ 𝓝 (0 : (ℝ → T) × BoundedContinuousFunction ℕ T) := by
    refine (hU.preimage (continuous_id.add continuous_const)).mem_nhds ?_
    show 0 + h0 ∈ U
    rwa [zero_add]
  have hequi : ∀ x : ℝ, φ x ∈ (fun p => p + h0) ⁻¹' U → ∀ j, M ≤ j →
      ‖((x * y j : ℝ) : T)‖ ≤ 1 / 32 := by
    intro x hx j hj
    have hxH : φ x ∈ H := φ.range.le_topologicalClosure ⟨x, rfl⟩
    have h1 : ‖(φ x + h0).1 (y j)‖ ≤ 1 / 64 := hUF ⟨hx, H.add_mem hxH h0H⟩ j hj
    have h2 : ‖h0.1 (y j)‖ ≤ 1 / 64 := hUF ⟨h0U, h0H⟩ j hj
    have h3 : ((x * y j : ℝ) : T) = (φ x + h0).1 (y j) - h0.1 (y j) := by
      show E x (y j) = (E x (y j) + h0.1 (y j)) - h0.1 (y j)
      rw [add_sub_cancel_right]
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    linarith
  -- a limit point of `a s_{N j}` in the completion
  obtain ⟨V, hV⟩ : ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  let p : ℕ → ℝ := fun j => α i0 * s (N j)
  have hlim : ∀ f : ℕ → T, ∃ t, Tendsto f (V : Filter ℕ) (𝓝 t) := by
    intro f
    obtain ⟨t, -, ht⟩ := (isCompact_univ (X := T)).ultrafilter_le_nhds (V.map f) (by simp)
    exact ⟨t, ht⟩
  have hfirst : ∃ g, Tendsto (fun j => E (p j)) (V : Filter ℕ) (𝓝 g) := by
    obtain ⟨g, -, hg⟩ := (isCompact_univ (X := ℝ → T)).ultrafilter_le_nhds
      (V.map fun j => E (p j)) (by simp)
    exact ⟨g, hg⟩
  have hcauchy : Cauchy (Filter.map (fun j => z (p j)) (V : Filter ℕ)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun r hr => ?_⟩
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hAδ i0 (r / 4) (by linarith))
    have hco : ∀ k, ∃ t, Tendsto (fun j => z (p j) k) (V : Filter ℕ) (𝓝 t) := fun k =>
      hlim fun j => z (p j) k
    choose t ht using hco
    have hev : ∀ᶠ j in (V : Filter ℕ), ∀ k ∈ Finset.range k0, dist (z (p j) k) (t k) < r / 4 := by
      rw [eventually_all_finset]
      intro k _
      exact Metric.tendsto_nhds.1 (ht k) (r / 4) (by linarith)
    refine ⟨_, image_mem_map hev, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by linarith : (0:ℝ) ≤ r / 2)).2
      fun k => ?_) (by linarith)
    rcases lt_or_ge k k0 with hk | hk
    · have h1 := hi k (Finset.mem_range.2 hk)
      have h2 := hj k (Finset.mem_range.2 hk)
      have h3 := dist_triangle (z (p i) k) (t k) (z (p j) k)
      rw [dist_comm (t k)] at h3
      linarith
    · have hs : ∀ l, ‖z (p l) k‖ ≤ r / 4 := by
        intro l
        rw [hzk]
        have h4 : δ k * p l = α i0 * δ k * s (N l) := by
          simp only [p]
          ring
        rw [h4]
        exact hk0 k hk (N l)
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      linarith [hs i, hs j]
  obtain ⟨g1, hg1⟩ := hfirst
  obtain ⟨g2, hg2⟩ := CompleteSpace.complete hcauchy
  have hφp : Tendsto (fun j => φ (p j)) (V : Filter ℕ) (𝓝 (g1, g2)) :=
    hg1.prodMk_nhds hg2
  have hdiff : ∀ᶠ i in (V : Filter ℕ), ∀ᶠ j in (V : Filter ℕ),
      φ (p j - p i) ∈ (fun q => q + h0) ⁻¹' U := by
    have h1 : Tendsto (fun q : ℕ × ℕ => φ (p q.2) - φ (p q.1))
        ((V : Filter ℕ) ×ˢ (V : Filter ℕ)) (𝓝 0) := by
      have := (hφp.comp tendsto_snd).sub (hφp.comp (tendsto_fst (g := (V : Filter ℕ))))
      rwa [sub_self] at this
    have h2 := (h1.eventually (eventually_mem_set.2 hU0)).curry
    refine h2.mono fun i hi => hi.mono fun j hj => ?_
    rw [map_sub]
    exact hj
  obtain ⟨i, hi⟩ := hdiff.exists
  have hyi : Tendsto (fun j => ((p i * y j : ℝ) : T)) (V : Filter ℕ) (𝓝 0) := by
    have hg : E (p i) ∈ Gsub s α := E_mem_Gsub (p i)
    exact (htend _ hg).mono_left hV
  have hfin : ∀ᶠ j in (V : Filter ℕ), False := by
    filter_upwards [hi, Metric.tendsto_nhds.1 hyi (1 / 32) (by norm_num),
      hV (eventually_ge_atTop M)] with j hj1 hj2 hj3
    have h1 := hequi _ hj1 j hj3
    rw [dist_zero_right] at hj2
    have h2 : ((α i0 * y j * s (N j) : ℝ) : T)
        = (((p j - p i) * y j : ℝ) : T) + ((p i * y j : ℝ) : T) := by
      rw [← AddCircle.coe_add]
      congr 1
      simp only [p]
      ring
    have h3 := hbig j
    rw [h2] at h3
    have h4 := norm_add_le (((p j - p i) * y j : ℝ) : T) ((p i * y j : ℝ) : T)
    linarith
  exact hfin.exists.elim fun _ h => h

end Rigid
end PVGFour
