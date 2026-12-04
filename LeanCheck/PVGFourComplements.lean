import Mathlib

/-!
# PVGfour: further proofs and small statements

* `closure_add`: if `I` is closed under sums, `c(A) + c(B) ⊆ c(A + B)`, where `c(A)` is the union
  of the closures of the sets `A ∩ J`, `J ∈ I`. (Only this one step, not the transfinite iterates.)
* `tail_ultrafilter`: the ultrafilters finer than the tail filter of `a` along `B` are the images
  of the free ultrafilters containing `B`.
* `separated_of_null`: for `r k > 0` decreasing to `0` and `t m → ∞` there are `θ` and indices
  `m 0 < m 1 < ...` with `‖θ * r k * (t (m j) - t (m i))‖ ≥ 1/16` in `ℝ/ℤ` for some `k`.
* `fibres_finite_iff`: for linearly independent `v` over an infinite index set the map
  `u ↦ ∑ j, a j • v (u j)` has finite fibres exactly when no non-empty sum of the `a j` is `0`.

A Lean proof verifies its formal statement; its correspondence with the article requires review.
-/

namespace PVGFour
namespace Compl

open Filter Topology Set
open scoped Pointwise

/-- `c(A)`. -/
def cl (I : Set (Set ℝ)) (τ : TopologicalSpace ℝ) (A : Set ℝ) : Set ℝ :=
  ⋃ J ∈ I, @closure ℝ τ (A ∩ J)

theorem closure_add (τ : TopologicalSpace ℝ) (hτ : @IsTopologicalAddGroup ℝ τ _)
    (I : Set (Set ℝ)) (hI : ∀ J ∈ I, ∀ J' ∈ I, J + J' ∈ I) (A B : Set ℝ) :
    cl I τ A + cl I τ B ⊆ cl I τ (A + B) := by
  letI := τ
  haveI := hτ
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [cl, mem_iUnion] at ha hb ⊢
  obtain ⟨J, hJ, ha⟩ := ha
  obtain ⟨J', hJ', hb⟩ := hb
  refine ⟨J + J', hI J hJ J' hJ', ?_⟩
  refine map_mem_closure₂ continuous_add ha hb fun x hx y hy => ?_
  exact ⟨add_mem_add hx.1 hy.1, add_mem_add hx.2 hy.2⟩

theorem tail_ultrafilter {X : Type*} (a : ℕ → X) (B : Set ℕ) (V : Ultrafilter X) :
    (V : Filter X) ≤ map a (cofinite ⊓ 𝓟 B) ↔
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ⊓ 𝓟 B ∧ U.map a = V := by
  constructor
  · intro h
    have hne : NeBot ((cofinite ⊓ 𝓟 B) ⊓ comap a (V : Filter X)) := by
      have e1 : map a ((cofinite ⊓ 𝓟 B) ⊓ comap a (V : Filter X)) =
          map a (cofinite ⊓ 𝓟 B) ⊓ (V : Filter X) := Filter.push_pull a _ _
      have e2 : map a (cofinite ⊓ 𝓟 B) ⊓ (V : Filter X) = (V : Filter X) := inf_eq_right.2 h
      have : NeBot (map a ((cofinite ⊓ 𝓟 B) ⊓ comap a (V : Filter X))) := by
        rw [e1, e2]
        infer_instance
      exact NeBot.of_map this
    haveI := hne
    refine ⟨Ultrafilter.of ((cofinite ⊓ 𝓟 B) ⊓ comap a (V : Filter X)),
      (Ultrafilter.of_le _).trans inf_le_left, ?_⟩
    refine Ultrafilter.coe_le_coe.1 ?_
    have h1 : (Ultrafilter.of ((cofinite ⊓ 𝓟 B) ⊓ comap a (V : Filter X)) : Filter ℕ)
        ≤ comap a (V : Filter X) := (Ultrafilter.of_le _).trans inf_le_right
    exact (map_mono h1).trans map_comap_le
  · rintro ⟨U, hU, rfl⟩
    rw [Ultrafilter.coe_map]
    exact map_mono hU

/-- The distance to the nearest integer, in `ℝ/ℤ`. -/
noncomputable def nz (u : ℝ) : ℝ := ‖(u : AddCircle (1 : ℝ))‖

lemma nz_continuous : Continuous nz :=
  continuous_norm.comp (AddCircle.continuous_mk' (1 : ℝ))

lemma nz_sub_le (u v : ℝ) : nz (u - v) ≤ nz u + nz v := by
  unfold nz
  rw [AddCircle.coe_sub]
  exact norm_sub_le _ _

lemma nz_ge_sub (u v : ℝ) : nz u - nz v ≤ nz (u - v) := by
  unfold nz
  rw [AddCircle.coe_sub]
  exact norm_sub_norm_le _ _

lemma nz_le_abs (u : ℝ) : nz u ≤ |u| := by
  unfold nz
  rw [← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

lemma nz_half : nz (1 / 2) = 1 / 2 := by
  unfold nz
  rw [AddCircle.norm_half_period_eq]
  norm_num

/-- There is one `θ ∈ [0,1]` with `‖θ R m‖ ≥ 1/8` for infinitely many `m`. -/
lemma exists_theta (R : ℕ → ℝ) (hR : ∀ᶠ m in atTop, 1 ≤ R m) :
    ∃ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧ ∃ᶠ m in atTop, 1 / 8 ≤ nz (θ * R m) := by
  by_contra hcon
  have hsmall : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ᶠ m in atTop, nz (θ * R m) < 1 / 8 := by
    intro θ hθ
    by_contra h
    refine hcon ⟨θ, hθ, ?_⟩
    rw [not_eventually] at h
    exact h.mono fun m hm => not_lt.1 hm
  -- Baire on the closed sets
  set F : ℕ → Set ℝ := fun M => {θ | θ ∈ Icc (0 : ℝ) 1 → ∀ m ≥ M, nz (θ * R m) ≤ 1 / 8} with hF
  set G : ℕ → Set ℝ := fun M => Icc (0 : ℝ) 1 ∩ ⋂ m ≥ M, {θ | nz (θ * R m) ≤ 1 / 8} with hG
  have hGc : ∀ M, IsClosed (G M) := by
    intro M
    refine isClosed_Icc.inter (isClosed_biInter fun m _ => ?_)
    exact isClosed_le (nz_continuous.comp (continuous_id.mul_const _)) continuous_const
  have hcover : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ M, θ ∈ G M := by
    intro θ hθ
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hsmall θ hθ)
    exact ⟨M, hθ, mem_iInter₂.2 fun m hm => (hM m hm).le⟩
  -- add the complement of the open interval to cover the line
  set H : Option ℕ → Set ℝ := fun o => o.elim (Ioo (0 : ℝ) 1)ᶜ G with hH
  have hHc : ∀ o, IsClosed (H o) := by
    rintro (_ | M)
    · exact isOpen_Ioo.isClosed_compl
    · exact hGc M
  have hHu : ⋃ o, H o = univ := by
    refine eq_univ_of_forall fun θ => mem_iUnion.2 ?_
    by_cases h : θ ∈ Ioo (0 : ℝ) 1
    · obtain ⟨M, hM⟩ := hcover θ (Ioo_subset_Icc_self h)
      exact ⟨some M, hM⟩
    · exact ⟨none, h⟩
  have hdense := dense_iUnion_interior_of_closed hHc hHu
  obtain ⟨u, hu1, hu2⟩ := hdense.inter_open_nonempty (Ioo (0 : ℝ) 1) isOpen_Ioo
    (nonempty_Ioo.2 one_pos)
  obtain ⟨o, ho⟩ := mem_iUnion.1 hu2
  cases o with
  | none =>
    exact (interior_subset ho : u ∈ (Ioo (0 : ℝ) 1)ᶜ) hu1
  | some M =>
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u ho
    set ℓ : ℝ := d / 2 with hℓ
    have hℓ0 : 0 < ℓ := by positivity
    have hmem : ∀ η : ℝ, |η| ≤ ℓ → u + η ∈ G M := by
      intro η hη
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact lt_of_le_of_lt hη (by rw [hℓ]; linarith)
    have hquarter : ∀ η : ℝ, |η| ≤ ℓ → ∀ m ≥ M, nz (η * R m) ≤ 1 / 4 := by
      intro η hη m hm
      have h1 := mem_iInter₂.1 (hmem η hη).2 m hm
      have h2 := mem_iInter₂.1 (hmem 0 (by rw [abs_zero]; exact hℓ0.le)).2 m hm
      rw [add_zero] at h2
      have e1 : η * R m = (u + η) * R m - u * R m := by ring
      rw [e1]
      exact (nz_sub_le _ _).trans (by
        have a1 : nz ((u + η) * R m) ≤ 1 / 8 := h1
        have a2 : nz (u * R m) ≤ 1 / 8 := h2
        linarith)
    -- the `R m` are bounded
    have hbdd : ∀ᶠ m in atTop, R m ∈ Icc (1 : ℝ) (1 / (2 * ℓ)) := by
      filter_upwards [hR, eventually_ge_atTop M] with m h1 hm
      refine ⟨h1, ?_⟩
      by_contra h
      have hbig : 1 / (2 * ℓ) < R m := not_le.1 h
      have hRm : 0 < R m := lt_of_lt_of_le one_pos h1
      have hη : |1 / (2 * R m)| ≤ ℓ := by
        rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hbig
        nlinarith
      have := hquarter _ hη m hm
      have e1 : 1 / (2 * R m) * R m = 1 / 2 := by field_simp
      rw [e1, nz_half] at this
      norm_num at this
    -- a convergent subsequence gives a point where the bound fails
    obtain ⟨L, hL, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hbdd.frequently
    have hL0 : 0 < L := lt_of_lt_of_le one_pos hL.1
    have hθ : 1 / (2 * L) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith [hL.1]
    have h1 : ∀ᶠ n in atTop, nz (1 / (2 * L) * R (φ n)) < 1 / 8 :=
      hφ.tendsto_atTop.eventually (hsmall _ hθ)
    have h2 : Tendsto (fun n => nz (1 / (2 * L) * R (φ n))) atTop (𝓝 (1 / 2)) := by
      have h3 : Tendsto (fun n => 1 / (2 * L) * R (φ n)) atTop (𝓝 (1 / 2)) := by
        have := hlim.const_mul (1 / (2 * L))
        have e1 : 1 / (2 * L) * L = 1 / 2 := by field_simp
        rwa [e1] at this
      have := (nz_continuous.tendsto _).comp h3
      rwa [nz_half] at this
    have h4 := le_of_tendsto h2 (h1.mono fun n hn => hn.le)
    norm_num at h4

theorem separated_of_null (r : ℕ → ℝ) (hr0 : ∀ k, 0 < r k) (hr : Antitone r)
    (hlim : Tendsto r atTop (𝓝 0)) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    ∃ θ : ℝ, ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ i j, i < j → ∃ k, 1 / 16 ≤ nz (θ * r k * (t (m j) - t (m i))) := by
  classical
  have h1ex : ∀ n, ∃ k, r k * t n < 1 / 16 := by
    intro n
    have h : Tendsto (fun k => r k * t n) atTop (𝓝 0) := by simpa using hlim.mul_const (t n)
    exact (h.eventually (gt_mem_nhds (by norm_num))).exists
  have h2ex : ∀ n, ∃ k, r k * t n < 1 := fun n =>
    (h1ex n).imp fun k hk => lt_trans hk (by norm_num)
  set k1 : ℕ → ℕ := fun n => Nat.find (h1ex n) with hk1
  set k2 : ℕ → ℕ := fun n => Nat.find (h2ex n) with hk2
  -- `k2 n → ∞`
  have hk2top : ∀ L : ℕ, ∀ᶠ n in atTop, L < k2 n := by
    intro L
    have : ∀ᶠ n in atTop, 1 / r L ≤ t n := ht.eventually_ge_atTop _
    refine this.mono fun n hn => ?_
    rw [hk2]
    refine (Nat.lt_find_iff (h2ex n) L).2 fun k hk => ?_
    have h1 : r L ≤ r k := hr hk
    have h2 : 1 ≤ r L * t n := by
      rw [div_le_iff₀ (hr0 L)] at hn
      linarith
    have h3 : 0 ≤ t n := le_trans (by positivity [hr0 L]) hn
    exact not_lt.2 (le_trans h2 (mul_le_mul_of_nonneg_right h1 h3))
  set R : ℕ → ℝ := fun n => r (k2 n - 1) * t n with hR
  have hR1 : ∀ᶠ n in atTop, 1 ≤ R n := by
    filter_upwards [hk2top 0] with n hn
    have hlt : k2 n - 1 < k2 n := by omega
    have := Nat.find_min (h2ex n) hlt
    exact not_lt.1 this
  obtain ⟨θ, hθ, hfreq⟩ := exists_theta R hR1
  -- choose the indices
  have step : ∀ p : ℕ, ∃ n, p < n ∧ 1 / 8 ≤ nz (θ * R n) ∧ 0 ≤ t n ∧ k1 p + 1 ≤ k2 n := by
    intro p
    have h := (hfreq.and_eventually ((eventually_gt_atTop p).and
      ((hk2top (k1 p + 1)).and (ht.eventually_ge_atTop 0))))
    obtain ⟨n, hn1, hn2, hn3, hn4⟩ := h.exists
    exact ⟨n, hn2, hn1, hn4, by omega⟩
  choose next hnext using step
  have hfirst : ∃ n, 1 / 8 ≤ nz (θ * R n) ∧ 0 ≤ t n :=
    (hfreq.and_eventually (ht.eventually_ge_atTop 0)).exists
  obtain ⟨n0, hn0, ht0⟩ := hfirst
  set m : ℕ → ℕ := fun i => Nat.rec n0 (fun _ p => next p) i with hm
  have hmsucc : ∀ i, m (i + 1) = next (m i) := fun i => rfl
  have hmono : StrictMono m := strictMono_nat_of_lt_succ fun i => by
    rw [hmsucc]
    exact (hnext (m i)).1
  have hgood : ∀ i, 1 / 8 ≤ nz (θ * R (m i)) := by
    intro i
    cases i with
    | zero => exact hn0
    | succ i =>
      rw [hmsucc]
      exact (hnext (m i)).2.1
  have hpos : ∀ i, 0 ≤ t (m i) := by
    intro i
    cases i with
    | zero => exact ht0
    | succ i =>
      rw [hmsucc]
      exact (hnext (m i)).2.2.1
  -- the first thresholds are below the later second thresholds
  have h21 : ∀ n, k2 n ≤ k1 n := by
    intro n
    exact Nat.find_mono fun k hk => lt_trans hk (by norm_num)
  have hk1mono : ∀ i, k1 (m i) < k1 (m (i + 1)) := by
    intro i
    have a := (hnext (m i)).2.2.2
    rw [← hmsucc] at a
    have b := h21 (m (i + 1))
    omega
  have hk1mono' : Monotone fun i => k1 (m i) :=
    monotone_nat_of_le_succ fun i => (hk1mono i).le
  refine ⟨θ, m, hmono, fun i j hij => ?_⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hle : k1 (m i) ≤ k2 (m (j' + 1)) - 1 := by
    have a := (hnext (m j')).2.2.2
    rw [← hmsucc] at a
    have b : k1 (m i) ≤ k1 (m j') := hk1mono' (by omega)
    omega
  refine ⟨k2 (m (j' + 1)) - 1, ?_⟩
  set k := k2 (m (j' + 1)) - 1 with hk
  have hsmall : |θ * (r k * t (m i))| ≤ 1 / 16 := by
    have h0 : 0 ≤ t (m i) := hpos i
    have a : r (k1 (m i)) * t (m i) < 1 / 16 := Nat.find_spec (h1ex (m i))
    have b : r k * t (m i) ≤ r (k1 (m i)) * t (m i) := mul_le_mul_of_nonneg_right (hr hle) h0
    have c : 0 ≤ r k * t (m i) := mul_nonneg (hr0 k).le h0
    rw [abs_of_nonneg (mul_nonneg hθ.1 c)]
    calc θ * (r k * t (m i)) ≤ 1 * (r k * t (m i)) := mul_le_mul_of_nonneg_right hθ.2 c
      _ ≤ 1 / 16 := by linarith
  have e1 : θ * r k * (t (m (j' + 1)) - t (m i)) = θ * R (m (j' + 1)) - θ * (r k * t (m i)) := by
    show θ * r k * (t (m (j' + 1)) - t (m i))
      = θ * (r (k2 (m (j' + 1)) - 1) * t (m (j' + 1))) - θ * (r k * t (m i))
    rw [hk]
    ring
  rw [e1]
  refine le_trans ?_ (nz_ge_sub _ _)
  have h8 := hgood (j' + 1)
  have h9 := le_trans (nz_le_abs (θ * (r k * t (m i)))) hsmall
  linarith

/-- Finite fibres of a fixed combination of independent vectors. -/
theorem fibres_finite_iff {ι V : Type*} [Infinite ι] [AddCommGroup V] [Module ℝ V] (v : ι → V)
    (hv : LinearIndependent ℝ v) {k : ℕ} (a : Fin k → ℝ) :
    (∀ w : V, {u : Fin k → ι | ∑ j, a j • v (u j) = w}.Finite) ↔
      ∀ J : Finset (Fin k), J.Nonempty → ∑ j ∈ J, a j ≠ 0 := by
  classical
  -- the expansion of a value
  have hexp : ∀ u : Fin k → ι, ∑ j, a j • v (u j)
      = Finsupp.linearCombination ℝ v (∑ j, Finsupp.single (u j) (a j)) := by
    intro u
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (Finsupp.linearCombination_single ℝ (a j) (u j)).symm
  have hcoef : ∀ (u : Fin k → ι) (i : ι), (∑ j, Finsupp.single (u j) (a j)) i
      = ∑ j ∈ Finset.univ.filter (fun j => u j = i), a j := by
    intro u i
    rw [Finsupp.finsetSum_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by rw [Finsupp.single_apply]
  constructor
  · intro hfin J hJ hzero
    obtain ⟨i0⟩ : Nonempty ι := inferInstance
    set u : ι → Fin k → ι := fun t j => if j ∈ J then t else i0 with hu
    have hval : ∀ t, ∑ j, a j • v (u t j) = ∑ j ∈ Finset.univ \ J, a j • v i0 := by
      intro t
      rw [← Finset.sum_sdiff (Finset.subset_univ J)]
      have h1 : ∑ j ∈ J, a j • v (u t j) = 0 := by
        have : ∀ j ∈ J, a j • v (u t j) = a j • v t := fun j hj => by rw [hu]; simp [hj]
        rw [Finset.sum_congr rfl this, ← Finset.sum_smul, hzero, zero_smul]
      rw [h1, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hu]
      simp [(Finset.mem_sdiff.1 hj).2]
    obtain ⟨j0, hj0⟩ := hJ
    have hinj : Function.Injective u := by
      intro s t h
      have := congrFun h j0
      simpa [hu, hj0] using this
    have : Set.Infinite (range u) := infinite_range_of_injective hinj
    refine this ((hfin (∑ j ∈ Finset.univ \ J, a j • v i0)).subset ?_)
    rintro _ ⟨t, rfl⟩
    exact hval t
  · intro hJ w
    by_cases hne : {u : Fin k → ι | ∑ j, a j • v (u j) = w}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact finite_empty
    obtain ⟨u0, hu0⟩ := hne
    set c := ∑ j, Finsupp.single (u0 j) (a j) with hc
    refine Set.Finite.subset (s := {u : Fin k → ι | ∀ j, u j ∈ c.support}) ?_ ?_
    · have : {u : Fin k → ι | ∀ j, u j ∈ c.support}
          = Set.pi univ (fun _ => (c.support : Set ι)) := by
        ext u; simp [Set.mem_pi]
      rw [this]
      exact Set.Finite.pi fun _ => c.support.finite_toSet
    · intro u hu j
      have heq : (∑ j, Finsupp.single (u j) (a j)) = c := by
        refine hv.finsuppLinearCombination_injective ?_
        rw [← hexp, hc, ← hexp]
        exact hu.trans hu0.symm
      rw [Finsupp.mem_support_iff, ← heq, hcoef]
      exact hJ _ ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

end Compl
end PVGFour

#print axioms PVGFour.Compl.closure_add
#print axioms PVGFour.Compl.tail_ultrafilter
#print axioms PVGFour.Compl.separated_of_null
#print axioms PVGFour.Compl.fibres_finite_iff
