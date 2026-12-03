import Mathlib
import LeanCheck.TwoPrimesTwoBases

/-!
# TwoPrimes: the two possibilities at the ratio 2

`x p q n m` is the class modulo 1 of `u / p ^ n`, where `u q ^ m = 1` modulo `p ^ n`;
`δ p q n m = n log p - m log q`; and `Λ p q I` is the set of limits of `x p q n m` along pairs with
`n, m → ∞` for which `δ` tends to a point of `I`.

* `all_or_nothing`: if `Λ p q I` has an interior point for some compact `I`, then
  `Λ p q [c, d]` is the whole circle for all `c < d`.
* `generic`: in that case, for all `ξ` outside a meagre set, for every `g > 0` and every `N` there
  is `Y ≥ N` such that neither base has a non-zero digit with position in `(Y, 2Y]`, and the
  interval `(Y, 2Y - g]` is empty.
* `sparse`: if no `Λ p q I` with `I` compact has an interior point, then for every `g ≥ 0` the
  irrational numbers with arbitrarily large `Y` such that neither base has a digit change with
  position in `(Y, 2Y - g]` form a nowhere dense set.
-/

namespace TwoPrimesTwoDichotomy

open Filter Topology Set TwoPrimesTwoBases

/-- The class of `u / p ^ n` modulo 1, where `u` is the inverse of `q ^ m` modulo `p ^ n`. -/
noncomputable def x (p q n m : ℕ) : UnitAddCircle :=
  ((((((q ^ m : ℕ) : ZMod (p ^ n))⁻¹).val : ℝ) / (p : ℝ) ^ n : ℝ) : UnitAddCircle)

noncomputable def δ (p q n m : ℕ) : ℝ := n * Real.log p - m * Real.log q

noncomputable def f (p q : ℕ) (nm : ℕ × ℕ) : UnitAddCircle × ℝ :=
  (x p q nm.1 nm.2, δ p q nm.1 nm.2)

/-- The limits of `x` along pairs whose balance tends to a point of `I`. -/
def Λ (p q : ℕ) (I : Set ℝ) : Set UnitAddCircle :=
  {z | ∃ t ∈ I, MapClusterPt (z, t) atTop (f p q)}

lemma coe_int_zero (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp⟩

variable {p q : ℕ}

lemma x_eq (hp : 2 ≤ p) (hco : Nat.Coprime p q) {n m : ℕ} (u : ℤ)
    (hu : (u : ZMod (p ^ n)) * ((q ^ m : ℕ) : ZMod (p ^ n)) = 1) :
    x p q n m = (((u : ℝ) / (p : ℝ) ^ n : ℝ) : UnitAddCircle) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  set v := (((q ^ m : ℕ) : ZMod (p ^ n))⁻¹).val with hv
  have hcop : Nat.Coprime (q ^ m) (p ^ n) := (Nat.Coprime.pow n m hco).symm
  have h1 : ((q ^ m : ℕ) : ZMod (p ^ n)) * (v : ZMod (p ^ n)) = 1 := by
    rw [hv, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one (q ^ m) hcop
  have h2 : (u : ZMod (p ^ n)) = (v : ZMod (p ^ n)) := by
    calc (u : ZMod (p ^ n)) = (u : ZMod (p ^ n)) * (((q ^ m : ℕ) : ZMod (p ^ n)) * v) := by
          rw [h1, mul_one]
      _ = ((u : ZMod (p ^ n)) * ((q ^ m : ℕ) : ZMod (p ^ n))) * v := by ring
      _ = v := by rw [hu, one_mul]
  have h3 : ((p ^ n : ℕ) : ℤ) ∣ (u - v) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h2, sub_self]
  obtain ⟨k, hk⟩ := h3
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hkR : (u : ℝ) - v = (p : ℝ) ^ n * k := by exact_mod_cast hk
  have e : (u : ℝ) / (p : ℝ) ^ n = (v : ℝ) / (p : ℝ) ^ n + k := by
    rw [div_add' _ _ _ (pow_ne_zero n hp0.ne'), div_left_inj' (pow_ne_zero n hp0.ne')]
    linear_combination hkR
  rw [e, AddCircle.coe_add, coe_int_zero, add_zero]
  rfl

lemma x_spec (hp : 2 ≤ p) (hco : Nat.Coprime p q) (n m : ℕ) :
    ∃ u : ℤ, (u : ZMod (p ^ n)) * ((q ^ m : ℕ) : ZMod (p ^ n)) = 1 ∧
      x p q n m = (((u : ℝ) / (p : ℝ) ^ n : ℝ) : UnitAddCircle) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have hcop : Nat.Coprime (q ^ m) (p ^ n) := (Nat.Coprime.pow n m hco).symm
  set v := (((q ^ m : ℕ) : ZMod (p ^ n))⁻¹).val with hv
  have h1 : ((v : ℤ) : ZMod (p ^ n)) * ((q ^ m : ℕ) : ZMod (p ^ n)) = 1 := by
    rw [Int.cast_natCast, hv, ZMod.natCast_zmod_val, mul_comm]
    exact ZMod.coe_mul_inv_eq_one (q ^ m) hcop
  exact ⟨v, h1, x_eq hp hco _ h1⟩

lemma shift (hp : 2 ≤ p) (hco : Nat.Coprime p q) (a b n m : ℕ) :
    (p ^ a * q ^ b) • x p q (n + a) (m + b) = x p q n m := by
  obtain ⟨u, hu, hx⟩ := x_spec hp hco (n + a) (m + b)
  have hdvd : p ^ n ∣ p ^ (n + a) := pow_dvd_pow p (Nat.le_add_right n a)
  have hu' := congrArg (ZMod.castHom hdvd (ZMod (p ^ n))) hu
  rw [map_mul, map_intCast, map_natCast, map_one] at hu'
  have h2 : ((u * (q : ℤ) ^ b : ℤ) : ZMod (p ^ n)) * ((q ^ m : ℕ) : ZMod (p ^ n)) = 1 := by
    rw [← hu']
    push_cast
    rw [pow_add]
    ring
  rw [x_eq hp hco _ h2, hx, ← AddCircle.coe_nsmul]
  congr 1
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [nsmul_eq_mul, pow_add]
  push_cast
  field_simp

/-- The map of the circle and of the balance which belongs to `p ^ a q ^ b`. -/
lemma invariant (hp : 2 ≤ p) (hco : Nat.Coprime p q) (a b : ℕ) {I J : Set ℝ}
    (hIJ : ∀ t ∈ I, t - a * Real.log p + b * Real.log q ∈ J) {z : UnitAddCircle}
    (hz : z ∈ Λ p q I) : (p ^ a * q ^ b) • z ∈ Λ p q J := by
  obtain ⟨t, ht, hcl⟩ := hz
  refine ⟨t - a * Real.log p + b * Real.log q, hIJ t ht, ?_⟩
  set g : UnitAddCircle × ℝ → UnitAddCircle × ℝ :=
    fun y => ((p ^ a * q ^ b) • y.1, y.2 - a * Real.log p + b * Real.log q) with hg
  have hgc : Continuous g := by
    apply Continuous.prodMk
    · exact (continuous_nsmul _).comp continuous_fst
    · exact (continuous_snd.sub continuous_const).add continuous_const
  have h1 : MapClusterPt (g (z, t)) atTop (g ∘ f p q) :=
    hcl.continuousAt_comp hgc.continuousAt
  set sh : ℕ × ℕ → ℕ × ℕ := fun nm => (nm.1 - a, nm.2 - b) with hsh
  have hshT : Tendsto sh atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro c
    refine ⟨(c.1 + a, c.2 + b), fun d hd => ?_⟩
    obtain ⟨h1', h2'⟩ := Prod.le_def.1 hd
    simp only at h1' h2'
    exact Prod.le_def.2 ⟨by simp [hsh]; omega, by simp [hsh]; omega⟩
  have hev : (g ∘ f p q) =ᶠ[atTop] (f p q ∘ sh) := by
    filter_upwards [eventually_ge_atTop ((a, b) : ℕ × ℕ)] with nm hnm
    obtain ⟨ha, hb⟩ := Prod.le_def.1 hnm
    simp only at ha hb
    obtain ⟨n, hn⟩ : ∃ n, nm.1 = n + a := ⟨nm.1 - a, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, nm.2 = m + b := ⟨nm.2 - b, by omega⟩
    simp only [Function.comp, hg, hsh, f, hn, hm, Nat.add_sub_cancel, Prod.mk.injEq]
    refine ⟨shift hp hco a b n m, ?_⟩
    unfold δ
    push_cast
    ring
  have h2 : MapClusterPt (g (z, t)) atTop (f p q ∘ sh) := by
    unfold MapClusterPt at h1 ⊢
    rwa [map_congr hev] at h1
  exact MapClusterPt.of_comp hshT h2

lemma isClosed_Λ {I : Set ℝ} (hI : IsCompact I) : IsClosed (Λ p q I) := by
  have hS : IsClosed {y : UnitAddCircle × ℝ | MapClusterPt y atTop (f p q)} :=
    isClosed_setOfPred_clusterPt
  have e : Λ p q I = Prod.fst '' (((univ : Set UnitAddCircle) ×ˢ I) ∩
      {y | MapClusterPt y atTop (f p q)}) := by
    ext z
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(z, t), ⟨⟨mem_univ _, ht⟩, h⟩, rfl⟩
    · rintro ⟨y, ⟨⟨-, ht⟩, h⟩, rfl⟩
      exact ⟨y.2, ht, h⟩
  rw [e]
  exact (((isCompact_univ.prod hI).inter_right hS).image continuous_fst).isClosed

lemma finite_cover_interior {ι X : Type*} [TopologicalSpace X] (s : Finset ι) (F : ι → Set X)
    (hF : ∀ i ∈ s, IsClosed (F i)) {V : Set X} (hV : IsOpen V) (hne : V.Nonempty)
    (hsub : V ⊆ ⋃ i ∈ s, F i) : ∃ i ∈ s, (interior (F i)).Nonempty := by
  classical
  induction s using Finset.induction generalizing V with
  | empty =>
    obtain ⟨v, hv⟩ := hne
    simpa using hsub hv
  | insert a s ha ih =>
    by_cases h : (V ∩ (F a)ᶜ).Nonempty
    · have hsub' : V ∩ (F a)ᶜ ⊆ ⋃ i ∈ s, F i := by
        rintro y ⟨hy, hya⟩
        have := hsub hy
        rw [Finset.set_biUnion_insert] at this
        rcases this with h1 | h1
        · exact absurd h1 hya
        · exact h1
      obtain ⟨i, hi, hint⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
        (hV.inter (hF a (Finset.mem_insert_self a s)).isOpen_compl) h hsub'
      exact ⟨i, Finset.mem_insert_of_mem hi, hint⟩
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      have hVa : V ⊆ F a := by
        intro y hy
        by_contra hya
        exact h ⟨y, hy, hya⟩
      exact hne.mono (interior_maximal hVa hV)

lemma expand {U : Set UnitAddCircle} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ N : ℕ, ∀ k, N ≤ k → ∀ z : UnitAddCircle, ∃ u ∈ U, k • u = z := by
  obtain ⟨u0, hu0⟩ := hne
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u0
  have hU' : IsOpen ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' U) :=
    hU.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU' r hu0
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk z => ?_⟩
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hkpos : (0 : ℝ) < k := by
    have h1 : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact lt_of_lt_of_le h1 (by exact_mod_cast hk)
  have hkε : 1 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hkpos]
    have h1 : 1 / ε < k := lt_of_lt_of_le hN (by exact_mod_cast hk)
    rw [div_lt_iff₀ hε] at h1
    linarith
  set j : ℤ := ⌈(k : ℝ) * r - w⌉ with hj
  set θ : ℝ := (w + j) / k with hθ
  have h1 : (k : ℝ) * r - w ≤ j := Int.le_ceil _
  have h2 : (j : ℝ) < (k : ℝ) * r - w + 1 := Int.ceil_lt_add_one _
  have hθr : θ - r = (w + j - k * r) / k := by rw [hθ]; field_simp
  have hθ1 : 0 ≤ θ - r := by rw [hθr]; exact div_nonneg (by linarith) hkpos.le
  have hθ2 : θ - r < ε := by
    rw [hθr]
    exact lt_trans (div_lt_div_of_pos_right (by linarith) hkpos) hkε
  have hmem : (θ : UnitAddCircle) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hθ1]
    exact hθ2
  refine ⟨_, hmem, ?_⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  have e : (k : ℝ) * θ = w + j := by rw [hθ]; field_simp
  rw [e, AddCircle.coe_add, coe_int_zero, add_zero]

lemma irrational_ratio (hp : 2 ≤ p) (hq : 2 ≤ q) (hco : Nat.Coprime p q) :
    Irrational (Real.log q / Real.log p) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hLp : 0 < Real.log p := Real.log_pos hp1
  have hLq : 0 < Real.log q := Real.log_pos hq1
  rintro ⟨r, hr⟩
  have hrpos : 0 < r := by
    have : (0 : ℝ) < r := by rw [hr]; positivity
    exact_mod_cast this
  have hnum : 0 < r.num := Rat.num_pos.2 hrpos
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = r.num := ⟨r.num.toNat, Int.toNat_of_nonneg hnum.le⟩
  have haR : ((a : ℕ) : ℝ) = (r.num : ℝ) := by exact_mod_cast ha
  have h1 : (r.den : ℝ) * Real.log q = (a : ℝ) * Real.log p := by
    have h2 : (r : ℝ) = (r.num : ℝ) / r.den := by exact_mod_cast (Rat.num_div_den r).symm
    rw [h2, ← haR, div_eq_div_iff (by exact_mod_cast r.den_nz) hLp.ne'] at hr
    linarith
  have h3 : (q : ℝ) ^ r.den = (p : ℝ) ^ a := by
    have e1 : (q : ℝ) ^ r.den = Real.exp (r.den * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    have e2 : (p : ℝ) ^ a = Real.exp (a * Real.log p) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [e1, e2, h1]
  have h4 : q ^ r.den = p ^ a := by exact_mod_cast h3
  have h5 : Nat.Coprime (q ^ r.den) (p ^ a) := Nat.Coprime.pow _ _ hco.symm
  rw [← h4, Nat.coprime_self] at h5
  have h6 : 1 < q ^ r.den := Nat.one_lt_pow r.den_nz (by omega)
  omega

lemma dense_balance (hp : 2 ≤ p) (hq : 2 ≤ q) (hco : Nat.Coprime p q) (α β : ℝ) (hαβ : α < β)
    (A : ℕ) : ∃ a b : ℕ, A ≤ a ∧ (b : ℝ) * Real.log q - a * Real.log p ∈ Ioo α β := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hLp : 0 < Real.log p := Real.log_pos hp1
  have hLq : 0 < Real.log q := Real.log_pos hq1
  have : Fact (0 < Real.log p) := ⟨hLp⟩
  set g : AddCircle (Real.log p) := (Real.log q : AddCircle (Real.log p)) with hg
  have hdense : DenseRange (fun k : ℤ => k • g) := by
    have h1 := (AddCircle.denseRange_zsmul_coe_iff (a := Real.log q) (p := Real.log p)).2
      (irrational_ratio hp hq hco)
    exact h1
  set V : Set (AddCircle (Real.log p)) := (fun t : ℝ => (t : AddCircle (Real.log p))) '' Ioo α β
    with hV
  have hVo : IsOpen V := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨t0, ht0⟩ : (Ioo α β).Nonempty := nonempty_Ioo.2 hαβ
  have hmem : (t0 : AddCircle (Real.log p)) ∈ (AddSubgroup.zmultiples g).topologicalClosure := by
    have h1 : closure (range fun k : ℤ => k • g) = univ := hdense.closure_range
    have h2 : ((AddSubgroup.zmultiples g).topologicalClosure : Set (AddCircle (Real.log p)))
        = univ := by
      rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_zmultiples]
      exact h1
    rw [← SetLike.mem_coe, h2]
    exact mem_univ _
  have hcl : MapClusterPt (t0 : AddCircle (Real.log p)) atTop (fun k : ℕ => k • g) :=
    mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples.2 hmem
  have hfreq := hcl.frequently (hVo.mem_nhds ⟨t0, ht0, rfl⟩)
  obtain ⟨B, hB⟩ := exists_nat_gt ((β + (A + 1) * Real.log p) / Real.log q)
  obtain ⟨b, hbB, hbV⟩ := (frequently_atTop.1 hfreq) B
  obtain ⟨θ, hθ, hθe⟩ := hbV
  have h1 : (((b : ℝ) * Real.log q - θ : ℝ) : AddCircle (Real.log p)) = 0 := by
    have e1 : (((b : ℝ) * Real.log q : ℝ) : AddCircle (Real.log p)) = b • g := by
      rw [hg, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    rw [AddCircle.coe_sub, e1, ← hθe, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
  rw [zsmul_eq_mul] at hk
  have hkA : (A : ℝ) < k := by
    have h2 : β + (A + 1) * Real.log p < (b : ℝ) * Real.log q := by
      have h3 : (β + (A + 1) * Real.log p) / Real.log q < b :=
        lt_of_lt_of_le hB (by exact_mod_cast hbB)
      rwa [div_lt_iff₀ hLq] at h3
    have h4 : (A : ℝ) * Real.log p < k * Real.log p := by
      have := hθ.2
      linarith
    exact lt_of_mul_lt_mul_right h4 hLp.le
  have hkAz : (A : ℤ) < k := by exact_mod_cast hkA
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg (by omega)⟩
  refine ⟨a, b, by omega, ?_⟩
  have haR : (a : ℝ) = k := by exact_mod_cast ha
  have e : (b : ℝ) * Real.log q - a * Real.log p = θ := by rw [haR]; linarith
  rw [e]
  exact hθ

/-- One set with an interior point forces every window to give the whole circle. -/
theorem all_or_nothing (hp : 2 ≤ p) (hq : 2 ≤ q) (hco : Nat.Coprime p q) {I : Set ℝ}
    (hI : IsCompact I) (hint : (interior (Λ p q I)).Nonempty) {c d : ℝ} (hcd : c < d) :
    Λ p q (Icc c d) = univ := by
  set w : ℝ := (d - c) / 2 with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  obtain ⟨R, hR⟩ := hI.isBounded.subset_closedBall (0 : ℝ)
  have hIcc : I ⊆ Icc (-R) R := by
    intro t ht
    have := hR ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
    exact this
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * R / w)
  set J : ℕ → Set ℝ := fun k => Icc (-R + k * w) (-R + (k + 1) * w) with hJ
  have hcover : Λ p q I ⊆ ⋃ k ∈ Finset.range (K + 1), Λ p q (J k) := by
    rintro z ⟨t, ht, hcl⟩
    have htI := hIcc ht
    have h0 : 0 ≤ (t + R) / w := div_nonneg (by linarith [htI.1]) hw0.le
    set k := ⌊(t + R) / w⌋₊ with hk
    have hk1 : (k : ℝ) * w ≤ t + R := (le_div_iff₀ hw0).1 (Nat.floor_le h0)
    have hk2 : t + R < ((k : ℝ) + 1) * w := (div_lt_iff₀ hw0).1 (Nat.lt_floor_add_one _)
    have hkK : k < K + 1 := by
      have h1 : (t + R) / w ≤ 2 * R / w :=
        div_le_div_of_nonneg_right (by linarith [htI.2]) hw0.le
      have h2 : (k : ℝ) < K := lt_of_le_of_lt (le_trans (Nat.floor_le h0) h1) hK
      have h3 : k < K := by exact_mod_cast h2
      omega
    refine mem_biUnion (Finset.mem_range.2 hkK) ⟨t, ⟨by linarith, by linarith⟩, hcl⟩
  obtain ⟨k, -, hk⟩ := finite_cover_interior (Finset.range (K + 1)) (fun k => Λ p q (J k))
    (fun k _ => isClosed_Λ isCompact_Icc) isOpen_interior hint
    (interior_subset.trans hcover)
  obtain ⟨N, hN⟩ := expand isOpen_interior hk
  set e : ℝ := -R + k * w with he
  have hJk : J k = Icc e (e + w) := by
    rw [hJ, he]
    ring_nf
  obtain ⟨a, b, haA, hab⟩ := dense_balance hp hq hco (c - e) (d - e - w)
    (by rw [hw]; linarith) N
  apply eq_univ_of_forall
  intro z
  have hqb : ∃ z' : UnitAddCircle, (q ^ b) • z' = z := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨((t / (q : ℝ) ^ b : ℝ) : UnitAddCircle), ?_⟩
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (pow_ne_zero b hq0)]
  obtain ⟨z', hz'⟩ := hqb
  have hpa : N ≤ p ^ a := le_trans haA (Nat.lt_pow_self (by omega : 1 < p)).le
  obtain ⟨u, hu, huz⟩ := hN (p ^ a) hpa z'
  have huΛ : u ∈ Λ p q (Icc e (e + w)) := hJk ▸ interior_subset hu
  have h := invariant hp hco a b (J := Icc c d) (fun t ht => by
    constructor
    · linarith [ht.1, hab.1]
    · linarith [ht.2, hab.2]) huΛ
  have e2 : (p ^ a * q ^ b) • u = z := by
    rw [mul_comm, mul_nsmul', huz, hz']
  rwa [e2] at h

/-- Digits vanish at the places `n+1, …, M` just to the right of a fraction with `n` places. -/
lemma zero_digits {l n M : ℕ} (hl : 2 ≤ l) (ξ : ℝ) (r : ℤ) (h0 : (r : ℝ) ≤ (l : ℝ) ^ n * ξ)
    (h1 : (l : ℝ) ^ M * ξ < (l : ℝ) ^ (M - n) * r + 1) {k : ℕ} (hk1 : n < k) (hk2 : k ≤ M) :
    digit l ξ k = 0 := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  have hl0 : (0 : ℝ) < l := by linarith
  have hfl : ∀ j, n ≤ j → j ≤ M → ⌊(l : ℝ) ^ j * ξ⌋ = (l : ℤ) ^ (j - n) * r := by
    intro j hj1 hj2
    rw [Int.floor_eq_iff]
    push_cast
    have e1 : (l : ℝ) ^ j = (l : ℝ) ^ (j - n) * (l : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hj1]
    constructor
    · rw [e1, mul_assoc]
      exact mul_le_mul_of_nonneg_left h0 (by positivity)
    · have e2 : (l : ℝ) ^ M = (l : ℝ) ^ (M - j) * (l : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj2]
      have e3 : (l : ℝ) ^ (M - n) = (l : ℝ) ^ (M - j) * (l : ℝ) ^ (j - n) := by
        rw [← pow_add]
        congr 1
        omega
      have h2 : (l : ℝ) ^ (M - j) * ((l : ℝ) ^ j * ξ)
          < (l : ℝ) ^ (M - j) * ((l : ℝ) ^ (j - n) * r + 1) := by
        have h3 : (1 : ℝ) ≤ (l : ℝ) ^ (M - j) := one_le_pow₀ hl1
        calc (l : ℝ) ^ (M - j) * ((l : ℝ) ^ j * ξ) = (l : ℝ) ^ M * ξ := by rw [e2]; ring
          _ < (l : ℝ) ^ (M - n) * r + 1 := h1
          _ ≤ (l : ℝ) ^ (M - n) * r + (l : ℝ) ^ (M - j) := by linarith
          _ = (l : ℝ) ^ (M - j) * ((l : ℝ) ^ (j - n) * r + 1) := by rw [e3]; ring
      exact lt_of_mul_lt_mul_left h2 (by positivity)
  unfold digit
  rw [hfl k hk1.le hk2, hfl (k - 1) (by omega) (by omega)]
  have e : k - n = (k - 1 - n) + 1 := by omega
  rw [e, pow_succ]
  ring

/-- If every window gives the whole circle, generic numbers have long intervals of zeros. -/
theorem generic (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q)
    (hall : ∀ c d : ℝ, c < d → Λ p q (Icc c d) = univ) :
    ∀ᶠ ξ in residual ℝ, ∀ g : ℝ, 0 < g → ∀ N : ℕ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      (∀ l : ℕ, l = p ∨ l = q → ∀ k : ℕ, Y < k * Real.log l → (k : ℝ) * Real.log l ≤ 2 * Y →
        digit l ξ k = 0) ∧
      (∀ l : ℕ, l = p ∨ l = q → ∀ k : ℕ, Y < k * Real.log l → (k : ℝ) * Real.log l ≤ 2 * Y - g →
        digit l ξ k = 0 ∧ digit l ξ (k + 1) = 0) := by
  have hq : 2 ≤ q := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hLp : 0 < Real.log p := Real.log_pos hp1
  have hLq : 0 < Real.log q := Real.log_pos hq1
  set η : ℕ → ℝ := fun j => min (1 / ((j : ℝ) + 1)) (Real.log q / 2) with hη
  have hη0 : ∀ j, 0 < η j := fun j => lt_min (by positivity) (by linarith)
  set w : ℕ → ℕ → ℝ := fun n m =>
    min (1 / (p : ℝ) ^ (2 * n)) (1 / (q : ℝ) ^ (2 * m) - 1 / ((p : ℝ) ^ n * (q : ℝ) ^ m)) with hw
  set U : ℕ → ℕ → Set ℝ := fun N j =>
    {ξ | ∃ n m : ℕ, ∃ r s : ℤ, N ≤ n ∧ 0 < δ p q n m ∧ δ p q n m < η j ∧
      r * (q : ℤ) ^ m - s * (p : ℤ) ^ n = 1 ∧
      ξ ∈ Ioo ((r : ℝ) / (p : ℝ) ^ n) ((r : ℝ) / (p : ℝ) ^ n + w n m)} with hU
  have hUo : ∀ N j, IsOpen (U N j) := by
    intro N j
    rw [isOpen_iff_mem_nhds]
    rintro ξ ⟨n, m, r, s, h1, h2, h3, h4, h5⟩
    exact mem_of_superset (isOpen_Ioo.mem_nhds h5)
      (fun y hy => ⟨n, m, r, s, h1, h2, h3, h4, hy⟩)
  have hwpos : ∀ n m, 0 < δ p q n m → 0 < w n m := by
    intro n m hd
    have h1 : (q : ℝ) ^ m < (p : ℝ) ^ n := by
      have e1 : (q : ℝ) ^ m = Real.exp (m * Real.log q) := by
        rw [Real.exp_nat_mul, Real.exp_log hq0]
      have e2 : (p : ℝ) ^ n = Real.exp (n * Real.log p) := by
        rw [Real.exp_nat_mul, Real.exp_log hp0]
      rw [e1, e2]
      apply Real.exp_lt_exp.2
      unfold δ at hd
      linarith
    apply lt_min (by positivity)
    rw [sub_pos, pow_mul', sq]
    apply one_div_lt_one_div_of_lt (by positivity)
    exact mul_lt_mul_of_pos_right h1 (by positivity)
  have hUd : ∀ N j, Dense (U N j) := by
    intro N j
    rw [dense_iff_inter_open]
    intro O hO ⟨t, ht⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO t ht
    set V : Set UnitAddCircle := (fun y : ℝ => (y : UnitAddCircle)) '' Metric.ball t ε with hV
    have hVo : IsOpen V := QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
    have htV : (t : UnitAddCircle) ∈ V := ⟨t, Metric.mem_ball_self hε, rfl⟩
    have hmem : (t : UnitAddCircle) ∈ Λ p q (Icc (η j / 4) (η j / 2)) := by
      rw [hall _ _ (by linarith [hη0 j])]
      exact mem_univ _
    obtain ⟨τ, hτ, hcl⟩ := hmem
    have hnhds : V ×ˢ Ioo (0 : ℝ) (η j) ∈ 𝓝 ((t : UnitAddCircle), τ) :=
      prod_mem_nhds (hVo.mem_nhds htV)
        (Ioo_mem_nhds (by linarith [hτ.1, hη0 j]) (by linarith [hτ.2, hη0 j]))
    have hfreq := hcl.frequently hnhds
    obtain ⟨nm, hge, hmemf⟩ := (frequently_atTop.1 hfreq) (N, 0)
    obtain ⟨hxV, hdel⟩ := hmemf
    set n := nm.1 with hn
    set m := nm.2 with hm
    have hNn : N ≤ n := (Prod.le_def.1 hge).1
    obtain ⟨θ, hθ, hθe⟩ := hxV
    obtain ⟨u, hu, hxu⟩ := x_spec hp hco n m
    have h1 : ((θ - (u : ℝ) / (p : ℝ) ^ n : ℝ) : UnitAddCircle) = 0 := by
      have hθx : (θ : UnitAddCircle) = x p q n m := hθe
      rw [AddCircle.coe_sub, hθx, hxu, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
    rw [zsmul_eq_mul, mul_one] at hk
    set r : ℤ := u + k * (p : ℤ) ^ n with hr
    have hpn : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n hp0.ne'
    have hrθ : (r : ℝ) / (p : ℝ) ^ n = θ := by
      rw [hr]
      push_cast
      rw [add_div, mul_div_assoc, div_self hpn, mul_one]
      linarith
    have hs : ∃ s : ℤ, r * (q : ℤ) ^ m - s * (p : ℤ) ^ n = 1 := by
      have h2 : ((r * (q : ℤ) ^ m - 1 : ℤ) : ZMod (p ^ n)) = 0 := by
        have h3 : ((p : ZMod (p ^ n))) ^ n = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_self]
        push_cast [hr]
        rw [h3, mul_zero, add_zero]
        have h4 : (u : ZMod (p ^ n)) * (q : ZMod (p ^ n)) ^ m = 1 := by
          simpa using hu
        rw [h4, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      obtain ⟨s, hs⟩ := h2
      refine ⟨s, ?_⟩
      push_cast at hs
      linear_combination hs
    obtain ⟨s, hs⟩ := hs
    have hwp := hwpos n m hdel.1
    set y : ℝ := θ + min (w n m / 2) ((t + ε - θ) / 2) with hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ
    have hmin0 : 0 < min (w n m / 2) ((t + ε - θ) / 2) :=
      lt_min (by linarith) (by linarith [hθ.2])
    have hmin1 := min_le_left (w n m / 2) ((t + ε - θ) / 2)
    have hmin2 := min_le_right (w n m / 2) ((t + ε - θ) / 2)
    refine ⟨y, hball ?_, n, m, r, s, hNn, hdel.1, hdel.2, hs, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2]
    · rw [hrθ]
      constructor <;> linarith
  have hres : ∀ᶠ ξ in residual ℝ, ∀ N j : ℕ, ξ ∈ U N j := by
    rw [eventually_countable_forall]
    intro N
    rw [eventually_countable_forall]
    intro j
    exact residual_of_dense_open (hUo N j) (hUd N j)
  filter_upwards [hres] with ξ hξ g hg N
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < g / 2 by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / Real.log p)
  obtain ⟨n, m, r, s, hMn, hd0, hd1, hrs, hξ1, hξ2⟩ := hξ M j
  set Y : ℝ := n * Real.log p with hY
  have hYm : Y = m * Real.log q + δ p q n m := by rw [hY]; unfold δ; ring
  have hdg : δ p q n m < g / 2 := lt_trans (lt_of_lt_of_le hd1 (min_le_left _ _)) hj
  have hdq : δ p q n m < Real.log q / 2 := lt_of_lt_of_le hd1 (min_le_right _ _)
  have hNY : (N : ℝ) ≤ Y := by
    rw [div_lt_iff₀ hLp] at hM
    have : (M : ℝ) ≤ n := by exact_mod_cast hMn
    have := mul_le_mul_of_nonneg_right this hLp.le
    linarith
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hqm : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hrsR : (r : ℝ) * (q : ℝ) ^ m - s * (p : ℝ) ^ n = 1 := by exact_mod_cast hrs
  have hsq : (s : ℝ) / (q : ℝ) ^ m = r / (p : ℝ) ^ n - 1 / ((p : ℝ) ^ n * (q : ℝ) ^ m) := by
    field_simp
    linear_combination -hrsR
  have hw1 : w n m ≤ 1 / (p : ℝ) ^ (2 * n) := min_le_left _ _
  have hw2 : w n m ≤ 1 / (q : ℝ) ^ (2 * m) - 1 / ((p : ℝ) ^ n * (q : ℝ) ^ m) := min_le_right _ _
  -- the base p
  have dp : ∀ k, n < k → k ≤ 2 * n → digit p ξ k = 0 := by
    intro k hk1 hk2
    apply zero_digits (n := n) (M := 2 * n) hp ξ r ?_ ?_ hk1 hk2
    · rw [div_lt_iff₀ hpn] at hξ1
      linarith
    · rw [show 2 * n - n = n by omega]
      have h1 : ξ < r / (p : ℝ) ^ n + 1 / (p : ℝ) ^ (2 * n) := lt_of_lt_of_le hξ2 (by linarith)
      have e : (p : ℝ) ^ (2 * n) * (r / (p : ℝ) ^ n + 1 / (p : ℝ) ^ (2 * n))
          = (p : ℝ) ^ n * r + 1 := by
        rw [two_mul, pow_add]
        field_simp
      calc (p : ℝ) ^ (2 * n) * ξ
          < (p : ℝ) ^ (2 * n) * (r / (p : ℝ) ^ n + 1 / (p : ℝ) ^ (2 * n)) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = _ := e
  -- the base q
  have dq : ∀ k, m < k → k ≤ 2 * m → digit q ξ k = 0 := by
    intro k hk1 hk2
    have hlow : (s : ℝ) / (q : ℝ) ^ m < ξ := by
      rw [hsq]
      have : (0 : ℝ) < 1 / ((p : ℝ) ^ n * (q : ℝ) ^ m) := by positivity
      linarith
    have hhigh : ξ < s / (q : ℝ) ^ m + 1 / (q : ℝ) ^ (2 * m) := by
      rw [hsq]
      linarith
    apply zero_digits (n := m) (M := 2 * m) hq ξ s ?_ ?_ hk1 hk2
    · rw [div_lt_iff₀ hqm] at hlow
      linarith
    · rw [show 2 * m - m = m by omega]
      have e : (q : ℝ) ^ (2 * m) * (s / (q : ℝ) ^ m + 1 / (q : ℝ) ^ (2 * m))
          = (q : ℝ) ^ m * s + 1 := by
        rw [two_mul, pow_add]
        field_simp
      calc (q : ℝ) ^ (2 * m) * ξ
          < (q : ℝ) ^ (2 * m) * (s / (q : ℝ) ^ m + 1 / (q : ℝ) ^ (2 * m)) :=
            mul_lt_mul_of_pos_left hhigh (by positivity)
        _ = _ := e
  have placesp : ∀ k : ℕ, Y < k * Real.log p → n < k := by
    intro k hk
    rw [hY] at hk
    exact_mod_cast lt_of_mul_lt_mul_right hk hLp.le
  have placesq : ∀ k : ℕ, Y < k * Real.log q → m < k := by
    intro k hk
    have h1 : (m : ℝ) * Real.log q < k * Real.log q := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right h1 hLq.le
  refine ⟨Y, hNY, ?_, ?_⟩
  · intro l hl k hk1 hk2
    rcases hl with rfl | rfl
    · refine dp k (placesp k hk1) ?_
      have h1 : (k : ℝ) * Real.log l ≤ ((2 * n : ℕ) : ℝ) * Real.log l := by
        push_cast
        linarith
      exact_mod_cast le_of_mul_le_mul_right h1 hLp
    · refine dq k (placesq k hk1) ?_
      have h1 : (k : ℝ) * Real.log l < ((2 * m + 1 : ℕ) : ℝ) * Real.log l := by
        push_cast
        linarith
      have h2 : k < 2 * m + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hLq.le
      omega
  · intro l hl k hk1 hk2
    rcases hl with rfl | rfl
    · have h0 := placesp k hk1
      have h1 : (k : ℝ) * Real.log l < ((2 * n : ℕ) : ℝ) * Real.log l := by
        push_cast
        linarith
      have h2 : k < 2 * n := by exact_mod_cast lt_of_mul_lt_mul_right h1 hLp.le
      exact ⟨dp k h0 (by omega), dp (k + 1) (by omega) (by omega)⟩
    · have h0 := placesq k hk1
      have h1 : (k : ℝ) * Real.log l < ((2 * m : ℕ) : ℝ) * Real.log l := by
        push_cast
        linarith
      have h2 : k < 2 * m := by exact_mod_cast lt_of_mul_lt_mul_right h1 hLq.le
      exact ⟨dq k h0 (by omega), dq (k + 1) (by omega) (by omega)⟩

/-- If no set `Λ p q I` has an interior point, the numbers with long intervals without changes form
a nowhere dense set. -/
theorem sparse (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q)
    (hnone : ∀ I : Set ℝ, IsCompact I → interior (Λ p q I) = ∅) (g : ℝ) (_hg : 0 ≤ g) :
    IsNowhereDense {ξ : ℝ | Irrational ξ ∧ ∀ N : ℕ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      ∀ l : ℕ, l = p ∨ l = q → ∀ k : ℕ, Y < k * Real.log l → (k : ℝ) * Real.log l ≤ 2 * Y - g →
        digit l ξ k = digit l ξ (k + 1)} := by
  have hq : 2 ≤ q := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hLp : 0 < Real.log p := Real.log_pos hp1
  have hLq : 0 < Real.log q := Real.log_pos hq1
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hqm : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set G : ℝ := ((p : ℝ) - 1) * ((q : ℝ) - 1) with hG
  have hG0 : 0 < G := mul_pos hpm hqm
  set B : ℕ := ⌈2 * G * Real.exp g⌉₊ with hB
  set I0 : Set ℝ := Icc (-Real.log p) (Real.log q) with hI0
  have hΛc : IsClosed (Λ p q I0) := isClosed_Λ isCompact_Icc
  set Ns : Finset ℤ := (Finset.Icc (-(B : ℤ)) B).erase 0 with hNs
  set φ : ℝ → UnitAddCircle := fun ξ => ((G * ξ : ℝ) : UnitAddCircle) with hφ
  have hφc : Continuous φ := (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  have hφo : IsOpenMap φ :=
    (QuotientAddGroup.isOpenMap_coe).comp (Homeomorph.mulLeft₀ G hG0.ne').isOpenMap
  set S : ℤ → Set UnitAddCircle := fun N => (fun z : UnitAddCircle => N • z) '' Λ p q I0 with hS
  have hSc : ∀ N, IsClosed (S N) := fun N =>
    (hΛc.isCompact.image (continuous_zsmul N)).isClosed
  set K : Set ℝ := ⋃ N ∈ Ns, φ ⁻¹' S N with hK
  have hKc : IsClosed K :=
    Ns.finite_toSet.isClosed_biUnion (fun N _ => (hSc N).preimage hφc)
  -- the images have no interior
  have hSint : ∀ N : ℤ, N ≠ 0 → ∀ V : Set UnitAddCircle, IsOpen V → V ⊆ S N → V = ∅ := by
    intro N hN V hV hVS
    by_contra hne
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
    set k : ℕ := N.natAbs with hk
    have hk0 : 0 < k := Int.natAbs_pos.2 hN
    have hsurj : ∃ u : UnitAddCircle, N • u = v := by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
      refine ⟨((t / N : ℝ) : UnitAddCircle), ?_⟩
      have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hNR]
    obtain ⟨u0, hu0⟩ := hsurj
    set W : Set UnitAddCircle := (fun z : UnitAddCircle => N • z) ⁻¹' V with hW
    have hWo : IsOpen W := hV.preimage (continuous_zsmul N)
    have hWne : W.Nonempty := ⟨u0, by rw [hW, mem_preimage, hu0]; exact hv⟩
    set T : ℕ → Set UnitAddCircle := fun j =>
      (Homeomorph.addRight (((j : ℝ) / k * 1 : ℝ) : UnitAddCircle)) '' Λ p q I0 with hT
    have hcover : W ⊆ ⋃ j ∈ Finset.range k, T j := by
      intro u hu
      obtain ⟨lam, hlam, h⟩ := hVS hu
      simp only at h
      have h1 : N • (u - lam) = 0 := by rw [zsmul_sub, ← h, sub_self]
      have h2 : k • (u - lam) = 0 := by
        have h3 : (k : ℤ) • (u - lam) = 0 := by
          rcases Int.natAbs_eq N with he | he
          · rw [hk, ← he]; exact h1
          · rw [he, neg_zsmul, neg_eq_zero] at h1; exact h1
        rwa [natCast_zsmul] at h3
      obtain ⟨j, hj, hje⟩ := (AddCircle.nsmul_eq_zero_iff hk0).1 h2
      refine mem_biUnion (Finset.mem_range.2 hj) ⟨lam, hlam, ?_⟩
      change lam + _ = u
      rw [hje]
      exact add_sub_cancel lam u
    obtain ⟨j, -, hj⟩ := finite_cover_interior (Finset.range k) T
      (fun j _ => (Homeomorph.addRight _).isClosedMap _ hΛc) hWo hWne hcover
    rw [hT] at hj
    simp only at hj
    rw [← Homeomorph.image_interior, image_nonempty] at hj
    rw [hnone I0 isCompact_Icc] at hj
    exact not_nonempty_empty hj
  have hKint : interior K = ∅ := by
    by_contra hne
    obtain ⟨N, hN, hint⟩ := finite_cover_interior Ns (fun N => φ ⁻¹' S N)
      (fun N _ => (hSc N).preimage hφc) isOpen_interior (nonempty_iff_ne_empty.2 hne)
      interior_subset
    have hN0 : N ≠ 0 := (Finset.mem_erase.1 hN).1
    have h1 := hSint N hN0 (φ '' interior (φ ⁻¹' S N)) (hφo _ isOpen_interior)
      (image_subset_iff.2 interior_subset)
    exact (hint.image φ).ne_empty h1
  -- the set lies in K
  have hsub : {ξ : ℝ | Irrational ξ ∧ ∀ N : ℕ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      ∀ l : ℕ, l = p ∨ l = q → ∀ k : ℕ, Y < k * Real.log l → (k : ℝ) * Real.log l ≤ 2 * Y - g →
        digit l ξ k = digit l ξ (k + 1)} ⊆ K := by
    rintro ξ ⟨hirr, hY⟩
    -- the distance of G ξ from the integers
    set Gn : ℕ := (p - 1) * (q - 1) with hGn
    have hGn0 : Gn ≠ 0 := by rw [hGn]; exact Nat.mul_ne_zero (by omega) (by omega)
    have hGnR : (Gn : ℝ) = G := by
      rw [hGn, hG, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 1 ≤ q)]
      simp
    have hGirr : Irrational (G * ξ) := by
      rw [← hGnR, mul_comm]
      exact hirr.mul_natCast hGn0
    set d0 : ℝ := |G * ξ - round (G * ξ)| with hd0
    have hd0pos : 0 < d0 := by
      rw [hd0, abs_pos, sub_ne_zero]
      exact hGirr.ne_int _
    -- for large Y the data at the height Y
    set Y1 : ℝ := max g ((g - Real.log (d0 / (2 * G))) / 2 + 1) with hY1
    have data : ∀ j : ℕ, ∃ (n m : ℕ) (N : ℤ) (a : ℝ), j ≤ n ∧ j ≤ m ∧ N ∈ Ns ∧ δ p q n m ∈ I0 ∧
        N • x p q n m = ((a : ℝ) : UnitAddCircle) ∧ |a - G * ξ| ≤ G * Real.exp (g - 2 * j) := by
      intro j
      obtain ⟨J, hJ⟩ := exists_nat_gt
        (max Y1 (max (((j : ℝ) + 1) * Real.log p) (max (((j : ℝ) + 1) * Real.log q) j)))
      obtain ⟨Y, hJY, hch⟩ := hY J
      have hbig := lt_of_lt_of_le hJ hJY
      have hY1Y : Y1 < Y := lt_of_le_of_lt (le_max_left _ _) hbig
      have hrest := lt_of_le_of_lt (le_max_right _ _) hbig
      have hjp : ((j : ℝ) + 1) * Real.log p < Y := lt_of_le_of_lt (le_max_left _ _) hrest
      have hrest2 := lt_of_le_of_lt (le_max_right _ _) hrest
      have hjq : ((j : ℝ) + 1) * Real.log q < Y := lt_of_le_of_lt (le_max_left _ _) hrest2
      have hjY : (j : ℝ) < Y := lt_of_le_of_lt (le_max_right _ _) hrest2
      have hgY : g < Y := lt_of_le_of_lt (le_max_left _ _) hY1Y
      have hY0 : 0 ≤ Y := by linarith
      have h2Yg : 0 ≤ 2 * Y - g := by linarith
      have base : ∀ l : ℕ, l = p ∨ l = q → 2 ≤ l → ∃ A : ℤ,
          |ξ - A / (((l : ℝ) - 1) * (l : ℝ) ^ ⌊Y / Real.log l⌋₊)| ≤ Real.exp (g - 2 * Y) := by
        intro l hl h2l
        have hl1 : (1 : ℝ) < l := by exact_mod_cast (by omega : 1 < l)
        have hl0 : (0 : ℝ) < l := by linarith
        have hL : 0 < Real.log l := Real.log_pos hl1
        have hnM : ⌊Y / Real.log l⌋₊ ≤ ⌊(2 * Y - g) / Real.log l⌋₊ :=
          Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hL.le)
        obtain ⟨A, hA⟩ := approx h2l hnM ξ (fun k hk1 hk2 => by
          apply hch l hl k
          · have := (Nat.floor_lt (div_nonneg hY0 hL.le)).1 hk1
            rwa [div_lt_iff₀ hL] at this
          · have := (Nat.le_floor_iff (div_nonneg h2Yg hL.le)).1 hk2
            rwa [le_div_iff₀ hL] at this)
        refine ⟨A, hA.trans ?_⟩
        have h1 := Nat.lt_floor_add_one ((2 * Y - g) / Real.log l)
        rw [div_lt_iff₀ hL] at h1
        have h2 : (l : ℝ) ^ (⌊(2 * Y - g) / Real.log l⌋₊ + 1)
            = Real.exp (((⌊(2 * Y - g) / Real.log l⌋₊ + 1 : ℕ) : ℝ) * Real.log l) := by
          rw [Real.exp_nat_mul, Real.exp_log hl0]
        have h3 : Real.exp (g - 2 * Y) = (Real.exp (2 * Y - g))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [h2, h3, one_div]
        apply inv_anti₀ (Real.exp_pos _)
        apply Real.exp_le_exp.2
        push_cast
        exact h1.le
      obtain ⟨Ap, hAp⟩ := base p (Or.inl rfl) hp
      obtain ⟨Aq, hAq⟩ := base q (Or.inr rfl) hq
      set n := ⌊Y / Real.log p⌋₊ with hn
      set m := ⌊Y / Real.log q⌋₊ with hm
      have hnj : j ≤ n := by
        apply Nat.le_floor
        rw [le_div_iff₀ hLp]
        nlinarith
      have hmj : j ≤ m := by
        apply Nat.le_floor
        rw [le_div_iff₀ hLq]
        nlinarith
      have hn1 : (n : ℝ) * Real.log p ≤ Y := by
        have := Nat.floor_le (div_nonneg hY0 hLp.le)
        rwa [← hn, le_div_iff₀ hLp] at this
      have hn2 : Y < ((n : ℝ) + 1) * Real.log p := by
        have := Nat.lt_floor_add_one (Y / Real.log p)
        rwa [← hn, div_lt_iff₀ hLp] at this
      have hm1 : (m : ℝ) * Real.log q ≤ Y := by
        have := Nat.floor_le (div_nonneg hY0 hLq.le)
        rwa [← hm, le_div_iff₀ hLq] at this
      have hm2 : Y < ((m : ℝ) + 1) * Real.log q := by
        have := Nat.lt_floor_add_one (Y / Real.log q)
        rwa [← hm, div_lt_iff₀ hLq] at this
      have hpnY : (p : ℝ) ^ n ≤ Real.exp Y := by
        have e : (p : ℝ) ^ n = Real.exp (n * Real.log p) := by
          rw [Real.exp_nat_mul, Real.exp_log hp0]
        rw [e]; exact Real.exp_le_exp.2 hn1
      have hqmY : (q : ℝ) ^ m ≤ Real.exp Y := by
        have e : (q : ℝ) ^ m = Real.exp (m * Real.log q) := by
          rw [Real.exp_nat_mul, Real.exp_log hq0]
        rw [e]; exact Real.exp_le_exp.2 hm1
      set αp : ℝ := Ap / (((p : ℝ) - 1) * (p : ℝ) ^ n) with hαp
      set αq : ℝ := Aq / (((q : ℝ) - 1) * (q : ℝ) ^ m) with hαq
      set N : ℤ := Ap * ((q : ℤ) - 1) * (q : ℤ) ^ m - Aq * ((p : ℤ) - 1) * (p : ℤ) ^ n with hNdef
      have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
      have hqmm : (0 : ℝ) < (q : ℝ) ^ m := by positivity
      have hNR : (N : ℝ) = G * ((p : ℝ) ^ n * (q : ℝ) ^ m) * (αp - αq) := by
        rw [hNdef, hαp, hαq, hG]
        push_cast
        field_simp
      have hGp : G * αp = (Ap : ℝ) * ((q : ℝ) - 1) / (p : ℝ) ^ n := by
        rw [hαp, hG]; field_simp
      have hclose : |G * αp - G * ξ| ≤ G * Real.exp (g - 2 * Y) := by
        rw [← mul_sub, abs_mul, abs_of_pos hG0, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hAp hG0.le
      have hN0 : N ≠ 0 := by
        intro h0
        have heq : αp = αq := by
          have : G * ((p : ℝ) ^ n * (q : ℝ) ^ m) * (αp - αq) = 0 := by rw [← hNR, h0]; simp
          rcases mul_eq_zero.1 this with h1 | h1
          · exact absurd h1 (mul_pos hG0 (mul_pos hpn hqmm)).ne'
          · linarith
        have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ m) :=
          (Nat.isCoprime_iff_coprime.2 hco).pow
        obtain ⟨u, v, huv⟩ := hcop
        set z : ℤ := u * (((q : ℤ) - 1) * Ap) + v * (((p : ℤ) - 1) * Aq) with hz
        have huvR : (u : ℝ) * (p : ℝ) ^ n + v * (q : ℝ) ^ m = 1 := by exact_mod_cast huv
        have g1 : G * αp * (p : ℝ) ^ n = ((q : ℝ) - 1) * Ap := by
          rw [hαp, hG]; field_simp
        have g2 : G * αp * (q : ℝ) ^ m = ((p : ℝ) - 1) * Aq := by
          rw [heq, hαq, hG]; field_simp
        have hzR : (z : ℝ) = G * αp := by
          rw [hz]
          push_cast
          linear_combination (-(u : ℝ)) * g1 + (-(v : ℝ)) * g2 + (G * αp) * huvR
        have h1 : d0 ≤ |G * ξ - z| := round_le _ _
        rw [hzR, abs_sub_comm] at h1
        have h2 : G * Real.exp (g - 2 * Y) < d0 := by
          have h3 : g - 2 * Y < Real.log (d0 / (2 * G)) := by
            have := lt_of_le_of_lt (le_max_right g _) hY1Y
            linarith
          have h4 := Real.exp_lt_exp.2 h3
          rw [Real.exp_log (div_pos hd0pos (by linarith))] at h4
          have h5 := mul_lt_mul_of_pos_left h4 hG0
          have e : G * (d0 / (2 * G)) = d0 / 2 := by field_simp
          rw [e] at h5
          linarith
        exact absurd (lt_of_le_of_lt (h1.trans hclose) h2) (lt_irrefl _)
      have hNB : |(N : ℝ)| ≤ 2 * G * Real.exp g := by
        rw [hNR, abs_mul, abs_of_pos (mul_pos hG0 (mul_pos hpn hqmm))]
        have h1 : |αp - αq| ≤ 2 * Real.exp (g - 2 * Y) := by
          have h2 := abs_sub_le αp ξ αq
          rw [abs_sub_comm αp ξ] at h2
          linarith
        have h3 : (p : ℝ) ^ n * (q : ℝ) ^ m ≤ Real.exp Y * Real.exp Y :=
          mul_le_mul hpnY hqmY hqmm.le (Real.exp_pos _).le
        have h4 : Real.exp Y * Real.exp Y * Real.exp (g - 2 * Y) = Real.exp g := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc G * ((p : ℝ) ^ n * (q : ℝ) ^ m) * |αp - αq|
            ≤ G * (Real.exp Y * Real.exp Y) * (2 * Real.exp (g - 2 * Y)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h3 hG0.le) h1 (abs_nonneg _)
                (mul_nonneg hG0.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
          _ = 2 * G * (Real.exp Y * Real.exp Y * Real.exp (g - 2 * Y)) := by ring
          _ = 2 * G * Real.exp g := by rw [h4]
      have hNmem : N ∈ Ns := by
        refine Finset.mem_erase.2 ⟨hN0, Finset.mem_Icc.2 (abs_le.1 ?_)⟩
        have h1 : |(N : ℝ)| ≤ (B : ℝ) := hNB.trans (Nat.le_ceil _)
        exact_mod_cast h1
      have hdel : δ p q n m ∈ I0 := by
        unfold δ
        constructor
        · linarith
        · linarith
      have hx : N • x p q n m = ((G * αp : ℝ) : UnitAddCircle) := by
        obtain ⟨u, hu, hxu⟩ := x_spec hp hco n m
        have h1 : ((Ap * ((q : ℤ) - 1) - N * u : ℤ) : ZMod (p ^ n)) = 0 := by
          have h3 : ((p : ZMod (p ^ n))) ^ n = 0 := by
            rw [← Nat.cast_pow, ZMod.natCast_self]
          have h4 : (u : ZMod (p ^ n)) * (q : ZMod (p ^ n)) ^ m = 1 := by simpa using hu
          rw [hNdef]
          push_cast
          rw [h3]
          linear_combination (-((Ap : ZMod (p ^ n)) * ((q : ZMod (p ^ n)) - 1))) * h4
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
        obtain ⟨k, hk⟩ := h1
        have hkR : (Ap : ℝ) * ((q : ℝ) - 1) - N * u = (p : ℝ) ^ n * k := by exact_mod_cast hk
        have e : G * αp = (N : ℤ) • ((u : ℝ) / (p : ℝ) ^ n) + k := by
          rw [hGp, zsmul_eq_mul, ← mul_div_assoc, div_add' _ _ _ hpn.ne',
            div_left_inj' hpn.ne']
          linear_combination hkR
        rw [e, AddCircle.coe_add, coe_int_zero, add_zero, AddCircle.coe_zsmul, hxu]
      refine ⟨n, m, N, G * αp, hnj, hmj, hNmem, hdel, hx, hclose.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hG0.le
      exact Real.exp_le_exp.2 (by linarith)
    choose nn mm NN aa hnn hmm hNN hdd hxx haa using data
    -- one value of N occurs again and again
    have hfreq : ∃ N ∈ Ns, ∃ᶠ j in atTop, NN j = N := by
      by_contra h
      push Not at h
      have h1 : ∀ᶠ j in atTop, ∀ N ∈ Ns, NN j ≠ N := by
        rw [eventually_all_finset]
        intro N hN
        exact h N hN
      obtain ⟨j, hj⟩ := h1.exists
      exact hj (NN j) (hNN j) rfl
    obtain ⟨N, hN, hf⟩ := hfreq
    set F : Filter ℕ := atTop ⊓ 𝓟 {j | NN j = N} with hF
    have : F.NeBot := frequently_mem_iff_neBot.1 hf
    set u : ℕ → UnitAddCircle × ℝ := fun j => f p q (nn j, mm j) with hu
    have hKcomp : IsCompact ((univ : Set UnitAddCircle) ×ˢ I0) := isCompact_univ.prod isCompact_Icc
    have hmap : map u F ≤ 𝓟 ((univ : Set UnitAddCircle) ×ˢ I0) := by
      rw [le_principal_iff, mem_map]
      exact univ_mem' (fun j => ⟨mem_univ _, hdd j⟩)
    obtain ⟨a, ha, hcl⟩ := hKcomp.exists_mapClusterPt hmap
    have hnm : Tendsto (fun j => (nn j, mm j)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact (tendsto_atTop_mono hnn tendsto_id).prodMk (tendsto_atTop_mono hmm tendsto_id)
    have hclf : MapClusterPt a atTop (f p q) :=
      MapClusterPt.of_comp (φ := fun j => (nn j, mm j)) (p := F)
        (hnm.mono_left inf_le_left) hcl
    have haΛ : a.1 ∈ Λ p q I0 := ⟨a.2, ha.2, hclf⟩
    -- the limit
    have hlim : Tendsto (fun j => N • (u j).1) F (𝓝 ((G * ξ : ℝ) : UnitAddCircle)) := by
      have h1 : Tendsto aa atTop (𝓝 (G * ξ)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
          (g := fun j : ℕ => G * Real.exp (g - 2 * j)) ?_
        · rw [Real.norm_eq_abs]; exact haa j
        · have h2 : Tendsto (fun j : ℕ => g - 2 * (j : ℝ)) atTop atBot := by
            have h3 : Tendsto (fun j : ℕ => 2 * (j : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
            have h4 : Tendsto (fun j : ℕ => g + -(2 * (j : ℝ))) atTop atBot :=
              tendsto_atBot_add_const_left atTop g (tendsto_neg_atTop_atBot.comp h3)
            simpa [sub_eq_add_neg] using h4
          have h5 := (Real.tendsto_exp_atBot.comp h2).const_mul G
          rw [mul_zero] at h5
          exact h5
      have h6 : Tendsto (fun j => ((aa j : ℝ) : UnitAddCircle)) F
          (𝓝 ((G * ξ : ℝ) : UnitAddCircle)) :=
        ((AddCircle.continuous_mk' 1).tendsto _).comp (h1.mono_left inf_le_left)
      refine h6.congr' ?_
      have h7 : ∀ᶠ j in F, NN j = N := mem_inf_of_right (mem_principal_self _)
      filter_upwards [h7] with j hj
      rw [← hxx j, hj]
      rfl
    have hcl1 : MapClusterPt a.1 F (fun j => (u j).1) := hcl.continuousAt_comp continuousAt_fst
    have hcl2 : MapClusterPt (N • a.1) F (fun j => N • (u j).1) :=
      hcl1.continuousAt_comp (continuous_zsmul N).continuousAt
    have heq : N • a.1 = ((G * ξ : ℝ) : UnitAddCircle) := by
      have h1 : ClusterPt (N • a.1) (𝓝 ((G * ξ : ℝ) : UnitAddCircle)) :=
        ClusterPt.mono hcl2 hlim
      exact eq_of_nhds_neBot h1
    exact mem_biUnion hN ⟨a.1, haΛ, heq⟩
  have hcl : closure {ξ : ℝ | Irrational ξ ∧ ∀ N : ℕ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      ∀ l : ℕ, l = p ∨ l = q → ∀ k : ℕ, Y < k * Real.log l → (k : ℝ) * Real.log l ≤ 2 * Y - g →
        digit l ξ k = digit l ξ (k + 1)} ⊆ K := closure_minimal hsub hKc
  unfold IsNowhereDense
  exact subset_empty_iff.1 (hKint ▸ interior_mono hcl)

end TwoPrimesTwoDichotomy
