import LeanCheck.TwoPrimesExactRatio

/-!
# TwoPrimes: the subspace theorem and the lemma on flags

* `SubspaceThm S` — the subspace theorem for integer points, with rational linear forms at the
  place at infinity and at the primes of `S`.  It is **a hypothesis** wherever it is used; it is not
  proved here.  It is stated for at least two variables: in one variable the statement with
  "proper subspaces" is false, since a single small solution is not in the zero space.
* `generic_span` — among any infinitely many integer vectors there are infinitely many whose linear
  relations are generic.
* `form_bound` — the estimate which the subspace theorem gives on such a family, for linear forms
  which are independent on its span.
* `flag` — Lemma 6.12 of the article for the single bases.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-- The value of the linear form with rational coefficients `c` at the integer point `z`. -/
def ev {k : ℕ} (c : Fin k → ℚ) (z : Fin k → ℤ) : ℚ := ∑ h, c h * (z h : ℚ)

/-- The largest absolute value of a coordinate. -/
noncomputable def sz {k : ℕ} (z : Fin k → ℤ) : ℝ := ‖fun h => (z h : ℝ)‖

/-- The subspace theorem (Schmidt, Schlickewei) for integer points, rational forms. -/
def SubspaceThm (S : Finset ℕ) : Prop :=
  (∀ r ∈ S, r.Prime) → ∀ (k : ℕ), 2 ≤ k →
    ∀ (Linf : Fin k → Fin k → ℚ) (Lp : ℕ → Fin k → Fin k → ℚ),
      LinearIndependent ℚ Linf → (∀ r ∈ S, LinearIndependent ℚ (Lp r)) →
      ∀ ε : ℝ, 0 < ε → ∃ T : Finset (Submodule ℚ (Fin k → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
        ∀ z : Fin k → ℤ,
          (∏ t, |(ev (Linf t) z : ℝ)|) * (∏ r ∈ S, ∏ t, (padicNorm r (ev (Lp r t) z) : ℝ))
              < sz z ^ (-ε) →
            ∃ V ∈ T, (fun h => (z h : ℚ)) ∈ V

lemma abs_le_sz {k : ℕ} (z : Fin k → ℤ) (h : Fin k) : |(z h : ℝ)| ≤ sz z := by
  have := norm_le_pi_norm (fun h => (z h : ℝ)) h
  rwa [Real.norm_eq_abs] at this

lemma sz_le {k : ℕ} (z : Fin k → ℤ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |(z i : ℝ)| ≤ B) : sz z ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun i => by rw [Real.norm_eq_abs]; exact h i

lemma one_le_sz {k : ℕ} (z : Fin k → ℤ) (hz : z ≠ 0) : 1 ≤ sz z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  refine le_trans ?_ (abs_le_sz z i)
  have h1 : (1 : ℤ) ≤ |z i| := Int.one_le_abs (by simpa using hi)
  exact_mod_cast h1

/-! ## Generic relations -/

variable {N : ℕ}

/-- The relations among the vectors `x n`, `n ∈ M`. -/
def rels (x : ℕ → Fin N → ℤ) (M : Set ℕ) : Submodule ℚ (Fin N → ℚ) where
  carrier := {c | ∀ n ∈ M, ∑ j, c j * (x n j : ℚ) = 0}
  add_mem' := by
    intro a b ha hb n hn
    simp only [Pi.add_apply, add_mul, sum_add_distrib, ha n hn, hb n hn, add_zero]
  zero_mem' := by intro n _; simp
  smul_mem' := by
    intro q a ha n hn
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, ha n hn, mul_zero]

lemma rels_mono (x : ℕ → Fin N → ℤ) {M M' : Set ℕ} (h : M' ⊆ M) : rels x M ≤ rels x M' :=
  fun _ hc n hn => hc n (h hn)

/-- The vectors which satisfy all the relations of the family. -/
def spanW (x : ℕ → Fin N → ℤ) (M : Set ℕ) : Submodule ℚ (Fin N → ℚ) where
  carrier := {w | ∀ c ∈ rels x M, ∑ j, c j * w j = 0}
  add_mem' := by
    intro a b ha hb c hc
    simp only [Pi.add_apply, mul_add, sum_add_distrib, ha c hc, hb c hc, add_zero]
  zero_mem' := by intro c _; simp
  smul_mem' := by
    intro q a ha c hc
    have e : ∑ j, c j * (q • a) j = q * ∑ j, c j * a j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, ha c hc, mul_zero]

lemma mem_spanW (x : ℕ → Fin N → ℤ) {M : Set ℕ} {n : ℕ} (hn : n ∈ M) :
    (fun j => (x n j : ℚ)) ∈ spanW x M := fun _ hc => hc n hn

/-- Infinitely many of the vectors have generic relations: a relation which holds for infinitely
many of them holds on the whole of their `spanW`. -/
theorem generic_span (x : ℕ → Fin N → ℤ) (A : Set ℕ) (hA : A.Infinite) :
    ∃ M : Set ℕ, M ⊆ A ∧ M.Infinite ∧
      ∀ M' : Set ℕ, M' ⊆ M → M'.Infinite → ∀ c : Fin N → ℚ,
        (∀ n ∈ M', ∑ j, c j * (x n j : ℚ) = 0) → ∀ w ∈ spanW x M, ∑ j, c j * w j = 0 := by
  classical
  have hex : ∃ d, ∃ M : Set ℕ, M ⊆ A ∧ M.Infinite ∧ Module.finrank ℚ (rels x M) = d :=
    ⟨_, A, subset_rfl, hA, rfl⟩
  have hbound : ∀ d, (∃ M : Set ℕ, M ⊆ A ∧ M.Infinite ∧ Module.finrank ℚ (rels x M) = d) → d ≤ N := by
    rintro d ⟨M, _, _, rfl⟩
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ)
  obtain ⟨d0, hd0⟩ := hex
  let P : ℕ → Prop := fun d => ∃ M : Set ℕ, M ⊆ A ∧ M.Infinite ∧ Module.finrank ℚ (rels x M) = d
  have hP : P (Nat.findGreatest P N) := Nat.findGreatest_spec (hbound d0 hd0) hd0
  obtain ⟨M, hMA, hMi, hMd⟩ := hP
  refine ⟨M, hMA, hMi, fun M' hM' hM'i c hc w hw => hw c ?_⟩
  have hle : rels x M ≤ rels x M' := rels_mono x hM'
  have hP' : P (Module.finrank ℚ (rels x M')) := ⟨M', hM'.trans hMA, hM'i, rfl⟩
  have h1 : Module.finrank ℚ (rels x M') ≤ Module.finrank ℚ (rels x M) := by
    rw [hMd]
    exact Nat.le_findGreatest (hbound _ hP') hP'
  have heq : rels x M = rels x M' := Submodule.eq_of_le_of_finrank_le hle h1
  rw [heq]
  exact hc

/-! ## The estimate from the subspace theorem -/

/-- The linear form on `ℚ^N` with coefficients `F`. -/
def pair (F w : Fin N → ℚ) : ℚ := ∑ j, F j * w j

/-- The forms `F t` are linearly independent as forms on `W`. -/
def IndepOn {k : ℕ} (W : Submodule ℚ (Fin N → ℚ)) (F : Fin k → Fin N → ℚ) : Prop :=
  ∀ a : Fin k → ℚ, (∀ w ∈ W, ∑ t, a t * pair (F t) w = 0) → a = 0

/-- On a family with generic relations the product of independent linear forms at infinity and at
the primes of `S` is not smaller than any negative power of the size, apart from a constant and
finitely many members. -/
theorem form_bound (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) (hST : SubspaceThm S)
    (x : ℕ → Fin N → ℤ) (M : Set ℕ)
    (hgen : ∀ M' : Set ℕ, M' ⊆ M → M'.Infinite → ∀ c : Fin N → ℚ,
      (∀ n ∈ M', ∑ j, c j * (x n j : ℚ) = 0) → ∀ w ∈ spanW x M, ∑ j, c j * w j = 0)
    {k : ℕ} (hk : 2 ≤ k) (hrank : Module.finrank ℚ (spanW x M) = k)
    (Finf : Fin k → Fin N → ℚ) (Fp : ℕ → Fin k → Fin N → ℚ)
    (hinf : IndepOn (spanW x M) Finf) (hp : ∀ r ∈ S, IndepOn (spanW x M) (Fp r))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, n ∈ M → x n ≠ 0 →
      c * sz (x n) ^ (-ε)
        ≤ (∏ t, |(pair (Finf t) (fun j => (x n j : ℚ)) : ℝ)|)
          * (∏ r ∈ S, ∏ t, (padicNorm r (pair (Fp r t) (fun j => (x n j : ℚ))) : ℝ)) := by
  classical
  set W := spanW x M with hW
  let b : Module.Basis (Fin k) ℚ W := Module.finBasisOfFinrankEq ℚ W hrank
  -- coordinate functionals extended to the whole space
  have hext : ∀ h : Fin k, ∃ g : (Fin N → ℚ) →ₗ[ℚ] ℚ, g.comp W.subtype = b.coord h :=
    fun h => LinearMap.exists_extend (b.coord h)
  choose g hg using hext
  set C : Fin k → Fin N → ℚ := fun h j => g h (Pi.single j 1) with hC
  have hgC : ∀ (h : Fin k) (w : Fin N → ℚ), g h w = ∑ j, C h j * w j := by
    intro h w
    conv_lhs => rw [pi_eq_sum_univ' w]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- a common denominator
  set Δ : ℕ := ∏ h, ∏ j, (C h j).den with hΔ
  have hΔ0 : Δ ≠ 0 := prod_ne_zero_iff.2 fun h _ => prod_ne_zero_iff.2 fun j _ => (C h j).den_nz
  have hint : ∀ h j, ∃ z : ℤ, (Δ : ℚ) * C h j = z := by
    intro h j
    have hdvd : (C h j).den ∣ Δ := by
      refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_univ h))
      exact dvd_prod_of_mem (fun j => (C h j).den) (mem_univ j)
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m * (C h j).num, ?_⟩
    have e : (C h j) * ((C h j).den : ℚ) = (C h j).num := Rat.mul_den_eq_num (C h j)
    rw [hm]
    push_cast
    rw [← e]
    ring
  choose Z hZ using hint
  set z : ℕ → Fin k → ℤ := fun n h => ∑ j, Z h j * x n j with hz
  have hzx : ∀ n h, (z n h : ℚ) = (Δ : ℚ) * g h (fun j => (x n j : ℚ)) := by
    intro n h
    rw [hgC, mul_sum]
    simp only [hz, Int.cast_sum, Int.cast_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← hZ h j]
    ring
  -- the forms in the new coordinates
  set cf : (Fin N → ℚ) → Fin k → ℚ := fun F h => pair F (b h : Fin N → ℚ) / (Δ : ℚ) with hcf
  have hrepr : ∀ (F : Fin N → ℚ) (w : Fin N → ℚ) (hw : w ∈ W),
      pair F w = ∑ h, g h w * pair F (b h : Fin N → ℚ) := by
    intro F w hw
    have hsum : w = ∑ h, g h w • (b h : Fin N → ℚ) := by
      have h1 := b.sum_repr ⟨w, hw⟩
      have h2 := congrArg (Subtype.val) h1
      simp only [Submodule.coe_sum, SetLike.val_smul] at h2
      conv_lhs => rw [← h2]
      refine sum_congr rfl fun h _ => ?_
      have h3 := LinearMap.congr_fun (hg h) ⟨w, hw⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, Module.Basis.coord_apply] at h3
      rw [h3]
    have hlin : ∀ (s : Finset (Fin k)) (a : Fin k → ℚ) (v : Fin k → Fin N → ℚ),
        pair F (∑ h ∈ s, a h • v h) = ∑ h ∈ s, a h * pair F (v h) := by
      intro s a v
      unfold pair
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun h _ => sum_congr rfl fun j _ => by ring
    conv_lhs => rw [hsum]
    rw [hlin]
  have hev : ∀ (F : Fin N → ℚ) (n : ℕ), n ∈ M →
      ev (cf F) (z n) = pair F (fun j => (x n j : ℚ)) := by
    intro F n hn
    rw [hrepr F _ (mem_spanW x hn), ev]
    refine sum_congr rfl fun h _ => ?_
    rw [hzx, hcf]
    field_simp
  have hind : ∀ F : Fin k → Fin N → ℚ, IndepOn W F →
      LinearIndependent ℚ (fun t => cf (F t)) := by
    intro F hF
    rw [Fintype.linearIndependent_iff]
    intro a ha t
    have h0 : a = 0 := by
      refine hF a fun w hw => ?_
      have hb : ∀ h, ∑ t, a t * pair (F t) (b h : Fin N → ℚ) = 0 := by
        intro h
        have h1 := congrFun ha h
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hcf] at h1
        have h2 : (∑ t, a t * pair (F t) (b h : Fin N → ℚ)) / (Δ : ℚ) = 0 := by
          rw [sum_div, ← h1]
          exact sum_congr rfl fun t _ => by ring
        rcases div_eq_zero_iff.1 h2 with h3 | h3
        · exact h3
        · exact absurd (by exact_mod_cast h3) hΔ0
      have e : ∑ t, a t * pair (F t) w
          = ∑ h, g h w * ∑ t, a t * pair (F t) (b h : Fin N → ℚ) := by
        simp only [hrepr _ w hw, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun h _ => sum_congr rfl fun t _ => by ring
      rw [e]
      exact sum_eq_zero fun h _ => by rw [hb h, mul_zero]
    rw [h0]; rfl
  obtain ⟨T, hT, hsol⟩ := hST hS k hk (fun t => cf (Finf t)) (fun r t => cf (Fp r t))
    (hind Finf hinf) (fun r hr => hind (Fp r) (hp r hr)) ε hε
  -- only finitely many members violate the inequality
  set bad : Set ℕ := {n | n ∈ M ∧
    (∏ t, |(ev (cf (Finf t)) (z n) : ℝ)|)
        * (∏ r ∈ S, ∏ t, (padicNorm r (ev (cf (Fp r t)) (z n)) : ℝ)) < sz (z n) ^ (-ε)} with hbad
  have hfin : bad.Finite := by
    by_contra hinfbad
    have hcover : bad ⊆ ⋃ V ∈ (T : Set (Submodule ℚ (Fin k → ℚ))),
        {n | n ∈ bad ∧ (fun h => (z n h : ℚ)) ∈ V} := by
      intro n hn
      obtain ⟨V, hV, hmem⟩ := hsol (z n) hn.2
      exact Set.mem_biUnion (Finset.mem_coe.2 hV) ⟨hn, hmem⟩
    have : ∃ V ∈ T, {n | n ∈ bad ∧ (fun h => (z n h : ℚ)) ∈ V}.Infinite := by
      by_contra hcon
      push Not at hcon
      exact hinfbad ((Set.Finite.biUnion T.finite_toSet fun V hV => by
        exact hcon V (Finset.mem_coe.1 hV)).subset hcover)
    obtain ⟨V, hVT, hVinf⟩ := this
    obtain ⟨φ, hφ0, hφV⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 (hT V hVT))
    set φc : Fin k → ℚ := fun h => φ (Pi.single h 1) with hφc
    have hφsum : ∀ y : Fin k → ℚ, φ y = ∑ h, y h * φc h := by
      intro y
      conv_lhs => rw [pi_eq_sum_univ' y]
      rw [map_sum]
      exact sum_congr rfl fun h _ => by rw [map_smul, smul_eq_mul]
    set c : Fin N → ℚ := fun j => ∑ h, φc h * (Z h j : ℚ) with hc
    have hcx : ∀ n, ∑ j, c j * (x n j : ℚ) = ∑ h, (z n h : ℚ) * φc h := by
      intro n
      simp only [hc, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      simp only [hz, Int.cast_sum, Int.cast_mul, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    have hrel : ∀ n ∈ {n | n ∈ bad ∧ (fun h => (z n h : ℚ)) ∈ V},
        ∑ j, c j * (x n j : ℚ) = 0 := by
      intro n hn
      rw [hcx, ← hφsum]
      exact hφV hn.2
    have hW0 := hgen _ (fun n hn => hn.1.1) hVinf c hrel
    have hφb : ∀ h, φc h = 0 := by
      intro h
      have h1 := hW0 (b h : Fin N → ℚ) (b h).2
      have hZg : ∀ h', ∑ j, (Z h' j : ℚ) * (b h : Fin N → ℚ) j = (Δ : ℚ) * if h = h' then 1 else 0 := by
        intro h'
        have h2 := LinearMap.congr_fun (hg h') (b h)
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply] at h2
        rw [← h2, hgC, mul_sum]
        exact sum_congr rfl fun j _ => by rw [← hZ h' j]; ring
      have h3 : ∑ j, c j * (b h : Fin N → ℚ) j = (Δ : ℚ) * φc h := by
        simp only [hc, sum_mul]
        rw [sum_comm]
        have : ∀ h', ∑ j, φc h' * (Z h' j : ℚ) * (b h : Fin N → ℚ) j
            = φc h' * ((Δ : ℚ) * if h = h' then 1 else 0) := by
          intro h'
          rw [← hZg h', mul_sum]
          exact sum_congr rfl fun j _ => by ring
        simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
        ring
      rw [h3] at h1
      rcases mul_eq_zero.1 h1 with h4 | h4
      · exact absurd (by exact_mod_cast h4) hΔ0
      · exact h4
    refine hφ0 (LinearMap.ext fun y => ?_)
    rw [hφsum, LinearMap.zero_apply]
    exact sum_eq_zero fun h _ => by rw [hφb h, mul_zero]
  -- the size of the new coordinates
  set K : ℝ := ∑ h, ∑ j, |(Z h j : ℝ)| + 1 with hK
  have hK0 : 0 < K := by
    have : (0 : ℝ) ≤ ∑ h, ∑ j, |(Z h j : ℝ)| :=
      sum_nonneg fun h _ => sum_nonneg fun j _ => abs_nonneg _
    rw [hK]; linarith
  have hzsz : ∀ n, sz (z n) ≤ K * sz (x n) := by
    intro n
    have h0 : 0 ≤ sz (x n) := norm_nonneg _
    refine sz_le _ (mul_nonneg hK0.le h0) fun h => ?_
    have h1 : |(z n h : ℝ)| ≤ ∑ j, |(Z h j : ℝ)| * sz (x n) := by
      simp only [hz, Int.cast_sum, Int.cast_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_sz (x n) j) (abs_nonneg _)
    refine h1.trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ h0
    have h2 : ∑ j, |(Z h j : ℝ)| ≤ ∑ h, ∑ j, |(Z h j : ℝ)| :=
      single_le_sum (f := fun h => ∑ j, |(Z h j : ℝ)|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ h)
    rw [hK]; linarith
  refine ⟨K ^ (-ε), rpow_pos_of_pos hK0 _, ?_⟩
  have hev' : ∀ᶠ n in atTop, n ∉ bad := by
    have := hfin.eventually_cofinite_notMem
    rwa [Nat.cofinite_eq_atTop] at this
  refine hev'.mono fun n hn hnM hx0 => ?_
  have hz0 : z n ≠ 0 := by
    intro h0
    apply hx0
    have hw := mem_spanW x hnM (M := M)
    have hall : ∀ h, g h (fun j => (x n j : ℚ)) = 0 := by
      intro h
      have h1 := hzx n h
      rw [h0] at h1
      simp only [Pi.zero_apply, Int.cast_zero] at h1
      rcases mul_eq_zero.1 h1.symm with h2 | h2
      · exact absurd (by exact_mod_cast h2) hΔ0
      · exact h2
    funext j
    have h3 : (x n j : ℚ) = 0 := by
      have h4 := hrepr (Pi.single j 1) _ hw
      have e : pair (Pi.single j 1) (fun j => (x n j : ℚ)) = (x n j : ℚ) := by
        unfold pair
        rw [sum_eq_single j]
        · rw [Pi.single_eq_same, one_mul]
        · intro i _ hij
          rw [Pi.single_eq_of_ne hij, zero_mul]
        · intro hj; exact absurd (mem_univ j) hj
      rw [e] at h4
      rw [h4]
      exact sum_eq_zero fun h _ => by rw [hall h, zero_mul]
    exact_mod_cast h3
  have hge : sz (z n) ^ (-ε)
      ≤ (∏ t, |(ev (cf (Finf t)) (z n) : ℝ)|)
        * (∏ r ∈ S, ∏ t, (padicNorm r (ev (cf (Fp r t)) (z n)) : ℝ)) := by
    by_contra hlt
    exact hn ⟨hnM, not_le.1 hlt⟩
  have hsz : K ^ (-ε) * sz (x n) ^ (-ε) ≤ sz (z n) ^ (-ε) := by
    rw [← mul_rpow hK0.le (show 0 ≤ sz (x n) from norm_nonneg _)]
    exact rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos (one_le_sz _ hz0)) (hzsz n) (by linarith)
  refine hsz.trans (hge.trans (le_of_eq ?_))
  congr 1
  · exact prod_congr rfl fun t _ => by rw [hev (Finf t) n hnM]
  · exact prod_congr rfl fun r _ => prod_congr rfl fun t _ => by rw [hev (Fp r t) n hnM]

end TwoPrimesFlag
