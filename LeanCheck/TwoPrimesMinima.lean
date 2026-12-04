import LeanCheck.TwoPrimesGaps

/-!
# TwoPrimes: four and more bases, heights without `s - 2` short relations

There are `s = n + 2` pairwise coprime bases `p i`, each at least `2` and at most `Pm`, and
`P_i(Y) = p_i ^ ⌊Y / log p_i⌋`.  `Short p Y L` says that there are `n = s - 2` linearly independent
integer relations `r` with `∑ r i * P_i(Y) = 0` and all `|r i| ≤ L`; so `¬ Short p Y L` is
`H_{s-2}(Y) > L`.

Assume `0 < a` and `(s-1)! * Pm ^ 2 * a ^ (s-1) < 1`, and put `D = (s-2)! * a ^ (s-2)`.

* `block_explicit` (`s ≥ 4`): if `0 ≤ A`, `log (Pm * D) ≤ A` and
  `(s-1)/s * log (2 * Pm ^ 2 * D ^ 2) < A`, then some `Y` in `[A, (s-1) A]` has
  `¬ Short p Y (a * exp (Y / (s-1)))`.
* `block_theta` (`s ≥ 4`): for every `θ > 0` and all large `A` there is such a `Y` in
  `[A, (s-2+θ) A]`.
* `block_three` (`s = 3`): such a `Y` exists in `[A, 2 A]` for every `A ≥ 0`.
* `frequently` (`s ≥ 3`): such heights are arbitrarily large.

This is the proposition `prop:minima` of TwoPrimesIV with the explicit value stated after it.  No
theorem is assumed.
-/

namespace TwoPrimesMinima

open Matrix Finset

variable {n : ℕ} {Pm : ℕ}

/-- There are `n` independent relations at the height `Y` with all entries at most `L`. -/
def Short (p : Fin (n + 2) → ℕ) (Y L : ℝ) : Prop :=
  ∃ r : Fin n → Fin (n + 2) → ℤ, LinearIndependent ℤ r ∧
    ∀ k, (∑ i, r k i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = 0 ∧ ∀ i, |(r k i : ℝ)| ≤ L

/-- The largest power of `p i` which is at most `N`. -/
def Q (p : Fin (n + 2) → ℕ) (N : ℕ) (i : Fin (n + 2)) : ℤ := (p i : ℤ) ^ Nat.log (p i) N

lemma Q_pos {p : Fin (n + 2) → ℕ} (hp : ∀ i, 2 ≤ p i) (N : ℕ) (i : Fin (n + 2)) : 0 < Q p N i := by
  have h : (0 : ℤ) < p i := by exact_mod_cast (show 0 < p i by have := hp i; omega)
  exact pow_pos h _

lemma Q_coprime {p : Fin (n + 2) → ℕ} (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (N : ℕ)
    {i j : Fin (n + 2)} (h : i ≠ j) : IsCoprime (Q p N i) (Q p N j) :=
  (Nat.isCoprime_iff_coprime.mpr (hco i j h)).pow

lemma N_lt_Q {p : Fin (n + 2) → ℕ} (hp : ∀ i, 2 ≤ p i) (hP : ∀ i, p i ≤ Pm) (N : ℕ)
    (i : Fin (n + 2)) : (N : ℤ) < Q p N i * Pm := by
  have h1 : N < p i ^ (Nat.log (p i) N + 1) :=
    Nat.lt_pow_succ_log_self (by have := hp i; omega) N
  have h2 : p i ^ (Nat.log (p i) N + 1) ≤ p i ^ Nat.log (p i) N * Pm := by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ (hP i)
  unfold Q
  exact_mod_cast lt_of_lt_of_le h1 h2

/-- A determinant whose `k`th row is bounded by `B k` is at most `m!` times the product. -/
lemma abs_det_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (B : Fin m → ℝ)
    (h : ∀ k j, |(M k j : ℝ)| ≤ B k) : |(M.det : ℝ)| ≤ (m.factorial : ℝ) * ∏ k, B k := by
  have e : (M.det : ℝ) = ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (M i (σ i) : ℝ) := by
    rw [← M.det_transpose, Matrix.det_apply']
    push_cast
    rfl
  rw [e]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hb : ∀ σ : Equiv.Perm (Fin m),
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (M i (σ i) : ℝ)| ≤ ∏ k, B k := by
    intro σ
    have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [abs_mul, hs, one_mul, abs_prod]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => h i (σ i))
  refine le_trans (sum_le_sum fun σ _ => hb σ) ?_
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Expansion along a first row `x` placed over `M`. -/
lemma det_cons {m : ℕ} (x : Fin (m + 1) → ℤ) (M : Matrix (Fin m) (Fin (m + 1)) ℤ) :
    (Matrix.of (Fin.cons x M : Fin (m + 1) → Fin (m + 1) → ℤ)).det
      = ∑ j : Fin (m + 1), x j * ((-1) ^ (j : ℕ) * (M.submatrix id j.succAbove).det) := by
  rw [Matrix.det_succ_row_zero]
  refine sum_congr rfl fun j _ => ?_
  have e : (Matrix.of (Fin.cons x M : Fin (m + 1) → Fin (m + 1) → ℤ)).submatrix Fin.succ j.succAbove
      = M.submatrix id j.succAbove := rfl
  have e0 : (Matrix.of (Fin.cons x M : Fin (m + 1) → Fin (m + 1) → ℤ)) 0 j = x j := rfl
  rw [e, e0]
  ring

/-- `s - 1` independent relations have a large product: every `P i` is at most `(s-1)!` times it. -/
lemma many_relations (P : Fin (n + 2) → ℤ) (hPpos : ∀ i, 0 < P i)
    (hco : ∀ i j, i ≠ j → IsCoprime (P i) (P j))
    (R : Fin (n + 1) → Fin (n + 2) → ℤ) (hR : LinearIndependent ℤ R)
    (hrel : ∀ k, ∑ j, R k j * P j = 0) (B : Fin (n + 1) → ℝ) (hB : ∀ k j, |(R k j : ℝ)| ≤ B k)
    (i : Fin (n + 2)) : (P i : ℝ) ≤ ((n + 1).factorial : ℝ) * ∏ k, B k := by
  set S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
    Matrix.of (Fin.cons (Pi.single i 1) R : Fin (n + 2) → Fin (n + 2) → ℤ) with hS
  have hSP : S *ᵥ P = Pi.single 0 (P i) := by
    funext a
    refine Fin.cases ?_ (fun k => ?_) a
    · simp [hS, Matrix.mulVec, dotProduct, Pi.single_apply, ite_mul, Finset.sum_ite_eq']
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
      simpa [hS, Matrix.mulVec, dotProduct] using hrel k
  have hdet0 : S.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have h1 : v 0 * P i = 0 := by
      have h2 : v ⬝ᵥ (S *ᵥ P) = 0 := by rw [Matrix.dotProduct_mulVec, hv, zero_dotProduct]
      rwa [hSP, dotProduct_single] at h2
    have hv00 : v 0 = 0 := (mul_eq_zero.mp h1).resolve_right (hPpos i).ne'
    have h3 : ∑ k : Fin (n + 1), v k.succ • R k = 0 := by
      funext j
      have h4 := congrFun hv j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h4
      rw [Fin.sum_univ_succ, hv00, zero_mul, zero_add] at h4
      simpa [hS, Finset.sum_apply] using h4
    have h5 := Fintype.linearIndependent_iff.mp hR (fun k => v k.succ) h3
    refine hv0 (funext fun a => ?_)
    refine Fin.cases ?_ (fun k => ?_) a
    · exact hv00
    · exact h5 k
  have hkey : ∀ j, P i ∣ S.det * P j := by
    intro j
    have h1 : S.adjugate *ᵥ (S *ᵥ P) = S.det • P := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h1 j
    rw [hSP, Matrix.mulVec_single] at h2
    refine ⟨S.adjugate j 0, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at h2
    rw [← h2]; ring
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := exists_ne i
  have hdvd : P i ∣ S.det := (hco i j hj.symm).dvd_of_dvd_mul_right (hkey j)
  have hle : P i ≤ |S.det| := Int.le_of_dvd (abs_pos.mpr hdet0) ((dvd_abs _ _).mpr hdvd)
  have hminor : S.det = (-1) ^ (i : ℕ) * (Matrix.det (Matrix.submatrix (Matrix.of R) id i.succAbove)) := by
    rw [hS]
    have h := det_cons (Pi.single i 1) (Matrix.of R)
    refine Eq.trans h ?_
    rw [sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_mul]
    · intro h0; exact absurd (mem_univ i) h0
  have habs : |S.det| = |(Matrix.det (Matrix.submatrix (Matrix.of R) id i.succAbove))| := by
    rw [hminor, abs_mul, abs_neg_one_pow, one_mul]
  rw [habs] at hle
  have hbound := abs_det_le (Matrix.submatrix (Matrix.of R) id i.succAbove) B
    (fun k j => hB k (i.succAbove j))
  exact le_trans (by exact_mod_cast hle) hbound

/-- The minors of order two of two integer vectors `a`, `b`. -/
def minor2 (a b : Fin (n + 2) → ℤ) (x : Fin (n + 2) × Fin (n + 2)) : ℤ :=
  a x.1 * b x.2 - a x.2 * b x.1

/-- For `n` independent vectors orthogonal to `a` and `b`, each non-zero minor of order two of `a`, `b`,
divided by the greatest common divisor of all of them, is at most `n!` times the product of the
bounds of the vectors. -/
lemma two_vectors (a b : Fin (n + 2) → ℤ) (R : Fin n → Fin (n + 2) → ℤ)
    (hR : LinearIndependent ℤ R) (ha : ∀ k, ∑ j, R k j * a j = 0) (hb : ∀ k, ∑ j, R k j * b j = 0)
    (B : Fin n → ℝ) (hB : ∀ k j, |(R k j : ℝ)| ≤ B k) {i j : Fin (n + 2)} (hij : i ≠ j)
    (hne : minor2 a b (i, j) ≠ 0) :
    (|minor2 a b (i, j)| : ℝ) ≤ (n.factorial : ℝ) * (∏ k, B k) * (univ.gcd (minor2 a b) : ℤ) := by
  set g : ℤ := univ.gcd (minor2 a b) with hg
  set M : Matrix (Fin n) (Fin (n + 2)) ℤ := Matrix.of R with hM
  set e : Fin (n + 2) ≃ Fin n ⊕ Fin 2 := finSumFinEquiv.symm with he
  set E : Fin (n + 2) → Fin (n + 2) → Matrix (Fin 2) (Fin (n + 2)) ℤ :=
    fun x y => Matrix.of ![Pi.single x 1, Pi.single y 1] with hE
  set C : Matrix (Fin (n + 2)) (Fin 2) ℤ := Matrix.of fun l => ![a l, b l] with hC
  set S : Fin (n + 2) → Fin (n + 2) → Matrix (Fin n ⊕ Fin 2) (Fin (n + 2)) ℤ :=
    fun x y => Matrix.fromRows M (E x y) with hS
  set K : Matrix (Fin (n + 2)) (Fin n ⊕ Fin 2) ℤ := Matrix.fromCols Mᵀ C with hK
  set γ : ℤ := (M * Mᵀ).det with hγ
  set κ : ℤ := (K.submatrix e.symm id).det with hκ
  have hMC : M * C = 0 := by
    ext k c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    fin_cases c
    · simpa [hM, hC] using ha k
    · simpa [hM, hC] using hb k
  have hEC : ∀ x y, (E x y * C).det = minor2 a b (x, y) := by
    intro x y
    have h : ∀ r c, (E x y * C) r c = C (![x, y] r) c := by
      intro r c
      rw [Matrix.mul_apply]
      fin_cases r <;> simp [hE, Pi.single_apply, ite_mul, Finset.sum_ite_eq']
    rw [Matrix.det_fin_two, h, h, h, h]
    simp [hC, minor2]
    ring
  have hprod : ∀ x y, ((S x y).submatrix id e.symm).det * κ = γ * minor2 a b (x, y) := by
    intro x y
    rw [hκ, ← Matrix.det_mul]
    have h1 : (S x y).submatrix id e.symm * K.submatrix e.symm id = S x y * K := by
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    rw [h1, hS, hK]
    dsimp only
    rw [Matrix.fromRows_mul_fromCols, hMC, Matrix.det_fromBlocks_zero₁₂, hEC]
  have hγ0 : γ ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) = 0 := by
      have h2 : v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at h2
      rwa [← Matrix.mulVec_transpose] at h2
    have h3 : Mᵀ *ᵥ v = 0 := dotProduct_self_eq_zero.mp h1
    have h4 : ∑ k, v k • R k = 0 := by
      funext l
      have h5 := congrFun h3 l
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h5
      rw [Finset.sum_apply, Pi.zero_apply, ← h5]
      refine sum_congr rfl fun k _ => ?_
      simp [hM, mul_comm]
    exact hv0 (funext (Fintype.linearIndependent_iff.mp hR v h4))
  have hκg : κ ∣ γ * g := by
    have h1 : κ ∣ univ.gcd (fun x => γ * minor2 a b x) := by
      refine Finset.dvd_gcd fun x _ => ?_
      refine ⟨((S x.1 x.2).submatrix id e.symm).det, ?_⟩
      rw [mul_comm κ, hprod]
    rw [Finset.gcd_mul_left] at h1
    exact h1.trans (mul_dvd_mul_right (normalize_associated γ).dvd _)
  obtain ⟨lam, hlam⟩ := hκg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, Finset.gcd_eq_zero_iff] at h0
    exact hne (h0 (i, j) (mem_univ _))
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlam
    exact mul_ne_zero hγ0 hg0 hlam
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlam
    exact mul_ne_zero hγ0 hg0 hlam
  have hgdvd : g ∣ minor2 a b (i, j) := Finset.gcd_dvd (mem_univ _)
  obtain ⟨q, hq⟩ := hgdvd
  have hdS : ((S i j).submatrix id e.symm).det = lam * q := by
    have h1 : κ * ((S i j).submatrix id e.symm).det = κ * (lam * q) := by
      rw [mul_comm κ, hprod, hq]
      linear_combination q * hlam
    exact mul_left_cancel₀ hκ0 h1
  have hg_nonneg : 0 ≤ g := by
    have h1 : normalize g = g := by rw [hg]; exact Finset.normalize_gcd
    rw [← h1, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hne hq
  -- the determinant is a minor of order `n` of `R`
  set T : Finset (Fin (n + 2)) := (univ.erase i).erase j with hT
  have hTcard : T.card = n := by
    rw [hT, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  set t : Fin n → Fin (n + 2) := fun l => ((T.equivFinOfCardEq hTcard).symm l).1 with ht
  have htT : ∀ l, t l ≠ i ∧ t l ≠ j := by
    intro l
    have h := ((T.equivFinOfCardEq hTcard).symm l).2
    simp only [hT, mem_erase, mem_univ, and_true] at h
    exact ⟨h.2, h.1⟩
  have htinj : Function.Injective t := fun x y h =>
    (T.equivFinOfCardEq hTcard).symm.injective (Subtype.ext h)
  set f : Fin n ⊕ Fin 2 → Fin (n + 2) := Sum.elim t ![i, j] with hf
  have hfinj : Function.Injective f := by
    refine Function.Injective.sumElim htinj ?_ ?_
    · intro x y h
      fin_cases x <;> fin_cases y
      · rfl
      · exact absurd h hij
      · exact absurd h hij.symm
      · rfl
    · intro l y
      fin_cases y
      · exact (htT l).1
      · exact (htT l).2
  have hfbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hfinj, ?_⟩
    simp
  set e' : Fin n ⊕ Fin 2 ≃ Fin (n + 2) := Equiv.ofBijective f hfbij with he'
  have hblocks : (S i j).submatrix id e' = Matrix.fromBlocks (M.submatrix id t)
      (M.submatrix id ![i, j]) 0 1 := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · simp [hS, he', hf]
    · simp [hS, he', hf]
    · have h1 := (htT y).1
      have h2 := (htT y).2
      fin_cases x <;> simp [hS, he', hf, hE, h1, h2]
    · fin_cases x <;> fin_cases y <;> simp [hS, he', hf, hE, hij, hij.symm]
  have habs : |((S i j).submatrix id e.symm).det| = |(M.submatrix id t).det| := by
    have h1 : (S i j).submatrix id e.symm
        = ((S i j).submatrix id e').submatrix (Equiv.refl _) (e.symm.trans e'.symm) := by
      ext x y
      simp
    rw [h1, Matrix.abs_det_submatrix_equiv_equiv, hblocks, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
  have hbound := abs_det_le (M.submatrix id t) B (fun k l => hB k (t l))
  have hqle : |q| ≤ |(M.submatrix id t).det| := by
    rw [← habs, hdS, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hlam0)
  have hqR : (|q| : ℝ) ≤ (n.factorial : ℝ) * ∏ k, B k :=
    le_trans (by exact_mod_cast hqle) hbound
  have hfin : (|minor2 a b (i, j)| : ℝ) = (g : ℝ) * |(q : ℝ)| := by
    rw [hq]
    push_cast
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ g by exact_mod_cast hg_nonneg)]
  have hcast : ((|minor2 a b (i, j)| : ℤ) : ℝ) = (g : ℝ) * |(q : ℝ)| := by
    push_cast; exact_mod_cast hfin
  push_cast at hcast ⊢
  rw [hcast, mul_comm ((n.factorial : ℝ) * ∏ k, B k)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hqR) (by exact_mod_cast hg_nonneg)

/-- `u` is the vector with the entries `r i * P i`. -/
def weigh (P r : Fin (n + 2) → ℤ) : Fin (n + 2) → ℚ := fun i => (r i : ℚ) * (P i : ℚ)

lemma weigh_independent {m : ℕ} (P : Fin (n + 2) → ℤ) (hP : ∀ i, P i ≠ 0)
    (r : Fin m → Fin (n + 2) → ℤ) :
    LinearIndependent ℤ r ↔ LinearIndependent ℚ (fun k => weigh P (r k)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  let f : (Fin (n + 2) → ℤ) →ₗ[ℤ] (Fin (n + 2) → ℚ) :=
    { toFun := fun x => weigh P x
      map_add' := fun x y => by funext i; simp [weigh, add_mul]
      map_smul' := fun c x => by funext i; simp [weigh, mul_assoc] }
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    funext i
    have h1 := congrFun hx i
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, weigh, Pi.zero_apply, mul_eq_zero,
      Int.cast_eq_zero] at h1
    exact h1.resolve_right (hP i)
  exact (LinearMap.linearIndependent_iff f hf).symm

/-- One step: the space spanned by the weighted relations does not change from `N` to `N + 1`. -/
lemma step {p : Fin (n + 2) → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm) {a : ℝ}
    (hsmall : ((n + 1).factorial : ℝ) * (Pm : ℝ) ^ 2 * a ^ (n + 1) < 1) {N : ℕ} (hNne : N ≠ 0)
    (r s : Fin n → Fin (n + 2) → ℤ) (hr : LinearIndependent ℤ r) (hs : LinearIndependent ℤ s)
    (hrrel : ∀ k, ∑ i, r k i * Q p N i = 0) (hsrel : ∀ k, ∑ i, s k i * Q p (N + 1) i = 0)
    {B B' : ℝ} (hrb : ∀ k i, |(r k i : ℝ)| ≤ B) (hsb : ∀ k i, |(s k i : ℝ)| ≤ B') (hB : 0 ≤ B)
    (hBB : B ≤ B') (hB' : B' ^ (n + 1) = a ^ (n + 1) * ((N + 1 : ℕ) : ℝ)) :
    Submodule.span ℚ (Set.range fun k => weigh (Q p N) (r k))
      = Submodule.span ℚ (Set.range fun k => weigh (Q p (N + 1)) (s k)) := by
  have hQne : ∀ M i, Q p M i ≠ 0 := fun M i => (Q_pos hp M i).ne'
  have hur := (weigh_independent (Q p N) (hQne N) r).mp hr
  have hus := (weigh_independent (Q p (N + 1)) (hQne (N + 1)) s).mp hs
  have hlog := fun i => TwoPrimesInfOften.log_step (hp i) hNne
  -- the jump, if any: a multiplier `μ` with `μ * Q N i = c i * Q (N+1) i`
  obtain ⟨μ, c, hμ1, hμP, hc0, hcμ, hcQ⟩ : ∃ μ : ℕ, ∃ c : Fin (n + 2) → ℕ, 1 ≤ μ ∧ μ ≤ Pm ∧
      (∀ i, c i ≤ μ) ∧ True ∧ ∀ i, (c i : ℤ) * Q p (N + 1) i = μ * Q p N i := by
    by_cases h : ∃ k, Nat.log (p k) (N + 1) ≠ Nat.log (p k) N
    · obtain ⟨k, hk⟩ := h
      have hk' := (hlog k).resolve_left hk
      have hothers : ∀ i, i ≠ k → Nat.log (p i) (N + 1) = Nat.log (p i) N := by
        intro i hik
        rcases hlog i with h1 | ⟨h1, _⟩
        · exact h1
        exfalso
        have hc : Nat.Coprime (p i ^ (Nat.log (p i) N + 1)) (p k ^ (Nat.log (p k) N + 1)) :=
          (hco i k hik).pow _ _
        rw [← h1, ← hk'.1, Nat.coprime_self] at hc
        omega
      refine ⟨p k, fun i => if i = k then 1 else p k, by have := hp k; omega, hP k, ?_, trivial, ?_⟩
      · intro i
        dsimp only
        split_ifs
        · have := hp k; omega
        · exact le_rfl
      · intro i
        dsimp only
        split_ifs with hik
        · subst hik
          unfold Q
          rw [hk'.2, pow_succ]; push_cast; ring
        · unfold Q
          rw [hothers i hik]
    · push Not at h
      have hPm1 : 1 ≤ Pm := by have := hp 0; have := hP 0; omega
      refine ⟨1, fun _ => 1, le_rfl, hPm1, fun _ => le_rfl, trivial, fun i => ?_⟩
      unfold Q
      rw [h i]
  have hmem : ∀ k, weigh (Q p N) (r k)
      ∈ Submodule.span ℚ (Set.range fun k => weigh (Q p (N + 1)) (s k)) := by
    intro k0
    set r' : Fin (n + 2) → ℤ := fun i => (c i : ℤ) * r k0 i with hr'
    have hv : weigh (Q p (N + 1)) r' = (μ : ℚ) • weigh (Q p N) (r k0) := by
      funext i
      have h1 : (c i : ℚ) * (Q p (N + 1) i : ℚ) = (μ : ℚ) * (Q p N i : ℚ) := by
        exact_mod_cast hcQ i
      simp only [weigh, hr', Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (r k0 i : ℚ) * h1
    have hμQ : (μ : ℚ) ≠ 0 := by exact_mod_cast (show μ ≠ 0 by omega)
    have hin : weigh (Q p (N + 1)) r'
        ∈ Submodule.span ℚ (Set.range fun k => weigh (Q p (N + 1)) (s k)) := by
      by_contra hnot
      have hind : LinearIndependent ℚ (Fin.cons (weigh (Q p (N + 1)) r')
          (fun k => weigh (Q p (N + 1)) (s k)) : Fin (n + 1) → Fin (n + 2) → ℚ) :=
        linearIndependent_finCons.mpr ⟨hus, hnot⟩
      set R : Fin (n + 1) → Fin (n + 2) → ℤ := Fin.cons r' s with hR
      have hRind : LinearIndependent ℤ R := by
        refine (weigh_independent (Q p (N + 1)) (hQne (N + 1)) R).mpr ?_
        have e : (fun k => weigh (Q p (N + 1)) (R k))
            = (Fin.cons (weigh (Q p (N + 1)) r') (fun k => weigh (Q p (N + 1)) (s k)) :
              Fin (n + 1) → Fin (n + 2) → ℚ) := by
          funext k
          refine Fin.cases ?_ (fun k => ?_) k
          · simp [hR]
          · simp [hR]
        rw [e]; exact hind
      have hRrel : ∀ k, ∑ j, R k j * Q p (N + 1) j = 0 := by
        intro k
        refine Fin.cases ?_ (fun k => ?_) k
        · have h1 : ∑ j, r' j * Q p (N + 1) j = (μ : ℤ) * ∑ j, r k0 j * Q p N j := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ => ?_
            simp only [hr']
            linear_combination r k0 j * hcQ j
          simp only [hR, Fin.cons_zero]
          rw [h1, hrrel, mul_zero]
        · simpa [hR] using hsrel k
      have hB's : 0 ≤ B' := le_trans hB hBB
      have hPmR : (0 : ℝ) < Pm := by
        exact_mod_cast (show 0 < Pm by have := hP 0; have := hp 0; omega)
      set bnd : Fin (n + 1) → ℝ := Fin.cons ((Pm : ℝ) * B') (fun _ => B') with hbnd
      have hRb : ∀ k j, |(R k j : ℝ)| ≤ bnd k := by
        intro k
        refine Fin.cases ?_ (fun k => ?_) k
        · intro j
          simp only [hR, hbnd, Fin.cons_zero, hr']
          push_cast
          rw [abs_mul, Nat.abs_cast]
          refine mul_le_mul ?_ (le_trans (hrb k0 j) hBB) (abs_nonneg _) hPmR.le
          exact_mod_cast le_trans (hc0 j) hμP
        · intro j
          simpa [hR, hbnd] using hsb k j
      have h0 := many_relations (Q p (N + 1)) (Q_pos hp (N + 1))
        (fun i j h => Q_coprime hco (N + 1) h) R hRind hRrel bnd hRb 0
      have hprodb : ∏ k, bnd k = (Pm : ℝ) * B' ^ (n + 1) := by
        rw [Fin.prod_univ_succ]
        simp only [hbnd, Fin.cons_zero, Fin.cons_succ, prod_const, card_univ, Fintype.card_fin]
        ring
      rw [hprodb, hB'] at h0
      have hNQ : ((N + 1 : ℕ) : ℝ) < (Q p (N + 1) 0 : ℝ) * Pm := by
        exact_mod_cast N_lt_Q hp hP (N + 1) 0
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_right h0 hPmR.le
      have h2 : ((n + 1).factorial : ℝ) * ((Pm : ℝ) * (a ^ (n + 1) * ((N + 1 : ℕ) : ℝ))) * Pm
          = (((n + 1).factorial : ℝ) * (Pm : ℝ) ^ 2 * a ^ (n + 1)) * ((N + 1 : ℕ) : ℝ) := by ring
      rw [h2] at h1
      have h3 := mul_lt_mul_of_pos_right hsmall hpos
      rw [one_mul] at h3
      linarith
    rw [hv] at hin
    have h4 := Submodule.smul_mem _ ((μ : ℚ)⁻¹) hin
    rwa [smul_smul, inv_mul_cancel₀ hμQ, one_smul] at h4
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hmem k
  · rw [finrank_span_eq_card hur, finrank_span_eq_card hus]

/-- The part common to both statements: if every height in `[Y0, Y1]` has `n` independent short
relations, then `Y0` and `Y1` satisfy one of two inequalities. -/
theorem core {p : Fin (n + 2) → ℕ} (hn : 2 ≤ n) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm) {a : ℝ} (ha : 0 < a)
    (hsmall : ((n + 1).factorial : ℝ) * (Pm : ℝ) ^ 2 * a ^ (n + 1) < 1)
    {Y0 Y1 : ℝ} (hY0 : 0 ≤ Y0) (hY01 : Y0 ≤ Y1)
    (hcon : ∀ Y, Y0 ≤ Y → Y ≤ Y1 → Short p Y (a * Real.exp (Y / (n + 1)))) :
    Real.exp (Y1 / (n + 1)) < Pm * ((n.factorial : ℝ) * a ^ n) ∨
      Y1 < n * Y0 + (n + 1) / (n + 2)
        * Real.log (2 * (Pm : ℝ) ^ 2 * ((n.factorial : ℝ) * a ^ n) ^ 2) := by
  set D : ℝ := (n.factorial : ℝ) * a ^ n with hD
  have hD0 : 0 < D := mul_pos (by exact_mod_cast Nat.factorial_pos n) (pow_pos ha n)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hPmR : (0 : ℝ) < Pm := by
    exact_mod_cast (show 0 < Pm by have := hP 0; have := hp 0; omega)
  set N0 : ℕ := ⌊Real.exp Y0⌋₊ with hN0def
  set N1 : ℕ := ⌊Real.exp Y1⌋₊ with hN1def
  have hN01 : 1 ≤ N0 := by
    rw [hN0def]; exact Nat.le_floor (by simpa using Real.one_le_exp hY0)
  have hN0N1 : N0 ≤ N1 := Nat.floor_le_floor (Real.exp_le_exp.mpr hY01)
  have hN0le : (N0 : ℝ) ≤ Real.exp Y0 := Nat.floor_le (Real.exp_pos _).le
  have hN1le : (N1 : ℝ) ≤ Real.exp Y1 := Nat.floor_le (Real.exp_pos _).le
  let h : ℕ → ℝ := fun N => max Y0 (Real.log N)
  have hge : ∀ N, Y0 ≤ h N := fun N => le_max_left _ _
  have hle : ∀ N, 1 ≤ N → N ≤ N1 → h N ≤ Y1 := by
    intro N hN hN1'
    refine max_le hY01 ?_
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.log_le_iff_le_exp hNpos]
    exact le_trans (by exact_mod_cast hN1') hN1le
  have hfloor : ∀ N, N0 ≤ N → ⌊Real.exp (h N)⌋₊ = N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (le_trans hN01 hN)
    have e : Real.exp (h N) = max (Real.exp Y0) N := by
      show Real.exp (max Y0 (Real.log N)) = _
      rw [Real.exp_monotone.map_max, Real.exp_log hNpos]
    rw [e, Nat.floor_mono.map_max, Nat.floor_natCast, ← hN0def]
    exact max_eq_right hN
  have hexps : ∀ N, N0 ≤ N → ∀ i, ⌊h N / Real.log (p i)⌋₊ = Nat.log (p i) N := by
    intro N hN i
    have h0 : 0 ≤ h N := le_trans hY0 (hge N)
    have h1 : (1 : ℝ) ≤ Real.exp (h N) := Real.one_le_exp h0
    have h2 : Real.logb (p i) (Real.exp (h N)) = h N / Real.log (p i) := by
      rw [Real.logb, Real.log_exp]
    have h3 : ⌊Real.logb (p i) (Real.exp (h N))⌋ = (Nat.log (p i) N : ℤ) := by
      rw [Real.floor_logb_natCast (Real.exp_pos _).le, Int.log_of_one_le_right _ h1, hfloor N hN]
    rw [← h2, ← Int.floor_toNat, h3, Int.toNat_natCast]
  let B : ℕ → ℝ := fun N => a * Real.exp (h N / (n + 1))
  have hB0 : ∀ N, 0 ≤ B N := fun N => mul_nonneg ha.le (Real.exp_pos _).le
  have key : ∀ N, N0 ≤ N → N ≤ N1 → ∃ r : Fin n → Fin (n + 2) → ℤ, LinearIndependent ℤ r ∧
      (∀ k, ∑ i, r k i * Q p N i = 0) ∧ ∀ k i, |(r k i : ℝ)| ≤ B N := by
    intro N hN hN1'
    obtain ⟨r, hr, hrk⟩ := hcon (h N) (hge N) (hle N (le_trans hN01 hN) hN1')
    refine ⟨r, hr, fun k => ?_, fun k => (hrk k).2⟩
    have h1 := (hrk k).1
    simpa [hexps N hN, Q] using h1
  have pick : ∀ N, ∃ r : Fin n → Fin (n + 2) → ℤ, N0 ≤ N → N ≤ N1 → LinearIndependent ℤ r ∧
      (∀ k, ∑ i, r k i * Q p N i = 0) ∧ ∀ k i, |(r k i : ℝ)| ≤ B N := by
    intro N
    by_cases hN : N0 ≤ N ∧ N ≤ N1
    · obtain ⟨r, hr⟩ := key N hN.1 hN.2
      exact ⟨r, fun _ _ => hr⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hN⟩
  choose r hr using pick
  let U : ℕ → Submodule ℚ (Fin (n + 2) → ℚ) :=
    fun N => Submodule.span ℚ (Set.range fun k => weigh (Q p N) (r N k))
  have hstep : ∀ N, N0 ≤ N → N < N1 → U N = U (N + 1) := by
    intro N hN hNlt
    have hN' : N0 ≤ N + 1 := by omega
    have hY : Y0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [Real.le_log_iff_exp_le hpos]
      have h1 : Real.exp Y0 < (N0 : ℝ) + 1 := by rw [hN0def]; exact Nat.lt_floor_add_one _
      have h2 : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast
      linarith
    have hS : h (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) := max_eq_right hY
    have hBmono : B N ≤ B (N + 1) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le
      have : h N ≤ h (N + 1) := by
        refine max_le_max le_rfl (Real.log_le_log ?_ ?_)
        · exact_mod_cast (le_trans hN01 hN)
        · exact_mod_cast Nat.le_succ N
      exact div_le_div_of_nonneg_right this hn1.le
    have hBS : B (N + 1) ^ (n + 1) = a ^ (n + 1) * ((N + 1 : ℕ) : ℝ) := by
      show (a * Real.exp (h (N + 1) / (n + 1))) ^ (n + 1) = _
      rw [mul_pow, ← Real.exp_nat_mul]
      have e : ((n + 1 : ℕ) : ℝ) * (h (N + 1) / ((n : ℝ) + 1)) = h (N + 1) := by
        push_cast
        field_simp
      rw [e, hS, Real.exp_log (by positivity)]
    obtain ⟨hr1, hrel1, hb1⟩ := hr N hN hNlt.le
    obtain ⟨hr2, hrel2, hb2⟩ := hr (N + 1) hN' hNlt
    exact step hp hco hP hsmall (by omega) (r N) (r (N + 1)) hr1 hr2 hrel1 hrel2 hb1 hb2 (hB0 N)
      hBmono hBS
  have inv : ∀ N, N0 ≤ N → N ≤ N1 → U N0 = U N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => intro _; rfl
    | succ N hN ih =>
      intro hN1'
      exact (ih (by omega)).trans (hstep N hN (by omega))
  -- the integer vector `c`
  obtain ⟨hr0, hrel0, hb0⟩ := hr N0 le_rfl hN0N1
  have hgt0 : h N0 = Y0 := by
    refine max_eq_left ?_
    have : (0 : ℝ) < N0 := by exact_mod_cast hN01
    rw [Real.log_le_iff_le_exp this]
    exact hN0le
  set W : ℝ := a * Real.exp (Y0 / (n + 1)) * Real.exp Y0 with hW
  set M : Matrix (Fin n) (Fin (n + 1)) ℤ :=
    Matrix.of fun k j => r N0 k j.castSucc * Q p N0 j.castSucc with hM
  have hMb : ∀ k j, |(M k j : ℝ)| ≤ W := by
    intro k j
    have h1 := hb0 k j.castSucc
    have hBN0 : B N0 = a * Real.exp (Y0 / (n + 1)) := by
      show a * Real.exp (h N0 / (n + 1)) = _
      rw [hgt0]
    rw [hBN0] at h1
    have h2 : (Q p N0 j.castSucc : ℝ) ≤ Real.exp Y0 := by
      refine le_trans ?_ hN0le
      have : Q p N0 j.castSucc ≤ (N0 : ℤ) := by
        unfold Q
        exact_mod_cast Nat.pow_log_le_self (p j.castSucc) (by omega : N0 ≠ 0)
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ Q p N0 j.castSucc := by exact_mod_cast (Q_pos hp N0 _).le
    simp only [hM, Matrix.of_apply]
    push_cast
    rw [abs_mul, abs_of_nonneg h3]
    exact mul_le_mul h1 h2 h3 (mul_nonneg ha.le (Real.exp_pos _).le)
  set c : Fin (n + 1) → ℤ := fun j => (-1) ^ (j : ℕ) * (M.submatrix id j.succAbove).det with hc
  have hsum0 : ∀ N k, (∀ k, ∑ i, r N k i * Q p N i = 0) →
      ∑ i, r N k i * Q p N i = 0 := fun N k hh => hh k
  have horth : ∀ k, ∑ j, M k j * c j = 0 := by
    intro k
    rw [← det_cons (M k) M]
    refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm ?_
    rfl
  have hMind : LinearIndependent ℤ (fun k => M k) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine Fintype.linearIndependent_iff.mp hr0 g ?_
    have hcol : ∀ i : Fin (n + 2), (∑ k, g k * r N0 k i) * Q p N0 i
        = ∑ k, g k * (r N0 k i * Q p N0 i) := by
      intro i
      rw [sum_mul]
      exact sum_congr rfl fun k _ => by ring
    have hfirst : ∀ j : Fin (n + 1), ∑ k, g k * (r N0 k j.castSucc * Q p N0 j.castSucc) = 0 := by
      intro j
      have h1 := congrFun hg j
      simpa [Finset.sum_apply, hM] using h1
    have hlast : ∑ k, g k * (r N0 k (Fin.last (n + 1)) * Q p N0 (Fin.last (n + 1))) = 0 := by
      have h1 : ∑ i : Fin (n + 2), ∑ k, g k * (r N0 k i * Q p N0 i) = 0 := by
        rw [sum_comm]
        refine sum_eq_zero fun k _ => ?_
        rw [← mul_sum, hrel0 k, mul_zero]
      rw [Fin.sum_univ_castSucc, sum_eq_zero (fun j _ => hfirst j), zero_add] at h1
      exact h1
    funext i
    rw [Finset.sum_apply, Pi.zero_apply]
    have h2 : (∑ k, g k * r N0 k i) * Q p N0 i = 0 := by
      rw [hcol]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hlast
      · exact hfirst j
    simpa using (mul_eq_zero.mp h2).resolve_right (Q_pos hp N0 i).ne'
  have hc0 : ∃ j, c j ≠ 0 := by
    set v : Fin n → Fin (n + 1) → ℚ := fun k j => (M k j : ℚ) with hv
    have hvind : LinearIndependent ℚ v := by
      rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
      let f : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℚ) :=
        { toFun := fun x j => (x j : ℚ)
          map_add' := fun x y => by funext j; simp
          map_smul' := fun d x => by funext j; simp }
      have hf : LinearMap.ker f = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro x hx
        funext j
        have h1 := congrFun hx j
        simpa [f] using h1
      exact (LinearMap.linearIndependent_iff f hf).mpr hMind
    have hex : ∃ j : Fin (n + 1),
        (Pi.single j 1 : Fin (n + 1) → ℚ) ∉ Submodule.span ℚ (Set.range v) := by
      by_contra hall
      push Not at hall
      have htop : Submodule.span ℚ (Set.range v) = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin (n + 1))).span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [Pi.basisFun_apply]
        exact hall j
      have h1 := finrank_span_eq_card hvind
      rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
      omega
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, fun h0 => ?_⟩
    have hind : LinearIndependent ℚ
        (Fin.cons (Pi.single j 1) v : Fin (n + 1) → Fin (n + 1) → ℚ) :=
      linearIndependent_finCons.mpr ⟨hvind, hj⟩
    set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of (Fin.cons (Pi.single j 1) M : Fin (n + 1) → Fin (n + 1) → ℤ) with hA
    have hAdet : A.det = c j := by
      rw [hA]
      refine Eq.trans (det_cons (Pi.single j 1) M) ?_
      rw [sum_eq_single j]
      · rw [Pi.single_eq_same, one_mul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_mul]
      · intro h1; exact absurd (mem_univ j) h1
    have hmap : ((Int.castRingHom ℚ).mapMatrix A)
        = Matrix.of (Fin.cons (Pi.single j 1) v : Fin (n + 1) → Fin (n + 1) → ℚ) := by
      ext x y
      refine Fin.cases ?_ (fun k => ?_) x
      · change ((Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) y : ℚ)
          = (Pi.single j (1 : ℚ) : Fin (n + 1) → ℚ) y
        rw [Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      · rfl
    have hunit : IsUnit (Matrix.of (Fin.cons (Pi.single j 1) v : Fin (n + 1) → Fin (n + 1) → ℚ)) :=
      Matrix.linearIndependent_row_iff_isUnit.mp hind
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [← hmap, ← RingHom.map_det, hAdet, h0, map_zero] at hdet
    exact not_isUnit_zero hdet
  have hcb : ∀ j, |(c j : ℝ)| ≤ (n.factorial : ℝ) * W ^ n := by
    intro j
    have h1 := abs_det_le (M.submatrix id j.succAbove) (fun _ => W)
      (fun k l => hMb k (j.succAbove l))
    rw [prod_const, card_univ, Fintype.card_fin] at h1
    have h2 : |(c j : ℝ)| = |((M.submatrix id j.succAbove).det : ℝ)| := by
      simp only [hc]
      push_cast
      rw [abs_mul, abs_neg_one_pow, one_mul]
    rw [h2]; exact h1
  set c' : Fin (n + 2) → ℤ := Fin.snoc c 0 with hc'
  have hc'b : ∀ i, |(c' i : ℝ)| ≤ (n.factorial : ℝ) * W ^ n := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [hc', Fin.snoc_last, Int.cast_zero, abs_zero]
      exact le_trans (abs_nonneg _) (hcb 0)
    · simpa [hc'] using hcb j
  -- both linear conditions hold on `U N0`
  have hU : ∀ w ∈ U N0, ∑ i, (c' i : ℚ) * w i = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [Fin.sum_univ_castSucc]
      simp only [hc', Fin.snoc_castSucc, Fin.snoc_last, Int.cast_zero, zero_mul, add_zero, weigh]
      have h1 := horth k
      have h2 : ∑ j, (c j) * (r N0 k j.castSucc * Q p N0 j.castSucc) = 0 := by
        rw [← h1]
        refine sum_congr rfl fun j _ => ?_
        simp only [hM, Matrix.of_apply]
        ring
      exact_mod_cast h2
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, add_zero]
    | smul d x _ hx =>
      have h1 : ∑ i, (c' i : ℚ) * (d • x) i = d * ∑ i, (c' i : ℚ) * x i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, hx, mul_zero]
  -- the relations at `N1`
  obtain ⟨hr1, hrel1, hb1⟩ := hr N1 hN0N1 le_rfl
  have hbc : ∀ k, ∑ i, r N1 k i * (c' i * Q p N1 i) = 0 := by
    intro k
    have hmem : weigh (Q p N1) (r N1 k) ∈ U N0 := by
      rw [inv N1 hN0N1 le_rfl]
      exact Submodule.subset_span ⟨k, rfl⟩
    have h1 := hU _ hmem
    have h2 : ∑ i, c' i * (r N1 k i * Q p N1 i) = 0 := by
      have h3 : ∑ i, (c' i : ℚ) * ((r N1 k i : ℚ) * (Q p N1 i : ℚ)) = 0 := h1
      exact_mod_cast h3
    rw [← h2]
    exact sum_congr rfl fun i _ => by ring
  set L : ℝ := a * Real.exp (Y1 / (n + 1)) with hL
  have hb1' : ∀ k i, |(r N1 k i : ℝ)| ≤ L := by
    intro k i
    refine le_trans (hb1 k i) ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le
    exact div_le_div_of_nonneg_right (hle N1 (le_trans hN01 hN0N1) le_rfl) hn1.le
  set g : ℤ := univ.gcd (minor2 (Q p N1) (fun i => c' i * Q p N1 i)) with hg
  have hmin : ∀ i j, minor2 (Q p N1) (fun i => c' i * Q p N1 i) (i, j)
      = Q p N1 i * Q p N1 j * (c' j - c' i) := by
    intro i j; simp only [minor2]; ring
  have hgdvd : ∀ i j, g ∣ Q p N1 i * Q p N1 j * (c' j - c' i) := by
    intro i j
    rw [← hmin]
    exact Finset.gcd_dvd (mem_univ _)
  have hLn : L ^ n = a ^ n * Real.exp (n * Y1 / (n + 1)) := by
    rw [hL, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hmain : ∀ i j, i ≠ j → c' j ≠ c' i →
      (Q p N1 i : ℝ) * Q p N1 j * |(c' j : ℝ) - c' i| ≤ D * Real.exp (n * Y1 / (n + 1)) * g := by
    intro i j hij hcij
    have hne : minor2 (Q p N1) (fun i => c' i * Q p N1 i) (i, j) ≠ 0 := by
      rw [hmin]
      exact mul_ne_zero (mul_ne_zero (Q_pos hp N1 i).ne' (Q_pos hp N1 j).ne') (sub_ne_zero.mpr hcij)
    have h1 := two_vectors (Q p N1) (fun i => c' i * Q p N1 i) (r N1) hr1 hrel1 hbc (fun _ => L)
      hb1' hij hne
    rw [prod_const, card_univ, Fintype.card_fin, ← hg] at h1
    have h2 : (|minor2 (Q p N1) (fun i => c' i * Q p N1 i) (i, j)| : ℝ)
        = (Q p N1 i : ℝ) * Q p N1 j * |(c' j : ℝ) - c' i| := by
      rw [hmin]
      have hq : (0 : ℝ) ≤ (Q p N1 i : ℝ) * Q p N1 j := by
        have h3 : (0 : ℝ) ≤ Q p N1 i := by exact_mod_cast (Q_pos hp N1 i).le
        have h4 : (0 : ℝ) ≤ Q p N1 j := by exact_mod_cast (Q_pos hp N1 j).le
        exact mul_nonneg h3 h4
      push_cast
      rw [abs_mul, abs_of_nonneg hq]
    have h5 : (n.factorial : ℝ) * L ^ n = D * Real.exp (n * Y1 / (n + 1)) := by
      rw [hLn, hD]; ring
    rw [← h2, ← h5]
    exact_mod_cast h1
  have hQbig : ∀ i, Real.exp Y1 < (Q p N1 i : ℝ) * Pm := by
    intro i
    have h1 : Real.exp Y1 < (N1 : ℝ) + 1 := by rw [hN1def]; exact Nat.lt_floor_add_one _
    have h2 : (N1 : ℤ) + 1 ≤ Q p N1 i * Pm := by
      have := N_lt_Q hp hP N1 i
      omega
    have h3 : (N1 : ℝ) + 1 ≤ (Q p N1 i : ℝ) * Pm := by exact_mod_cast h2
    linarith
  have hc'nc : ∃ i j, c' i ≠ c' j := by
    obtain ⟨j, hj⟩ := hc0
    refine ⟨j.castSucc, Fin.last (n + 1), ?_⟩
    simpa [hc'] using hj
  have hQR : ∀ i, (0 : ℝ) < Q p N1 i := fun i => by exact_mod_cast Q_pos hp N1 i
  by_cases hone : ∃ k, ∀ i j, i ≠ k → j ≠ k → c' i = c' j
  · -- all the `c i` but one are equal
    left
    obtain ⟨k, hk⟩ := hone
    have h2le : 2 ≤ ((univ : Finset (Fin (n + 2))).erase k).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hj, m, hm, hjm⟩ := Finset.one_lt_card.mp h2le
    have hjk : j ≠ k := (mem_erase.mp hj).1
    have hmk : m ≠ k := (mem_erase.mp hm).1
    have hcjk : c' j ≠ c' k := by
      intro h0
      obtain ⟨x, y, hxy⟩ := hc'nc
      have hall : ∀ z, c' z = c' k := by
        intro z
        rcases eq_or_ne z k with hz | hz
        · rw [hz]
        · rw [hk z j hz hjk, h0]
      exact hxy (by rw [hall x, hall y])
    have hcm : c' m = c' j := hk m j hmk hjk
    set d : ℤ := c' j - c' k with hd
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hcjk
    have hg1 : g ∣ Q p N1 k * d := by
      have h1 : g ∣ (Q p N1 k * d) * Q p N1 j := by
        have := hgdvd k j
        rw [← hd] at this
        rw [show Q p N1 k * d * Q p N1 j = Q p N1 k * Q p N1 j * d by ring]
        exact this
      have h2 : g ∣ (Q p N1 k * d) * Q p N1 m := by
        have := hgdvd k m
        rw [hcm, ← hd] at this
        rw [show Q p N1 k * d * Q p N1 m = Q p N1 k * Q p N1 m * d by ring]
        exact this
      obtain ⟨u, v, huv⟩ := Q_coprime hco N1 hjm
      have e : Q p N1 k * d = u * ((Q p N1 k * d) * Q p N1 j) + v * ((Q p N1 k * d) * Q p N1 m) := by
        linear_combination -(Q p N1 k * d) * huv
      rw [e]
      exact dvd_add (h1.mul_left u) (h2.mul_left v)
    have hg0 : 0 ≤ g := by
      have h1 : normalize g = g := by rw [hg]; exact Finset.normalize_gcd
      rw [← h1, ← Int.abs_eq_normalize]
      exact abs_nonneg _
    have hgle : (g : ℝ) ≤ (Q p N1 k : ℝ) * |(d : ℝ)| := by
      have h1 : g ≤ |Q p N1 k * d| :=
        Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (Q_pos hp N1 k).ne' hd0)) ((dvd_abs _ _).mpr hg1)
      have h2 : (g : ℝ) ≤ |(Q p N1 k : ℝ) * d| := by exact_mod_cast h1
      rwa [abs_mul, abs_of_pos (hQR k)] at h2
    have h1 := hmain k j hjk.symm hcjk
    have ed : (c' j : ℝ) - c' k = (d : ℝ) := by rw [hd]; push_cast; ring
    rw [ed] at h1
    have hdR : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd0)
    have h2 : (Q p N1 j : ℝ) * ((Q p N1 k : ℝ) * |(d : ℝ)|)
        ≤ (D * Real.exp (n * Y1 / (n + 1))) * ((Q p N1 k : ℝ) * |(d : ℝ)|) := by
      have h3 := le_trans h1 (mul_le_mul_of_nonneg_left hgle
        (mul_nonneg hD0.le (Real.exp_pos _).le))
      calc (Q p N1 j : ℝ) * ((Q p N1 k : ℝ) * |(d : ℝ)|)
          = (Q p N1 k : ℝ) * Q p N1 j * |(d : ℝ)| := by ring
        _ ≤ _ := h3
    have h4 : (Q p N1 j : ℝ) ≤ D * Real.exp (n * Y1 / (n + 1)) :=
      le_of_mul_le_mul_right h2 (mul_pos (hQR k) hdR)
    have h5 : Real.exp Y1 < D * Real.exp (n * Y1 / (n + 1)) * Pm :=
      lt_of_lt_of_le (hQbig j) (mul_le_mul_of_nonneg_right h4 hPmR.le)
    have e : Real.exp Y1 = Real.exp (Y1 / (n + 1)) * Real.exp (n * Y1 / (n + 1)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e] at h5
    have h6 : Real.exp (Y1 / (n + 1)) * Real.exp (n * Y1 / (n + 1))
        < (Pm * D) * Real.exp (n * Y1 / (n + 1)) := by
      calc _ < D * Real.exp (n * Y1 / (n + 1)) * Pm := h5
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right h6 (Real.exp_pos _).le
  · -- two disjoint pairs on which `c` is not constant
    right
    obtain ⟨x, y, hxy⟩ := hc'nc
    have hpairs : ∃ a1 b1 a2 b2 : Fin (n + 2), c' a1 ≠ c' b1 ∧ c' a2 ≠ c' b2 ∧
        a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 := by
      have hxy' : x ≠ y := fun h0 => hxy (by rw [h0])
      set T : Finset (Fin (n + 2)) := (univ.erase x).erase y with hT
      have hTmem : ∀ z, z ∈ T ↔ z ≠ x ∧ z ≠ y := by
        intro z
        simp [hT, and_comm]
      have hTcard : 1 < T.card := by
        rw [hT, card_erase_of_mem (mem_erase.mpr ⟨hxy'.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      by_cases hcT : ∃ u ∈ T, ∃ v ∈ T, c' u ≠ c' v
      · obtain ⟨u, hu, v, hv, huv⟩ := hcT
        have h1 := (hTmem u).mp hu
        have h2 := (hTmem v).mp hv
        exact ⟨x, y, u, v, hxy, huv, h1.1.symm, h2.1.symm, h1.2.symm, h2.2.symm⟩
      · push Not at hcT
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hTcard
        have h1 := (hTmem u).mp hu
        have h2 := (hTmem v).mp hv
        have hxu : c' x ≠ c' u := by
          intro h0
          refine hone ⟨y, fun i j hi hj => ?_⟩
          have hall : ∀ z, z ≠ y → c' z = c' u := by
            intro z hz
            rcases eq_or_ne z x with hzx | hzx
            · rw [hzx, h0]
            · exact hcT z ((hTmem z).mpr ⟨hzx, hz⟩) u hu
          rw [hall i hi, hall j hj]
        have hyv : c' y ≠ c' v := by
          intro h0
          refine hone ⟨x, fun i j hi hj => ?_⟩
          have hall : ∀ z, z ≠ x → c' z = c' v := by
            intro z hz
            rcases eq_or_ne z y with hzy | hzy
            · rw [hzy, h0]
            · exact hcT z ((hTmem z).mpr ⟨hz, hzy⟩) v hv
          rw [hall i hi, hall j hj]
        exact ⟨x, u, y, v, hxu, hyv, hxy', h2.1.symm, h1.2, huv⟩
    obtain ⟨a1, b1, a2, b2, h1, h2, d11, d12, d21, d22⟩ := hpairs
    have hab1 : a1 ≠ b1 := fun h0 => h1 (by rw [h0])
    set e1 : ℤ := c' b1 - c' a1 with he1
    set e2 : ℤ := c' b2 - c' a2 with he2
    have he10 : e1 ≠ 0 := sub_ne_zero.mpr h1.symm
    have he20 : e2 ≠ 0 := sub_ne_zero.mpr h2.symm
    have hgprod : g ∣ e1 * e2 := by
      have hcop : IsCoprime (Q p N1 a1 * Q p N1 b1) (Q p N1 a2 * Q p N1 b2) :=
        IsCoprime.mul_left
          (IsCoprime.mul_right (Q_coprime hco N1 d11) (Q_coprime hco N1 d12))
          (IsCoprime.mul_right (Q_coprime hco N1 d21) (Q_coprime hco N1 d22))
      obtain ⟨u, v, huv⟩ := hcop
      have g1 := hgdvd a1 b1
      have g2 := hgdvd a2 b2
      rw [← he1] at g1
      rw [← he2] at g2
      have e : e1 * e2 = (u * e2) * (Q p N1 a1 * Q p N1 b1 * e1)
          + (v * e1) * (Q p N1 a2 * Q p N1 b2 * e2) := by
        linear_combination -(e1 * e2) * huv
      rw [e]
      exact dvd_add (g1.mul_left _) (g2.mul_left _)
    have hg0 : 0 ≤ g := by
      have h1 : normalize g = g := by rw [hg]; exact Finset.normalize_gcd
      rw [← h1, ← Int.abs_eq_normalize]
      exact abs_nonneg _
    have hgle : (g : ℝ) ≤ |(e1 : ℝ)| * |(e2 : ℝ)| := by
      have h3 : g ≤ |e1 * e2| :=
        Int.le_of_dvd (abs_pos.mpr (mul_ne_zero he10 he20)) ((dvd_abs _ _).mpr hgprod)
      have h4 : (g : ℝ) ≤ |(e1 : ℝ) * e2| := by exact_mod_cast h3
      rwa [abs_mul] at h4
    have h3 := hmain a1 b1 hab1 h1.symm
    have ed : (c' b1 : ℝ) - c' a1 = (e1 : ℝ) := by rw [he1]; push_cast; ring
    rw [ed] at h3
    have he1R : (0 : ℝ) < |(e1 : ℝ)| := abs_pos.mpr (by exact_mod_cast he10)
    set E : ℝ := Real.exp (n * Y1 / (n + 1)) with hE
    have hEpos : 0 < E := Real.exp_pos _
    have h5 : (Q p N1 a1 : ℝ) * Q p N1 b1 ≤ D * E * |(e2 : ℝ)| := by
      have h6 := le_trans h3 (mul_le_mul_of_nonneg_left hgle (mul_nonneg hD0.le hEpos.le))
      have h7 : (Q p N1 a1 : ℝ) * Q p N1 b1 * |(e1 : ℝ)| ≤ (D * E * |(e2 : ℝ)|) * |(e1 : ℝ)| := by
        calc _ ≤ D * E * (|(e1 : ℝ)| * |(e2 : ℝ)|) := h6
          _ = _ := by ring
      exact le_of_mul_le_mul_right h7 he1R
    set C : ℝ := (n.factorial : ℝ) * W ^ n with hC
    have hC' : C = D * Real.exp (n * ((n + 2) * Y0 / (n + 1))) := by
      have e : W = a * Real.exp ((n + 2) * Y0 / (n + 1)) := by
        rw [hW, mul_assoc, ← Real.exp_add]
        congr 2
        field_simp
        ring
      rw [hC, e, mul_pow, ← Real.exp_nat_mul, hD]
      ring
    have h8 : |(e2 : ℝ)| ≤ 2 * C := by
      have h9 := abs_sub (c' b2 : ℝ) (c' a2)
      have ee : (e2 : ℝ) = (c' b2 : ℝ) - c' a2 := by rw [he2]; push_cast; ring
      rw [ee]
      linarith [hc'b a2, hc'b b2]
    have h10 : Real.exp Y1 * Real.exp Y1 < (D * E * (2 * C)) * (Pm : ℝ) ^ 2 := by
      have h11 : Real.exp Y1 * Real.exp Y1
          < ((Q p N1 a1 : ℝ) * Pm) * ((Q p N1 b1 : ℝ) * Pm) :=
        mul_lt_mul'' (hQbig a1) (hQbig b1) (Real.exp_pos _).le (Real.exp_pos _).le
      have h12 : (Q p N1 a1 : ℝ) * Q p N1 b1 ≤ D * E * (2 * C) :=
        le_trans h5 (mul_le_mul_of_nonneg_left h8 (mul_nonneg hD0.le hEpos.le))
      refine lt_of_lt_of_le h11 ?_
      calc ((Q p N1 a1 : ℝ) * Pm) * ((Q p N1 b1 : ℝ) * Pm)
          = ((Q p N1 a1 : ℝ) * Q p N1 b1) * (Pm : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
    set K : ℝ := 2 * (Pm : ℝ) ^ 2 * D ^ 2 with hKdef
    have hK0 : 0 < K := by rw [hKdef]; positivity
    have h13 : Real.exp (Y1 + Y1) < Real.exp (Real.log K + n * Y1 / (n + 1)
        + n * ((n + 2) * Y0 / (n + 1))) := by
      have e : Real.exp (Real.log K + n * Y1 / (n + 1) + n * ((n + 2) * Y0 / (n + 1)))
          = (D * E * (2 * C)) * (Pm : ℝ) ^ 2 := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hK0, hC', hKdef, hE]
        ring
      rw [e, Real.exp_add]
      exact h10
    have h14 := Real.exp_lt_exp.mp h13
    have h15 : (n + 2) * Y1 < Real.log K * (n + 1) + n * ((n + 2) * Y0) := by
      have h16 := mul_lt_mul_of_pos_right h14 hn1
      have e1' : (Real.log K + n * Y1 / (n + 1) + n * ((n + 2) * Y0 / (n + 1))) * ((n : ℝ) + 1)
          = Real.log K * (n + 1) + n * Y1 + n * ((n + 2) * Y0) := by
        field_simp
      rw [e1'] at h16
      linarith
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have e : (n : ℝ) * Y0 + (n + 1) / (n + 2) * Real.log K
        = (Real.log K * (n + 1) + n * ((n + 2) * Y0)) / (n + 2) := by
      field_simp
      ring
    rw [e, lt_div_iff₀ hn2]
    linarith

/-- Four or more bases: every block `[A, (s-1) A]` with `A` large enough, explicitly, has a height
without `s - 2` short relations. -/
theorem block_explicit {p : Fin (n + 2) → ℕ} (hn : 2 ≤ n) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm) {a : ℝ} (ha : 0 < a)
    (hsmall : ((n + 1).factorial : ℝ) * (Pm : ℝ) ^ 2 * a ^ (n + 1) < 1) {A : ℝ} (hA : 0 ≤ A)
    (hA1 : Real.log (Pm * ((n.factorial : ℝ) * a ^ n)) ≤ A)
    (hA2 : (n + 1) / (n + 2) * Real.log (2 * (Pm : ℝ) ^ 2 * ((n.factorial : ℝ) * a ^ n) ^ 2) < A) :
    ∃ Y, A ≤ Y ∧ Y ≤ (n + 1) * A ∧ ¬ Short p Y (a * Real.exp (Y / (n + 1))) := by
  by_contra hcon
  push Not at hcon
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hAle : A ≤ (n + 1) * A := le_mul_of_one_le_left hA (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  rcases core hn hp hco hP ha hsmall hA hAle hcon with h | h
  · have hPD : (0 : ℝ) < Pm * ((n.factorial : ℝ) * a ^ n) := by
      have hPmR : (0 : ℝ) < Pm := by
        exact_mod_cast (show 0 < Pm by have := hP 0; have := hp 0; omega)
      have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      positivity
    have e : (n + 1) * A / ((n : ℝ) + 1) = A := by field_simp
    rw [e] at h
    have h1 := (Real.log_le_iff_le_exp hPD).mp hA1
    linarith
  · linarith

/-- Four or more bases: for every `θ > 0` and all large `A` already `[A, (s-2+θ) A]` has such a
height. -/
theorem block_theta {p : Fin (n + 2) → ℕ} (hn : 2 ≤ n) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm) {a : ℝ} (ha : 0 < a)
    (hsmall : ((n + 1).factorial : ℝ) * (Pm : ℝ) ^ 2 * a ^ (n + 1) < 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ A0 : ℝ, ∀ A, A0 ≤ A →
      ∃ Y, A ≤ Y ∧ Y ≤ (n + θ) * A ∧ ¬ Short p Y (a * Real.exp (Y / (n + 1))) := by
  have hPm : (0 : ℝ) < Pm := by
    exact_mod_cast (show 0 < Pm by have := hP 0; have := hp 0; omega)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set PD : ℝ := Pm * ((n.factorial : ℝ) * a ^ n) with hPD
  have hPD0 : 0 < PD := by rw [hPD]; positivity
  set T : ℝ := (n + 1) / (n + 2) * Real.log (2 * (Pm : ℝ) ^ 2 * ((n.factorial : ℝ) * a ^ n) ^ 2)
    with hT
  refine ⟨max 0 (max ((n + 1) * Real.log PD) (T / θ + 1)), fun A hA => ?_⟩
  have hA0 : 0 ≤ A := le_trans (le_max_left _ _) hA
  have hA1 : (n + 1) * Real.log PD ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hA2 : T / θ + 1 ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hAle : A ≤ (n + θ) * A := le_mul_of_one_le_left hA0 (by linarith)
  by_contra hcon
  push Not at hcon
  rcases core hn hp hco hP ha hsmall hA0 hAle hcon with h | h
  · have h1 : Real.log PD ≤ (n + θ) * A / (n + 1) := by
      rw [le_div_iff₀ hn1]
      have h2 : (n + θ) * A ≥ A := hAle
      linarith
    have h3 := (Real.log_le_iff_le_exp hPD0).mp h1
    rw [hPD] at h3
    linarith
  · rw [← hT] at h
    have h1 : T < θ * A := by
      have h2 : T / θ < A := by linarith
      have := (div_lt_iff₀ hθ).mp h2
      linarith
    have e : (n + θ) * A = n * A + θ * A := by ring
    rw [e] at h
    linarith

/-- Three bases: every block `[A, 2A]` has a height without a short relation. -/
theorem block_three {p : Fin 3 → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm) {a : ℝ} (ha : 0 < a)
    (hsmall : ((1 + 1).factorial : ℝ) * (Pm : ℝ) ^ 2 * a ^ (1 + 1) < 1) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Y, A ≤ Y ∧ Y ≤ 2 * A ∧
      ¬ Short (n := 1) p Y (a * Real.exp (Y / ((1 : ℕ) + 1))) := by
  have hsmall' : 2 * (Pm : ℝ) ^ 2 * a ^ 2 < 1 := by
    simpa [Nat.factorial] using hsmall
  obtain ⟨Y, h1, h2, h3⟩ := TwoPrimesGaps.short_height_in_block hp hco hP a ha.le hsmall' A hA
  refine ⟨Y, h1, h2, fun ⟨r, hr, hrk⟩ => ?_⟩
  have h0 : r 0 ≠ 0 := hr.ne_zero 0
  obtain ⟨i, hi⟩ := h3 (r 0) h0 (hrk 0).1
  have h4 := (hrk 0).2 i
  have e : Y / (((1 : ℕ) : ℝ) + 1) = Y / 2 := by norm_num
  rw [e] at h4
  linarith

/-- Three or more bases: heights without `s - 2` short relations are arbitrarily large. -/
theorem frequently {p : Fin (n + 2) → ℕ} (hn : 1 ≤ n) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm) {a : ℝ} (ha : 0 < a)
    (hsmall : ((n + 1).factorial : ℝ) * (Pm : ℝ) ^ 2 * a ^ (n + 1) < 1) (X : ℝ) :
    ∃ Y, X ≤ Y ∧ ¬ Short p Y (a * Real.exp (Y / (n + 1))) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    obtain ⟨Y, h1, _, h3⟩ := block_three hp hco hP ha hsmall (le_max_left 0 X)
    exact ⟨Y, le_trans (le_max_right _ _) h1, h3⟩
  · obtain ⟨A0, hA0⟩ := block_theta h hp hco hP ha hsmall one_pos
    obtain ⟨Y, h1, _, h3⟩ := hA0 (max A0 X) (le_max_left _ _)
    exact ⟨Y, le_trans (le_max_right _ _) h1, h3⟩

end TwoPrimesMinima
