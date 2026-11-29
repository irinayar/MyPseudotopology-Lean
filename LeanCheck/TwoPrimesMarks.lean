import LeanCheck.TwoPrimesDigits

/-!
# Several pairwise coprime bases above the critical ratio `s / (s - 1)`

Let `p_1, ..., p_s` be pairwise coprime bases, `s ≥ 2`.

* `many_marks`: for an irrational `ξ`, every `R > s / (s - 1)`, every `K` and all large `Y` the
  bases together have more than `K` marks with position in `(Y, RY]`; `many_digits` states this for
  digit changes and for non-zero digits.
* `uniform_digits`: for **every** real `ξ`: if the bases have at most `K` digit changes
  (non-zero digits) with position in one late window `(Y, RY]`, then `ξ` is within
  `P exp (-β Y)` of `G⁻¹ ℤ` (of `ℤ`), where `G = ∏ (p_i - 1)`, `P = max p_i`, `1 < β < (s-1) R / s`;
  how late is late enough depends only on the bases, `R`, `K`, `β`.

Both use `SubspaceThm S`, the following special case of the subspace theorem of H. P. Schlickewei
(Arch. Math. 29 (1977), 267-270), as a **hypothesis**; it is not proved here.  For a set `S` of
primes, a non-singular rational matrix `A` of size at least `2` and `ε > 0` the non-zero integer vectors `x` with
`∏_u |(A x)_u| * ∏_{r ∈ S} ∏_v |x_v|_r ≤ ‖x‖ ^ (-ε)` (maximum norm) satisfy one of finitely many
non-trivial rational linear relations.

The proof works along a non-principal ultrafilter on `ℕ`, which replaces the successive choices of
subsequences.
-/

namespace TwoPrimesMarks

open Finset Real Filter TwoPrimesSUnit TwoPrimesDigits
open scoped Topology

/-! ## The cited theorem -/

/-- The case of the subspace theorem of Schlickewei used here (a hypothesis), for a set `S` of
primes. -/
def SubspaceThm (S : Finset ℕ) : Prop :=
  (∀ r ∈ S, r.Prime) →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
    ∀ (A : Matrix ι ι ℚ), A.det ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∃ T : Finset (ι → ℚ), (∀ c ∈ T, c ≠ 0) ∧
      ∀ x : ι → ℤ, x ≠ 0 →
        (∏ u, |((A.mulVec (fun v => (x v : ℚ)) u : ℚ) : ℝ)|)
            * (∏ r ∈ S, ∏ v, (padicNorm r (x v : ℚ) : ℝ)) ≤ ‖x‖ ^ (-ε) →
        ∃ c ∈ T, ∑ v, c v * (x v : ℚ) = 0

/-! ## Elementary tools -/

lemma ev_const {β : Type*} (U : Ultrafilter ℕ) (f : ℕ → β) (t : Finset β)
    (h : ∀ᶠ k in (U : Filter ℕ), f k ∈ t) : ∃ b ∈ t, ∀ᶠ k in (U : Filter ℕ), f k = b := by
  have h' : ∀ᶠ k in (U : Filter ℕ), ∃ b ∈ (t : Set β), f k = b :=
    h.mono (fun k hk => ⟨f k, hk, rfl⟩)
  rw [Ultrafilter.eventually_exists_mem_iff t.finite_toSet] at h'
  simpa using h'

lemma int_dichotomy (U : Ultrafilter ℕ) (g : ℕ → ℤ) :
    (∃ d, ∀ᶠ k in (U : Filter ℕ), g k = d) ∨ ∀ B : ℤ, ∀ᶠ k in (U : Filter ℕ), B < |g k| := by
  by_cases h : ∀ B : ℤ, ∀ᶠ k in (U : Filter ℕ), B < |g k|
  · exact Or.inr h
  · left
    rw [not_forall] at h
    obtain ⟨B, hB⟩ := h
    have : ∀ᶠ k in (U : Filter ℕ), g k ∈ Finset.Icc (-B) B := by
      refine (Ultrafilter.eventually_not.mpr hB).mono (fun k hk => ?_)
      rw [Finset.mem_Icc]
      exact abs_le.mp (not_lt.mp hk)
    obtain ⟨d, _, hd⟩ := ev_const U g _ this
    exact ⟨d, hd⟩

/-- A rational whose norms at all primes are at most `1` is an integer. -/
lemma den_one_of_padic {x : ℚ} (h : ∀ q : ℕ, q.Prime → padicNorm q x ≤ 1) : x.den = 1 := by
  by_contra hne
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact q.Prime := ⟨hq⟩
  have h1 := h q hq
  have hnum : ¬ (q : ℤ) ∣ x.num := by
    intro hd
    have : q ∣ x.num.natAbs := Int.natCast_dvd.mp hd
    exact hq.not_dvd_one (x.reduced ▸ Nat.dvd_gcd this hdvd)
  have hn : padicNorm q (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hnum
  have hd : padicNorm q (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).mpr hdvd
  have hd0 : 0 < padicNorm q (x.den : ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _)
      (Ne.symm (padicNorm.nonzero (by exact_mod_cast x.den_nz)))
  have e : padicNorm q x = padicNorm q (x.num : ℚ) / padicNorm q (x.den : ℚ) := by
    rw [← padicNorm.div, Rat.num_div_den]
  rw [e, hn, div_le_one hd0] at h1
  exact absurd h1 (not_le.mpr hd)

/-- Two coprime multipliers making `x` integral: `x` is an integer. -/
lemma int_of_coprime {x : ℚ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b)
    {u v : ℤ} (h1 : x * a = u) (h2 : x * b = v) : ∃ z : ℤ, x = z := by
  have key : ∀ (m : ℕ) (w : ℤ), m ≠ 0 → x * m = w → x.den ∣ m := by
    intro m w hm h
    have e : x = Rat.divInt w (m : ℤ) := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hm)]
      exact_mod_cast h
    have := Rat.den_dvd w (m : ℤ)
    rw [← e] at this
    exact_mod_cast this
  have h := Nat.dvd_gcd (key a u ha h1) (key b v hb h2)
  rw [hab.gcd_eq_one, Nat.dvd_one] at h
  exact ⟨x.num, (Rat.coe_int_num_of_den_eq_one h).symm⟩

lemma close_at {l : ℕ} (hl : 2 ≤ l) {ξ : ℝ} {α : ℕ → ℚ} (h : Approx l ξ α) {c : ℝ} (hc : 0 ≤ c) :
    |ξ - (α ⌊c / log l⌋₊ : ℝ)| ≤ l * exp (-c) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  set n := ⌊c / log l⌋₊ with hn
  refine le_trans (h.close n) ?_
  have h1 := (floor_pos_bounds hl hc).2.1
  rw [← hn] at h1
  have h2 : exp c ≤ (l : ℝ) ^ n * l := by
    have e : (l : ℝ) ^ n * l = exp (((n : ℝ) + 1) * log l) := by
      rw [← pow_succ, ← exp_log (pow_pos hl0 (n + 1)), log_pow]
      push_cast; ring_nf
    rw [e]
    exact exp_le_exp.mpr h1.le
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hl0 _) (exp_pos _), one_mul]
  exact h2.trans_eq (mul_comm _ _)

/-- Among `K + 1` consecutive intervals of length `w` one contains no mark. -/
lemma free_exists {s : ℕ} (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i) (α : Fin s → ℕ → ℚ)
    {Y Z w d0 : ℝ} {K : ℕ} (hZ : 0 ≤ Z) (hw : 0 < w) (hd : Y ≤ d0)
    (hd' : d0 + ((K : ℝ) + 1) * w ≤ Z)
    (hfew : ∑ i, (marksIn (p i) (α i) Y Z).card ≤ K) :
    ∃ c, d0 ≤ c ∧ c + w ≤ d0 + ((K : ℝ) + 1) * w ∧
      ∀ i (j : ℕ), 1 ≤ j → c < (j : ℝ) * log (p i) → (j : ℝ) * log (p i) ≤ c + w →
        α i j = α i (j - 1) := by
  classical
  by_contra h
  have htK : ∀ t : Fin (K + 1), ((t : ℕ) : ℝ) ≤ K := fun t => by
    exact_mod_cast Nat.lt_succ_iff.mp t.2
  have key : ∀ t : Fin (K + 1), ∃ x : (_ : Fin s) × ℕ, 1 ≤ x.2 ∧ α x.1 x.2 ≠ α x.1 (x.2 - 1) ∧
      d0 + ((t : ℕ) : ℝ) * w < (x.2 : ℝ) * log (p x.1) ∧
      (x.2 : ℝ) * log (p x.1) ≤ d0 + ((t : ℕ) : ℝ) * w + w := by
    intro t
    by_contra hc
    refine h ⟨d0 + ((t : ℕ) : ℝ) * w, ?_, ?_, ?_⟩
    · have : 0 ≤ ((t : ℕ) : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hw.le
      linarith
    · have := mul_le_mul_of_nonneg_right (htK t) hw.le
      nlinarith
    · intro i j hj h1 h2
      by_contra hne
      exact hc ⟨⟨i, j⟩, hj, hne, h1, h2⟩
  choose f hf using key
  have hinj : Function.Injective f := by
    intro t t' he
    by_contra hne
    have h1 := hf t
    have h2 := hf t'
    rw [← he] at h2
    rcases lt_or_gt_of_ne (fun h : (t : ℕ) = t' => hne (Fin.ext h)) with hlt | hlt
    · have : ((t : ℕ) : ℝ) + 1 ≤ ((t' : ℕ) : ℝ) := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right this hw.le
      nlinarith [h1.2.2.2, h2.2.2.1]
    · have : ((t' : ℕ) : ℝ) + 1 ≤ ((t : ℕ) : ℝ) := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right this hw.le
      nlinarith [h2.2.2.2, h1.2.2.1]
  have hsub : (univ.image f) ⊆ univ.sigma (fun i => marksIn (p i) (α i) Y Z) := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := mem_image.mp hx
    rw [mem_sigma]
    refine ⟨mem_univ _, (mem_marksIn (hp _) hZ).mpr ⟨(hf t).1, (hf t).2.1, ?_, ?_⟩⟩
    · have : 0 ≤ ((t : ℕ) : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hw.le
      linarith [(hf t).2.2.1]
    · have := mul_le_mul_of_nonneg_right (htK t) hw.le
      nlinarith [(hf t).2.2.2]
  have := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, card_sigma] at this
  omega

/-- The primes of the bases. -/
def baseS {s : ℕ} (p : Fin s → ℕ) : Finset ℕ := (∏ i, p i).primeFactors

lemma nuS_prod {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime) {ι : Type*} (t : Finset ι) (f : ι → ℤ) :
    nuS S (∏ i ∈ t, f i) = ∏ i ∈ t, nuS S (f i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    have : ∀ r ∈ S, (padicNorm r ((1 : ℤ) : ℚ) : ℝ) = 1 := by
      intro r hr
      have : Fact r.Prime := ⟨hS r hr⟩
      simp
    simp [nuS]
  | insert a t ha ih => rw [prod_insert ha, prod_insert ha, nuS_mul hS, ih]

/-! ## The core -/

set_option maxHeartbeats 4000000 in
/-- If the windows `(Y k, R (Y k)]` carry at most `K` marks, then along a non-principal ultrafilter
one base has, at the start `c0 k` of a free stretch, an approximation with a fixed denominator. -/
theorem core {s : ℕ} (p : Fin s → ℕ) (hs : 2 ≤ s) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hE : SubspaceThm (baseS p))
    {R β : ℝ} (hβ : 1 ≤ β) (hR : (s : ℝ) * β < ((s : ℝ) - 1) * R) (K : ℕ)
    (Y : ℕ → ℝ) (hY : Tendsto Y atTop atTop) (ξ : ℕ → ℝ) {a b : ℝ} (ha : 0 < a)
    (hξ : ∀ k, a ≤ |ξ k| ∧ |ξ k| ≤ b)
    (α : ℕ → Fin s → ℕ → ℚ) (hα : ∀ k i, Approx (p i) (ξ k) (α k i))
    (hfew : ∀ k, ∑ i, (marksIn (p i) (α k i) (Y k) (R * Y k)).card ≤ K) :
    ∃ c0 w : ℕ → ℝ, Tendsto w (hyperfilter ℕ : Filter ℕ) atTop ∧
      (∀ᶠ k in (hyperfilter ℕ : Filter ℕ), β * Y k ≤ c0 k ∧ 0 ≤ w k ∧
        ∀ i (j : ℕ), 1 ≤ j → c0 k < (j : ℝ) * log (p i) → (j : ℝ) * log (p i) ≤ c0 k + w k →
          α k i j = α k i (j - 1)) ∧
      ∃ i0 : Fin s, ∃ M : ℕ, 0 < M ∧ ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
        ∃ z : ℤ, α k i0 ⌊c0 k / log (p i0)⌋₊ = z / M := by
  classical
  set U : Ultrafilter ℕ := hyperfilter ℕ with hUdef
  have hUat : (U : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hsβ : (s : ℝ) ≤ s * β := le_mul_of_one_le_right hs0.le hβ
  have hR0 : 0 < R := by
    by_contra h
    have : ((s : ℝ) - 1) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp h)
    linarith
  set δ : ℝ := (((s : ℝ) - 1) * R - s * β) / (4 * s) with hδdef
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have h4 : 4 * (s : ℝ) * δ = ((s : ℝ) - 1) * R - s * β := by
    rw [hδdef]
    field_simp
  have hdisj : β + 2 * δ ≤ R := by
    have h1 : (s : ℝ) * (4 * δ) < s * (R - β) := by nlinarith
    have h2 := lt_of_mul_lt_mul_left h1 hs0.le
    linarith
  set w : ℕ → ℝ := fun k => δ / ((K : ℝ) + 1) * Y k with hwdef
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hwK : ∀ k, ((K : ℝ) + 1) * w k = δ * Y k := by
    intro k
    simp only [hwdef]
    field_simp
  have h0 : ∀ k, ∃ c : ℝ, 0 < Y k → β * Y k ≤ c ∧ c + w k ≤ β * Y k + ((K : ℝ) + 1) * w k ∧
      ∀ i (j : ℕ), 1 ≤ j → c < (j : ℝ) * log (p i) → (j : ℝ) * log (p i) ≤ c + w k →
        α k i j = α k i (j - 1) := by
    intro k
    by_cases hk : 0 < Y k
    · have hw0 : 0 < w k := mul_pos (div_pos hδ hK1) hk
      have h1 : Y k ≤ β * Y k := le_mul_of_one_le_left hk.le hβ
      have h2 : β * Y k + ((K : ℝ) + 1) * w k ≤ R * Y k := by
        rw [hwK]
        have := mul_le_mul_of_nonneg_right (show β + δ ≤ R by linarith) hk.le
        nlinarith
      obtain ⟨c, hc⟩ := free_exists p hp (α k) (mul_nonneg hR0.le hk.le) hw0 h1 h2 (hfew k)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  have h1 : ∀ k, ∃ c : ℝ, 0 < Y k → (R - δ) * Y k ≤ c ∧ c + w k ≤ R * Y k ∧
      ∀ i (j : ℕ), 1 ≤ j → c < (j : ℝ) * log (p i) → (j : ℝ) * log (p i) ≤ c + w k →
        α k i j = α k i (j - 1) := by
    intro k
    by_cases hk : 0 < Y k
    · have hw0 : 0 < w k := mul_pos (div_pos hδ hK1) hk
      have h1 : Y k ≤ (R - δ) * Y k := le_mul_of_one_le_left hk.le (by linarith)
      have h2 : (R - δ) * Y k + ((K : ℝ) + 1) * w k ≤ R * Y k := by
        rw [hwK]; exact le_of_eq (by ring)
      obtain ⟨c, hc1, hc2, hc3⟩ :=
        free_exists p hp (α k) (mul_nonneg hR0.le hk.le) hw0 h1 h2 (hfew k)
      exact ⟨c, fun _ => ⟨hc1, le_trans hc2 h2, hc3⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c0 hc0 using h0
  choose c1 hc1 using h1
  have hYpos : ∀ᶠ k in (U : Filter ℕ), 0 < Y k := (hY.eventually_gt_atTop 0).filter_mono hUat
  have hYtop : Tendsto Y (U : Filter ℕ) atTop := hY.mono_left hUat
  have hwtop : Tendsto w (U : Filter ℕ) atTop := hYtop.const_mul_atTop (div_pos hδ hK1)
  have hL : ∀ i, 0 < log (p i : ℝ) := fun i =>
    log_pos (by exact_mod_cast (by have := hp i; omega : 1 < p i))
  set n : ℕ → Fin s → ℕ := fun k i => ⌊c0 k / log (p i)⌋₊ with hndef
  set N : ℕ → Fin s → ℕ := fun k i => ⌊c1 k / log (p i)⌋₊ with hNdef
  set Mk : ℕ → Fin s → Finset ℕ :=
    fun k i => (Ioc (n k i) (N k i)).filter (fun j => α k i j ≠ α k i (j - 1)) with hMk
  have basic : ∀ k, 0 < Y k → 0 ≤ w k ∧ 0 ≤ c0 k ∧ c0 k ≤ c1 k ∧ 0 ≤ c1 k ∧
      c0 k ≤ (β + δ) * Y k ∧ c1 k ≤ R * Y k := by
    intro k hk
    have hw0 : 0 ≤ w k := (mul_pos (div_pos hδ hK1) hk).le
    obtain ⟨a1, a2, _⟩ := hc0 k hk
    obtain ⟨b1, b2, _⟩ := hc1 k hk
    rw [hwK] at a2
    have c00 : 0 ≤ c0 k := le_trans (mul_nonneg (by linarith) hk.le) a1
    have a3 : c0 k ≤ (β + δ) * Y k := by nlinarith
    have a4 : (β + δ) * Y k ≤ (R - δ) * Y k :=
      mul_le_mul_of_nonneg_right (by linarith) hk.le
    have a5 : c0 k ≤ c1 k := le_trans a3 (le_trans a4 b1)
    exact ⟨hw0, c00, a5, le_trans c00 a5, a3, by linarith⟩
  have hmem : ∀ k, 0 < Y k → ∀ i, ∀ j ∈ Mk k i, 1 ≤ j ∧ α k i j ≠ α k i (j - 1) ∧
      n k i < j ∧ j ≤ N k i ∧ c0 k + w k < (j : ℝ) * log (p i) ∧
      (j : ℝ) * log (p i) ≤ c1 k := by
    intro k hk i j hj
    obtain ⟨_, c00, _, c10, _, _⟩ := basic k hk
    rw [hMk] at hj
    simp only [mem_filter, mem_Ioc] at hj
    obtain ⟨⟨hnj, hjN⟩, hmark⟩ := hj
    have hj1 : 1 ≤ j := by omega
    have g1 : c0 k < (j : ℝ) * log (p i) := by
      have h := (floor_pos_bounds (hp i) c00).2.1
      have h2 : (n k i : ℝ) + 1 ≤ j := by exact_mod_cast hnj
      exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_right h2 (hL i).le)
    refine ⟨hj1, hmark, hnj, hjN, ?_, ?_⟩
    · by_contra h
      exact hmark ((hc0 k hk).2.2 i j hj1 g1 (not_lt.mp h))
    · have h := (floor_pos_bounds (hp i) c10).1
      have h2 : (j : ℝ) ≤ N k i := by exact_mod_cast hjN
      exact le_trans (mul_le_mul_of_nonneg_right h2 (hL i).le) h
  have hcardM : ∀ k, 0 < Y k → ∑ i, (Mk k i).card ≤ K := by
    intro k hk
    refine le_trans (sum_le_sum (fun i _ => card_le_card (fun j hj => ?_))) (hfew k)
    obtain ⟨hw0, _, _, _, _, c1R⟩ := basic k hk
    obtain ⟨j1, jm, _, _, jlo, jhi⟩ := hmem k hk i j hj
    refine (mem_marksIn (hp i) (mul_nonneg hR0.le hk.le)).mpr ⟨j1, jm, ?_, le_trans jhi c1R⟩
    have : Y k ≤ c0 k := le_trans (le_mul_of_one_le_left hk.le hβ) (hc0 k hk).1
    linarith
  have he : ∀ k i j, ∃ e : ℤ, 1 ≤ j → |(e : ℝ)| ≤ ((p i : ℝ) - 1) ^ 2 ∧
      α k i j - α k i (j - 1) = e / (((p i : ℚ) - 1) * (p i : ℚ) ^ j) := by
    intro k i j
    by_cases hj : 1 ≤ j
    · obtain ⟨e, h⟩ := (hα k i).step j hj
      exact ⟨e, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using he
  set A : ℕ → Finset (Fin s × ℕ) :=
    fun k => univ.biUnion (fun i => (Mk k i).image (fun j => (i, j))) with hAdef
  have memA : ∀ k i j, (i, j) ∈ A k ↔ j ∈ Mk k i := by
    intro k i j
    simp only [hAdef, mem_biUnion, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨i', j', h, rfl, rfl⟩; exact h
    · intro h; exact ⟨i, j, h, rfl, rfl⟩
  have cardA : ∀ k, 0 < Y k → (A k).card ≤ K := by
    intro k hk
    refine le_trans card_biUnion_le (le_trans (sum_le_sum (fun i _ => card_image_le)) ?_)
    exact hcardM k hk
  obtain ⟨m, hmK, hcard⟩ : ∃ m ∈ range (K + 1), ∀ᶠ k in (U : Filter ℕ), (A k).card = m :=
    ev_const U (fun k => (A k).card) (range (K + 1))
      (hYpos.mono (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (cardA k hk))))
  set z : Fin s := ⟨0, by omega⟩ with hzdef
  set f : ℕ → Fin m → Fin s × ℕ := fun k t =>
    if h : (A k).card = m then (((A k).equivFinOfCardEq h).symm t).1 else (z, 0) with hfdef
  have good : ∀ᶠ k in (U : Filter ℕ), 0 < Y k ∧ (A k).card = m := hYpos.and hcard
  have f_mem : ∀ k, (A k).card = m → ∀ t, f k t ∈ A k := by
    intro k h t
    simp only [hfdef, dite_eq_left h]
    exact (((A k).equivFinOfCardEq h).symm t).2
  have f_inj : ∀ k, (A k).card = m → Function.Injective (f k) := by
    intro k h t t' htt
    simp only [hfdef, dite_eq_left h] at htt
    exact ((A k).equivFinOfCardEq h).symm.injective (Subtype.ext htt)
  have f_surj : ∀ k, (A k).card = m → ∀ x ∈ A k, ∃ t, f k t = x := by
    intro k h x hx
    refine ⟨(A k).equivFinOfCardEq h ⟨x, hx⟩, ?_⟩
    simp only [hfdef, dite_eq_left h, Equiv.symm_apply_apply]
  have hbase : ∀ t : Fin m, ∃ i : Fin s, ∀ᶠ k in (U : Filter ℕ), (f k t).1 = i := by
    intro t
    obtain ⟨i, _, hi⟩ := ev_const U (fun k => (f k t).1) univ (by simp)
    exact ⟨i, hi⟩
  choose base hbase using hbase
  set j : ℕ → Fin m → ℕ := fun k t => (f k t).2 with hjdef
  have hev : ∀ t : Fin m, ∃ v : ℤ, ∀ᶠ k in (U : Filter ℕ), e k (f k t).1 (f k t).2 = v := by
    intro t
    set P : ℤ := ((∑ i, p i : ℕ) : ℤ) with hP
    have : ∀ᶠ k in (U : Filter ℕ), e k (f k t).1 (f k t).2 ∈ Finset.Icc (-(P ^ 2)) (P ^ 2) := by
      refine good.mono (fun k hk => ?_)
      have hx := f_mem k hk.2 t
      rw [show f k t = ((f k t).1, (f k t).2) from rfl, memA] at hx
      have j1 := (hmem k hk.1 _ _ hx).1
      have hb := (he k (f k t).1 (f k t).2 j1).1
      have hle : p (f k t).1 ≤ ∑ i, p i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
      have h2 : ((p (f k t).1 : ℝ) - 1) ^ 2 ≤ (P : ℝ) ^ 2 := by
        have h3 : (1 : ℝ) ≤ p (f k t).1 := by
          exact_mod_cast (by have := hp (f k t).1; omega : 1 ≤ p (f k t).1)
        have h4' : (p (f k t).1 : ℝ) ≤ (P : ℝ) := by
          rw [hP]; exact_mod_cast hle
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h5 := le_trans hb h2
      rw [Finset.mem_Icc]
      exact abs_le.mp (by exact_mod_cast h5)
    obtain ⟨v, _, hv⟩ := ev_const U _ _ this
    exact ⟨v, hv⟩
  choose ev hev using hev
  have good2 : ∀ᶠ k in (U : Filter ℕ), (0 < Y k ∧ (A k).card = m) ∧
      ∀ t, (f k t).1 = base t ∧ e k (base t) (j k t) = ev t ∧ j k t ∈ Mk k (base t) := by
    have h := (eventually_all.mpr hbase).and (eventually_all.mpr hev)
    refine (good.and h).mono (fun k hk => ⟨hk.1, fun t => ?_⟩)
    have b1 := hk.2.1 t
    have e1 := hk.2.2 t
    have hx := f_mem k hk.1.2 t
    rw [show f k t = ((f k t).1, (f k t).2) from rfl, memA, b1] at hx
    rw [b1] at e1
    exact ⟨b1, e1, hx⟩
  -- blocks
  set Eqv : Fin m → Fin m → Prop := fun t t' =>
    base t = base t' ∧ ∃ d : ℤ, ∀ᶠ k in (U : Filter ℕ), (j k t : ℤ) - j k t' = d with hEqv
  have eqv_refl : ∀ t, Eqv t t := fun t => ⟨rfl, 0, Eventually.of_forall (fun k => sub_self _)⟩
  have eqv_symm : ∀ t t', Eqv t t' → Eqv t' t := by
    rintro t t' ⟨h1, d, h2⟩
    exact ⟨h1.symm, -d, h2.mono (fun k hk => by omega)⟩
  have eqv_trans : ∀ t t' t'', Eqv t t' → Eqv t' t'' → Eqv t t'' := by
    rintro t t' t'' ⟨h1, d, h2⟩ ⟨h3, d', h4⟩
    exact ⟨h1.trans h3, d + d', (h2.and h4).mono (fun k hk => by omega)⟩
  set B : Finset (Fin m) :=
    univ.filter (fun t => ∀ t', Eqv t' t → ∀ᶠ k in (U : Filter ℕ), j k t' ≤ j k t) with hBdef
  have hrep : ∀ t, ∃ r, r ∈ B ∧ Eqv t r := by
    intro t
    have hd : ∀ t', ∃ d : ℤ, Eqv t' t → ∀ᶠ k in (U : Filter ℕ), (j k t' : ℤ) - j k t = d := by
      intro t'
      by_cases h : Eqv t' t
      · obtain ⟨_, d, hd⟩ := h
        exact ⟨d, fun _ => hd⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose d hd using hd
    obtain ⟨r, hr, hmax⟩ := exists_max_image (univ.filter (fun t' => Eqv t' t)) d
      ⟨t, mem_filter.mpr ⟨mem_univ _, eqv_refl t⟩⟩
    have hrt : Eqv r t := (mem_filter.mp hr).2
    refine ⟨r, mem_filter.mpr ⟨mem_univ _, fun t' ht' => ?_⟩, eqv_symm _ _ hrt⟩
    have ht't : Eqv t' t := eqv_trans _ _ _ ht' hrt
    have hle := hmax t' (mem_filter.mpr ⟨mem_univ _, ht't⟩)
    refine ((hd t' ht't).and (hd r hrt)).mono (fun k hk => ?_)
    omega
  choose rep hrepB hrep using hrep
  have uniq : ∀ r r', r ∈ B → r' ∈ B → Eqv r r' → r = r' := by
    intro r r' hr hr' h
    have a1 := (mem_filter.mp hr').2 r h
    have a2 := (mem_filter.mp hr).2 r' (eqv_symm _ _ h)
    obtain ⟨k, hk⟩ := (good2.and (a1.and a2)).exists
    obtain ⟨⟨hk1, hk2⟩, hk3, hk4⟩ := hk
    refine f_inj k hk1.2 (Prod.ext ?_ ?_)
    · rw [(hk2 r).1, (hk2 r').1]; exact h.1
    · exact le_antisymm hk3 hk4
  have hDex : ∀ t, ∃ D : ℕ, ∀ᶠ k in (U : Filter ℕ), j k t + D = j k (rep t) := by
    intro t
    obtain ⟨_, d, hd⟩ := hrep t
    have hle := (mem_filter.mp (hrepB t)).2 t (hrep t)
    refine ⟨(-d).toNat, (hd.and hle).mono (fun k hk => ?_)⟩
    omega
  choose D hD using hDex
  set θ : Fin m → ℚ := fun r => ∑ t ∈ univ.filter (fun t => rep t = r),
    (ev t : ℚ) * (p (base r) : ℚ) ^ (D t) / ((p (base r) : ℚ) - 1) with hθ
  have hpq0 : ∀ i, (p i : ℚ) ≠ 0 := fun i => by
    exact_mod_cast (by have := hp i; omega : p i ≠ 0)
  have hpq1 : ∀ i, (p i : ℚ) - 1 ≠ 0 := fun i => by
    have : (2 : ℚ) ≤ p i := by exact_mod_cast hp i
    intro h; linarith
  have hsplit : ∀ᶠ k in (U : Filter ℕ), ∀ i,
      α k i (N k i) = α k i (n k i) +
        ∑ r ∈ B.filter (fun r => base r = i), θ r / (p i : ℚ) ^ (j k r) := by
    refine (good2.and (eventually_all.mpr hD)).mono (fun k hk i => ?_)
    obtain ⟨⟨⟨hy, hc⟩, ht⟩, hDk⟩ := hk
    have hnN : n k i ≤ N k i :=
      Nat.floor_mono (div_le_div_of_nonneg_right (basic k hy).2.2.1 (hL i).le)
    have e1 : α k i (N k i) - α k i (n k i) = ∑ t ∈ univ.filter (fun t => base t = i),
        (ev t : ℚ) / (((p i : ℚ) - 1) * (p i : ℚ) ^ (j k t)) := by
      rw [telescope (α k i) hnN]
      symm
      refine sum_bij (fun t _ => j k t) ?_ ?_ ?_ ?_
      · intro t htm
        have hbt := (mem_filter.mp htm).2
        have := (ht t).2.2
        rw [hbt] at this
        exact this
      · intro t htm t' htm' hjj
        refine f_inj k hc (Prod.ext ?_ hjj)
        rw [(ht t).1, (ht t').1, (mem_filter.mp htm).2, (mem_filter.mp htm').2]
      · intro x hx
        have hxA : (i, x) ∈ A k := (memA k i x).mpr hx
        obtain ⟨t, htx⟩ := f_surj k hc _ hxA
        refine ⟨t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [← (ht t).1, htx]
        · show (f k t).2 = x
          rw [htx]
      · intro t htm
        have hbt := (mem_filter.mp htm).2
        have hx := (ht t).2.2
        have j1 := (hmem k hy _ _ hx).1
        have h := (he k (base t) (j k t) j1).2
        rw [(ht t).2.1, hbt] at h
        exact h.symm
    have e2 : ∑ t ∈ univ.filter (fun t => base t = i),
          (ev t : ℚ) / (((p i : ℚ) - 1) * (p i : ℚ) ^ (j k t))
        = ∑ r ∈ B.filter (fun r => base r = i), θ r / (p i : ℚ) ^ (j k r) := by
      rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun t => base t = i))
        (t := B.filter (fun r => base r = i)) (g := rep)]
      · refine sum_congr rfl (fun r hr => ?_)
        obtain ⟨hrB, hri⟩ := mem_filter.mp hr
        have hfib : (univ.filter (fun t => base t = i)).filter (fun t => rep t = r)
            = univ.filter (fun t => rep t = r) := by
          ext t
          simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
          intro h
          have := (hrep t).1
          rw [this, h, hri]
        rw [hfib, hθ]
        simp only
        rw [sum_div]
        refine sum_congr rfl (fun t htm => ?_)
        have htr : rep t = r := (mem_filter.mp htm).2
        have hpow : (p i : ℚ) ^ (j k r) = (p i : ℚ) ^ (j k t) * (p i : ℚ) ^ (D t) := by
          rw [← pow_add, ← htr, hDk t]
        rw [hri, hpow]
        have h1 := hpq0 i
        have h2 := hpq1 i
        field_simp
      · intro t htm
        refine mem_filter.mpr ⟨hrepB t, ?_⟩
        rw [← (hrep t).1]
        exact (mem_filter.mp htm).2
    rw [← e2, ← e1]
    ring
  -- the vector
  have hrnum : ∀ k i, ∃ r : ℤ, α k i (n k i) = r / ((p i : ℚ) ^ (n k i) * ((p i : ℚ) - 1)) :=
    fun k i => (hα k i).num _
  choose r hr using hrnum
  set x : ℕ → Fin s ⊕ {t // t ∈ B} → ℤ := fun k => Sum.elim
    (fun i => (r k i * ∏ l ∈ univ.erase i, ((p l : ℤ) - 1))
      * ((p i : ℤ) ^ (N k i - n k i) * ∏ l ∈ univ.erase i, (p l : ℤ) ^ (N k l)))
    (fun t => (∏ l, ((p l : ℤ) - 1))
      * ((p (base t.1) : ℤ) ^ (N k (base t.1) - j k t.1)
        * ∏ l ∈ univ.erase (base t.1), (p l : ℤ) ^ (N k l))) with hxdef
  set GQ : ℚ := ∏ i, ((p i : ℚ) - 1) with hGQ
  set DQ : ℕ → ℚ := fun k => ∏ i, (p i : ℚ) ^ (N k i) with hDQ
  have hxl : ∀ k, 0 < Y k → ∀ i, (x k (Sum.inl i) : ℚ) = GQ * DQ k * α k i (n k i) := by
    intro k hk i
    have hnN : n k i ≤ N k i :=
      Nat.floor_mono (div_le_div_of_nonneg_right (basic k hk).2.2.1 (hL i).le)
    have e1 : GQ = (∏ l ∈ univ.erase i, ((p l : ℚ) - 1)) * ((p i : ℚ) - 1) := by
      rw [hGQ]; exact (prod_erase_mul univ _ (mem_univ i)).symm
    have e2 : DQ k = (∏ l ∈ univ.erase i, (p l : ℚ) ^ (N k l))
        * ((p i : ℚ) ^ (N k i - n k i) * (p i : ℚ) ^ (n k i)) := by
      rw [← pow_add, Nat.sub_add_cancel hnN]
      exact (prod_erase_mul univ (fun l => (p l : ℚ) ^ (N k l)) (mem_univ i)).symm
    rw [hr k i, e1, e2]
    simp only [hxdef, Sum.elim_inl]
    push_cast
    have h1 := hpq0 i
    have h2 := hpq1 i
    field_simp
  have hxr : ∀ k t, j k t.1 ≤ N k (base t.1) →
      (x k (Sum.inr t) : ℚ) = GQ * DQ k / (p (base t.1) : ℚ) ^ (j k t.1) := by
    intro k t hjN
    set i := base t.1 with hi
    have e2 : DQ k = (∏ l ∈ univ.erase i, (p l : ℚ) ^ (N k l))
        * ((p i : ℚ) ^ (N k i - j k t.1) * (p i : ℚ) ^ (j k t.1)) := by
      rw [← pow_add, Nat.sub_add_cancel hjN]
      exact (prod_erase_mul univ (fun l => (p l : ℚ) ^ (N k l)) (mem_univ i)).symm
    rw [eq_div_iff (pow_ne_zero _ (hpq0 i)), e2, hGQ]
    simp only [hxdef, Sum.elim_inr, ← hi]
    push_cast
    ring
  -- the forms
  set Tf : Fin s → ((Fin s ⊕ {t // t ∈ B}) → ℚ) →ₗ[ℚ] ℚ := fun i =>
    LinearMap.proj (Sum.inl i) + ∑ t ∈ univ.filter (fun t : {t // t ∈ B} => base t.1 = i),
      θ t.1 • LinearMap.proj (Sum.inr t) with hTf
  have Tf_apply : ∀ i v, Tf i v = v (Sum.inl i)
      + ∑ t ∈ univ.filter (fun t : {t // t ∈ B} => base t.1 = i), θ t.1 * v (Sum.inr t) := by
    intro i v
    simp [hTf, LinearMap.sum_apply]
  set Φ : ((Fin s ⊕ {t // t ∈ B}) → ℚ) →ₗ[ℚ] ((Fin s ⊕ {t // t ∈ B}) → ℚ) :=
    LinearMap.pi (Sum.elim
      (fun i => if i = z then LinearMap.proj (Sum.inl z) else Tf i - Tf z)
      (fun t => LinearMap.proj (Sum.inr t))) with hΦ
  have Φ_z : ∀ v, Φ v (Sum.inl z) = v (Sum.inl z) := by
    intro v; simp [hΦ]
  have Φ_i : ∀ v i, i ≠ z → Φ v (Sum.inl i) = Tf i v - Tf z v := by
    intro v i hi; simp [hΦ, hi]
  have Φ_r : ∀ v t, Φ v (Sum.inr t) = v (Sum.inr t) := by
    intro v t; simp [hΦ]
  set Am := LinearMap.toMatrix' Φ with hAm
  have hmul : ∀ v, Am.mulVec v = Φ v := fun v => LinearMap.toMatrix'_mulVec Φ v
  have hdet : Am.det ≠ 0 := by
    intro h
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    rw [hmul] at hv
    have vr : ∀ t, v (Sum.inr t) = 0 := fun t => by
      rw [← Φ_r v t, hv]; rfl
    have vz : v (Sum.inl z) = 0 := by rw [← Φ_z v, hv]; rfl
    have Tv : ∀ i, Tf i v = v (Sum.inl i) := by
      intro i
      rw [Tf_apply, sum_eq_zero (fun t _ => by rw [vr t, mul_zero]), add_zero]
    refine hv0 (funext (fun u => ?_))
    rcases u with i | t
    · by_cases hi : i = z
      · rw [hi]; exact vz
      · have h2 := Φ_i v i hi
        rw [hv, Tv, Tv, vz, sub_zero] at h2
        exact h2.symm
    · exact vr t
  set S := baseS p with hSdef
  have hS : ∀ q ∈ S, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hprod0 : ∏ i, p i ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => by have := hp i; omega)
  have punit : ∀ i, nuS S (p i : ℤ) = 1 := fun i =>
    nuS_unit hS (by have := hp i; omega)
      (Nat.primeFactors_mono (dvd_prod_of_mem p (mem_univ i)) hprod0)
  set ε : ℝ := δ / R with hεdef
  have hε : 0 < ε := div_pos hδ hR0
  have hcard2 : 2 ≤ Fintype.card (Fin s ⊕ {t // t ∈ B}) := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨T0, hT0, hsubsp⟩ := hE hS (Fin s ⊕ {t // t ∈ B}) hcard2 Am hdet ε hε
  -- constants
  set P : ℝ := ∑ i, (p i : ℝ) with hPdef
  have hpP : ∀ i, (p i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun i => (p i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  have hpr : ∀ i, (2 : ℝ) ≤ p i := fun i => by exact_mod_cast hp i
  have hP0 : 0 < P := lt_of_lt_of_le (by linarith [hpr z]) (hpP z)
  set Gr : ℝ := ∏ i, ((p i : ℝ) - 1) with hGr
  have hGr1 : 1 ≤ Gr := by
    have h := Finset.prod_le_prod₀ (s := univ) (f := fun _ : Fin s => (1 : ℝ))
      (g := fun i => (p i : ℝ) - 1) (fun _ _ => zero_le_one) (fun i _ => by linarith [hpr i])
    rwa [prod_const_one] at h
  have hGr0 : 0 < Gr := by linarith
  have hGQr : (GQ : ℝ) = Gr := by
    rw [hGQ, hGr]; push_cast; rfl
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hξ 0).2
  have hbetaY : Tendsto (fun k => β * Y k) (U : Filter ℕ) atTop :=
    hYtop.const_mul_atTop (by linarith)
  have hexp0 : Tendsto (fun k => P * exp (-(β * Y k))) (U : Filter ℕ) (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp hbetaY).const_mul P
    rwa [mul_zero] at this
  have hηclose : ∀ k, 0 < Y k → ∀ i, |ξ k - (α k i (n k i) : ℝ)| ≤ P * exp (-(β * Y k)) := by
    intro k hk i
    refine le_trans (close_at (hp i) (hα k i) (basic k hk).2.1) ?_
    exact mul_le_mul (hpP i) (exp_le_exp.mpr (neg_le_neg (hc0 k hk).1)) (exp_pos _).le hP0.le
  have hηb : ∀ k i, |(α k i (n k i) : ℝ)| ≤ b + 1 := by
    intro k i
    have h := (hα k i).close (n k i)
    have h1 : (1 : ℝ) / (p i : ℝ) ^ (n k i) ≤ 1 := by
      have : (1 : ℝ) ≤ (p i : ℝ) ^ (n k i) := one_le_pow₀ (by linarith [hpr i])
      rw [div_le_one (by linarith)]; exact this
    have h2 := le_trans h h1
    have h3 := abs_sub_abs_le_abs_sub (α k i (n k i) : ℝ) (ξ k)
    rw [abs_sub_comm] at h3
    linarith [(hξ k).2]
  have hηne : ∀ᶠ k in (U : Filter ℕ), ∀ i, α k i (n k i) ≠ 0 := by
    refine (hYpos.and (hexp0.eventually_lt_const ha)).mono (fun k hk i h => ?_)
    have h1 := hηclose k hk.1 i
    rw [h, Rat.cast_zero, sub_zero] at h1
    linarith [(hξ k).1, hk.2]
  set C1 : ℝ := Gr * (b + 1) * (2 * P * Gr) ^ (s - 1) * Gr ^ K with hC1
  set C2 : ℝ := Gr * (b + 2) with hC2
  have hC10 : 0 ≤ C1 := by
    have : 0 ≤ b + 1 := by linarith
    positivity
  have hC20 : 0 < C2 := mul_pos hGr0 (by linarith)
  have hsmall : ∀ᶠ k in (U : Filter ℕ),
      C1 * C2 ^ ε * exp (-(((s : ℝ) + 1) * δ * Y k)) ≤ 1 := by
    have h1 : Tendsto (fun k => ((s : ℝ) + 1) * δ * Y k) (U : Filter ℕ) atTop :=
      hYtop.const_mul_atTop (mul_pos (by linarith) hδ)
    have h2 := (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (C1 * C2 ^ ε)
    rw [mul_zero] at h2
    exact (h2.eventually_lt_const zero_lt_one).mono (fun k hk => le_of_lt hk)
  have hrel : ∀ᶠ k in (U : Filter ℕ), ∃ c ∈ (T0 : Set ((Fin s ⊕ {t // t ∈ B}) → ℚ)),
      ∑ v, c v * (x k v : ℚ) = 0 := by
    refine (good2.and (hsplit.and (hηne.and hsmall))).mono (fun k hk => ?_)
    obtain ⟨⟨⟨hy, hcA⟩, ht⟩, hsp, hne, hsm⟩ := hk
    obtain ⟨hw0, c00, c01, c10, c0u, c1u⟩ := basic k hy
    have hjN : ∀ t : {t // t ∈ B}, j k t.1 ≤ N k (base t.1) := fun t =>
      (hmem k hy _ _ (ht t.1).2.2).2.2.2.1
    set DR : ℝ := ∏ i, (p i : ℝ) ^ (N k i) with hDR
    have hDR0 : 0 < DR := prod_pos (fun i _ => pow_pos (by linarith [hpr i]) _)
    have hDQr : (DQ k : ℝ) = DR := by
      simp only [hDQ, hDR]; push_cast; rfl
    have hxlr : ∀ i, (x k (Sum.inl i) : ℝ) = Gr * DR * (α k i (n k i) : ℝ) := by
      intro i
      have h := congrArg (fun q : ℚ => (q : ℝ)) (hxl k hy i)
      simp only [Rat.cast_mul, Rat.cast_intCast] at h
      rw [h, hGQr, hDQr]
    have hxrr : ∀ t, (x k (Sum.inr t) : ℝ)
        = Gr * DR / (p (base t.1) : ℝ) ^ (j k t.1) := by
      intro t
      have h := congrArg (fun q : ℚ => (q : ℝ)) (hxr k t (hjN t))
      simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_pow,
        Rat.cast_natCast] at h
      rw [h, hGQr, hDQr]
    have hxz : x k (Sum.inl z) ≠ 0 := by
      intro h
      have h1 := hxlr z
      rw [h, Int.cast_zero] at h1
      have h2 : (α k z (n k z) : ℝ) ≠ 0 := by exact_mod_cast hne z
      exact (mul_ne_zero (mul_pos hGr0 hDR0).ne' h2) h1.symm
    have hx0 : x k ≠ 0 := fun h => hxz (by rw [h]; rfl)
    set ρ : ℤ → ℝ := fun v => ∏ q ∈ S, (padicNorm q (v : ℚ) : ℝ) with hρ
    have hρ0 : ∀ v, 0 ≤ ρ v := fun v =>
      prod_nonneg (fun q _ => by exact_mod_cast padicNorm.nonneg (p := q) (v : ℚ))
    have hnuρ : ∀ v : ℤ, nuS S v = |(v : ℝ)| * ρ v := fun v => rfl
    -- bounds for the three kinds of factors
    have hnul : ∀ i, nuS S (x k (Sum.inl i))
        ≤ Gr * |(α k i (n k i) : ℝ)| * (p i : ℝ) ^ (n k i) := by
      intro i
      have hunit : nuS S ((p i : ℤ) ^ (N k i - n k i)
          * ∏ l ∈ univ.erase i, (p l : ℤ) ^ (N k l)) = 1 := by
        rw [nuS_mul hS, nuS_pow hS, punit, one_pow, one_mul, nuS_prod hS]
        exact prod_eq_one (fun l _ => by rw [nuS_pow hS, punit, one_pow])
      have h1 : nuS S (x k (Sum.inl i))
          ≤ |((r k i * ∏ l ∈ univ.erase i, ((p l : ℤ) - 1) : ℤ) : ℝ)| := by
        have e : x k (Sum.inl i) = (r k i * ∏ l ∈ univ.erase i, ((p l : ℤ) - 1))
            * ((p i : ℤ) ^ (N k i - n k i) * ∏ l ∈ univ.erase i, (p l : ℤ) ^ (N k l)) := rfl
        rw [e, nuS_mul hS, hunit, mul_one]
        exact nuS_le_abs hS _
      refine le_trans h1 (le_of_eq ?_)
      have hp1 : (0 : ℝ) < (p i : ℝ) - 1 := by linarith [hpr i]
      have hpn : (0 : ℝ) < (p i : ℝ) ^ (n k i) := pow_pos (by linarith [hpr i]) _
      have hrv : (r k i : ℝ) = (α k i (n k i) : ℝ) * ((p i : ℝ) ^ (n k i) * ((p i : ℝ) - 1)) := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) (hr k i)
        simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
          Rat.cast_sub, Rat.cast_one] at h
        rw [h, div_mul_cancel₀ _ (mul_pos hpn hp1).ne']
      have hG' : Gr = (∏ l ∈ univ.erase i, ((p l : ℝ) - 1)) * ((p i : ℝ) - 1) := by
        rw [hGr]; exact (prod_erase_mul univ _ (mem_univ i)).symm
      have hpos : 0 ≤ ∏ l ∈ univ.erase i, ((p l : ℝ) - 1) :=
        prod_nonneg (fun l _ => by linarith [hpr l])
      push_cast
      rw [abs_mul, abs_of_nonneg hpos, hrv, abs_mul, abs_of_pos (mul_pos hpn hp1), hG']
      ring
    have hpn_le : ∀ i, (p i : ℝ) ^ (n k i) ≤ exp (c0 k) := fun i =>
      (floor_pos_bounds (hp i) c00).2.2
    have f1 : |((Am.mulVec (fun v => (x k v : ℚ)) (Sum.inl z) : ℚ) : ℝ)| * ρ (x k (Sum.inl z))
        ≤ Gr * (b + 1) * exp (c0 k) := by
      rw [hmul, Φ_z, Rat.cast_intCast, ← hnuρ]
      refine le_trans (hnul z) ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hηb k z) hGr0.le) (hpn_le z)
        (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hGr0.le (by linarith))
    have hTv : ∀ i, (Tf i (fun v => (x k v : ℚ)) : ℚ) = GQ * DQ k * α k i (N k i) := by
      intro i
      rw [Tf_apply, hsp i, hxl k hy i, mul_add, mul_sum]
      congr 1
      refine sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
      · intro t htm
        exact mem_filter.mpr ⟨t.2, (mem_filter.mp htm).2⟩
      · intro t _ t' _ h
        exact Subtype.ext h
      · intro u hu
        obtain ⟨huB, hub⟩ := mem_filter.mp hu
        exact ⟨⟨u, huB⟩, mem_filter.mpr ⟨mem_univ _, hub⟩, rfl⟩
      · intro t htm
        have hbt : base t.1 = i := (mem_filter.mp htm).2
        rw [hxr k t (hjN t), hbt]
        ring
    have hfar : ∀ i, |ξ k - (α k i (N k i) : ℝ)| ≤ P * exp (-(c1 k + w k)) := by
      intro i
      have h := free_close (hp i) (hα k i) c10 (show c1 k ≤ c1 k + w k by linarith)
        (fun q hq1 hq2 hq3 => (hc1 k hy).2.2 i q hq1 hq2 hq3)
      exact le_trans h.le (mul_le_mul_of_nonneg_right (hpP i) (exp_pos _).le)
    have f2 : ∀ i ∈ univ.erase z,
        |((Am.mulVec (fun v => (x k v : ℚ)) (Sum.inl i) : ℚ) : ℝ)| * ρ (x k (Sum.inl i))
          ≤ 2 * P * Gr * exp (c0 k - c1 k - w k) := by
      intro i hi
      have hiz : i ≠ z := (mem_erase.mp hi).1
      have habs : |((Am.mulVec (fun v => (x k v : ℚ)) (Sum.inl i) : ℚ) : ℝ)|
          ≤ Gr * DR * (2 * P * exp (-(c1 k + w k))) := by
        rw [hmul, Φ_i _ _ hiz, hTv, hTv, ← mul_sub, Rat.cast_mul, Rat.cast_mul, hGQr, hDQr,
          Rat.cast_sub, abs_mul, abs_of_pos (mul_pos hGr0 hDR0)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos hGr0 hDR0).le
        have h1 := hfar i
        have h2 := hfar z
        rw [abs_sub_comm] at h1
        have h3 := abs_sub_le (α k i (N k i) : ℝ) (ξ k) (α k z (N k z) : ℝ)
        linarith
      have hρi : ρ (x k (Sum.inl i)) ≤ exp (c0 k) / DR := by
        have h2 : (α k i (n k i) : ℝ) ≠ 0 := by exact_mod_cast hne i
        have hxa : |(x k (Sum.inl i) : ℝ)| = Gr * DR * |(α k i (n k i) : ℝ)| := by
          rw [hxlr, abs_mul, abs_of_pos (mul_pos hGr0 hDR0)]
        have h3 := hnul i
        rw [hnuρ, hxa] at h3
        have hpos : 0 < Gr * |(α k i (n k i) : ℝ)| := mul_pos hGr0 (abs_pos.mpr h2)
        have h4' : DR * ρ (x k (Sum.inl i)) ≤ (p i : ℝ) ^ (n k i) := by
          refine le_of_mul_le_mul_left ?_ hpos
          calc Gr * |(α k i (n k i) : ℝ)| * (DR * ρ (x k (Sum.inl i)))
              = Gr * DR * |(α k i (n k i) : ℝ)| * ρ (x k (Sum.inl i)) := by ring
            _ ≤ Gr * |(α k i (n k i) : ℝ)| * (p i : ℝ) ^ (n k i) := h3
        rw [le_div_iff₀ hDR0, mul_comm]
        exact le_trans h4' (hpn_le i)
      refine le_trans (mul_le_mul habs hρi (hρ0 _)
        (mul_nonneg (mul_pos hGr0 hDR0).le (mul_nonneg (by linarith) (exp_pos _).le)))
        (le_of_eq ?_)
      rw [show c0 k - c1 k - w k = -(c1 k + w k) + c0 k by ring, exp_add]
      have := hDR0.ne'
      field_simp
    have f3 : ∀ t : {t // t ∈ B},
        |((Am.mulVec (fun v => (x k v : ℚ)) (Sum.inr t) : ℚ) : ℝ)| * ρ (x k (Sum.inr t))
          ≤ Gr := by
      intro t
      rw [hmul, Φ_r, Rat.cast_intCast, ← hnuρ]
      have hunit : nuS S ((p (base t.1) : ℤ) ^ (N k (base t.1) - j k t.1)
          * ∏ l ∈ univ.erase (base t.1), (p l : ℤ) ^ (N k l)) = 1 := by
        rw [nuS_mul hS, nuS_pow hS, punit, one_pow, one_mul, nuS_prod hS]
        exact prod_eq_one (fun l _ => by rw [nuS_pow hS, punit, one_pow])
      have e : x k (Sum.inr t) = (∏ l, ((p l : ℤ) - 1))
          * ((p (base t.1) : ℤ) ^ (N k (base t.1) - j k t.1)
            * ∏ l ∈ univ.erase (base t.1), (p l : ℤ) ^ (N k l)) := rfl
      rw [e, nuS_mul hS, hunit, mul_one]
      refine le_trans (nuS_le_abs hS _) (le_of_eq ?_)
      push_cast
      exact abs_of_pos hGr0
    have hBK : Fintype.card {t // t ∈ B} ≤ K := by
      rw [Fintype.card_coe]
      refine le_trans (card_le_univ _) ?_
      rw [Fintype.card_fin]
      exact Nat.lt_succ_iff.mp (mem_range.mp hmK)
    have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    have hmain : (∏ u, |((Am.mulVec (fun v => (x k v : ℚ)) u : ℚ) : ℝ)|)
        * (∏ q ∈ S, ∏ v, (padicNorm q (x k v : ℚ) : ℝ))
          ≤ C1 * exp (-((2 * (s : ℝ) + 1) * δ * Y k)) := by
      rw [prod_comm (s := S), ← prod_mul_distrib]
      change ∏ u, |((Am.mulVec (fun v => (x k v : ℚ)) u : ℚ) : ℝ)| * ρ (x k u) ≤ _
      rw [Fintype.prod_sum_type, ← mul_prod_erase univ _ (mem_univ z)]
      have hnn : ∀ u, 0 ≤ |((Am.mulVec (fun v => (x k v : ℚ)) u : ℚ) : ℝ)| * ρ (x k u) :=
        fun u => mul_nonneg (abs_nonneg _) (hρ0 _)
      have p2 : ∏ i ∈ univ.erase z,
          |((Am.mulVec (fun v => (x k v : ℚ)) (Sum.inl i) : ℚ) : ℝ)| * ρ (x k (Sum.inl i))
            ≤ (2 * P * Gr * exp (c0 k - c1 k - w k)) ^ (s - 1) := by
        refine le_trans (Finset.prod_le_prod₀ (fun i _ => hnn _) f2) (le_of_eq ?_)
        rw [prod_const, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
      have p3 : ∏ t : {t // t ∈ B},
          |((Am.mulVec (fun v => (x k v : ℚ)) (Sum.inr t) : ℚ) : ℝ)| * ρ (x k (Sum.inr t))
            ≤ Gr ^ K := by
        refine le_trans (Finset.prod_le_prod₀ (fun t _ => hnn _) (fun t _ => f3 t)) ?_
        rw [prod_const, card_univ]
        exact pow_le_pow_right₀ hGr1 hBK
      have hb1 : 0 ≤ Gr * (b + 1) * exp (c0 k) :=
        mul_nonneg (mul_nonneg hGr0.le (by linarith)) (exp_pos _).le
      have hb2 : 0 ≤ (2 * P * Gr * exp (c0 k - c1 k - w k)) ^ (s - 1) := by positivity
      refine le_trans (mul_le_mul (mul_le_mul f1 p2 (prod_nonneg (fun i _ => hnn _)) hb1) p3
        (prod_nonneg (fun t _ => hnn _)) (mul_nonneg hb1 hb2)) ?_
      have hexp : exp (c0 k) * exp (c0 k - c1 k - w k) ^ (s - 1)
          ≤ exp (-((2 * (s : ℝ) + 1) * δ * Y k)) := by
        rw [← exp_nat_mul, ← exp_add, hs1]
        refine exp_le_exp.mpr ?_
        have b1 := (hc1 k hy).1
        have m1 : (s : ℝ) * c0 k ≤ s * ((β + δ) * Y k) := mul_le_mul_of_nonneg_left c0u hs0.le
        have m2 : ((s : ℝ) - 1) * ((R - δ) * Y k) ≤ ((s : ℝ) - 1) * c1 k :=
          mul_le_mul_of_nonneg_left b1 (by linarith)
        have m3 : 0 ≤ ((s : ℝ) - 1) * w k := mul_nonneg (by linarith) hw0
        have m4 : (s : ℝ) * ((β + δ) * Y k) - ((s : ℝ) - 1) * ((R - δ) * Y k)
            = -((2 * (s : ℝ) + 1) * δ * Y k) := by
          have : ((s : ℝ) - 1) * R = 4 * s * δ + s * β := by linarith
          linear_combination (-(Y k)) * this
        linarith
      calc Gr * (b + 1) * exp (c0 k) * (2 * P * Gr * exp (c0 k - c1 k - w k)) ^ (s - 1) * Gr ^ K
          = C1 * (exp (c0 k) * exp (c0 k - c1 k - w k) ^ (s - 1)) := by
            rw [hC1, mul_pow (2 * P * Gr)]; ring
        _ ≤ C1 * exp (-((2 * (s : ℝ) + 1) * δ * Y k)) := mul_le_mul_of_nonneg_left hexp hC10
    have hDRle : DR ≤ exp ((s : ℝ) * (R * Y k)) := by
      have h : DR ≤ ∏ _i : Fin s, exp (c1 k) :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (Nat.cast_nonneg _) _)
          (fun i _ => (floor_pos_bounds (hp i) c10).2.2)
      rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul] at h
      exact le_trans h (exp_le_exp.mpr (mul_le_mul_of_nonneg_left c1u hs0.le))
    have hnorm : ‖x k‖ ≤ C2 * exp ((s : ℝ) * (R * Y k)) := by
      have hGD : Gr * DR * (b + 2) ≤ C2 * exp ((s : ℝ) * (R * Y k)) := by
        rw [hC2]
        have := mul_le_mul_of_nonneg_left hDRle (mul_nonneg hGr0.le (show 0 ≤ b + 2 by linarith))
        nlinarith
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC20.le (exp_pos _).le)).mpr (fun u => ?_)
      rw [Int.norm_eq_abs]
      refine le_trans ?_ hGD
      have hGD0 : 0 ≤ Gr * DR := (mul_pos hGr0 hDR0).le
      rcases u with i | t
      · rw [hxlr, abs_mul, abs_of_nonneg hGD0]
        exact mul_le_mul_of_nonneg_left (le_trans (hηb k i) (by linarith)) hGD0
      · rw [hxrr, abs_div, abs_of_nonneg hGD0]
        have h1 : (1 : ℝ) ≤ |(p (base t.1) : ℝ) ^ (j k t.1)| := by
          rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
          exact one_le_pow₀ (by linarith [hpr (base t.1)])
        refine le_trans (div_le_self hGD0 h1) ?_
        exact le_mul_of_one_le_right hGD0 (by linarith)
    have hnorm1 : 1 ≤ ‖x k‖ := by
      refine le_trans ?_ (norm_le_pi_norm (x k) (Sum.inl z))
      rw [Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hxz
    have hfin : (∏ u, |((Am.mulVec (fun v => (x k v : ℚ)) u : ℚ) : ℝ)|)
        * (∏ q ∈ S, ∏ v, (padicNorm q (x k v : ℚ) : ℝ)) ≤ ‖x k‖ ^ (-ε) := by
      have hnpos : 0 < ‖x k‖ := by linarith
      rw [rpow_neg hnpos.le, ← one_div, le_div_iff₀ (rpow_pos_of_pos hnpos _)]
      have h1 : ‖x k‖ ^ ε ≤ C2 ^ ε * exp ((s : ℝ) * δ * Y k) := by
        refine le_trans (rpow_le_rpow hnpos.le hnorm hε.le) (le_of_eq ?_)
        rw [mul_rpow hC20.le (exp_pos _).le, ← exp_mul]
        congr 2
        rw [hεdef]
        have := hR0.ne'
        field_simp
      refine le_trans (mul_le_mul hmain h1 (rpow_nonneg hnpos.le _)
        (mul_nonneg hC10 (exp_pos _).le)) (le_trans (le_of_eq ?_) hsm)
      rw [show -(((s : ℝ) + 1) * δ * Y k)
        = -((2 * (s : ℝ) + 1) * δ * Y k) + (s : ℝ) * δ * Y k by ring, exp_add]
      ring
    exact hsubsp (x k) hx0 hfin
  rw [Ultrafilter.eventually_exists_mem_iff T0.finite_toSet] at hrel
  obtain ⟨c, hcT, hc⟩ := hrel
  have hc_ne : c ≠ 0 := hT0 c hcT
  set term : ℕ → Fin s ⊕ {t // t ∈ B} → ℚ := fun k => Sum.elim
    (fun i => c (Sum.inl i) * α k i (n k i))
    (fun t => c (Sum.inr t) / (p (base t.1) : ℚ) ^ (j k t.1)) with hterm
  have hGQ0 : GQ ≠ 0 := by
    rw [hGQ]; exact prod_ne_zero_iff.mpr (fun i _ => hpq1 i)
  have hsum : ∀ᶠ k in (U : Filter ℕ), ∑ v, term k v = 0 := by
    refine (good2.and hc).mono (fun k hk => ?_)
    obtain ⟨⟨⟨hy, _⟩, ht⟩, h⟩ := hk
    have hDQ0 : DQ k ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hpq0 i))
    have e : ∑ v, c v * (x k v : ℚ) = GQ * DQ k * ∑ v, term k v := by
      rw [mul_sum]
      refine sum_congr rfl (fun v _ => ?_)
      rcases v with i | t
      · rw [hxl k hy i]
        simp only [hterm, Sum.elim_inl]
        ring
      · rw [hxr k t (hmem k hy _ _ (ht t.1).2.2).2.2.2.1]
        simp only [hterm, Sum.elim_inr]
        ring
    rw [e] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hGQ0 hDQ0)
  -- norms of the terms
  have hηnorm : ∀ (q : ℕ) [Fact q.Prime] k i,
      padicNorm q (α k i (n k i))
        ≤ 1 / (padicNorm q (p i : ℚ) ^ (n k i) * padicNorm q ((p i : ℚ) - 1)) := by
    intro q _ k i
    have h1 : 0 < padicNorm q (p i : ℚ) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (hpq0 i)))
    have h2 : 0 < padicNorm q ((p i : ℚ) - 1) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (hpq1 i)))
    rw [hr k i, padicNorm.div, padicNorm.mul, IsAbsoluteValue.abv_pow (padicNorm q)]
    exact div_le_div_of_nonneg_right (padicNorm.of_int _) (mul_pos (pow_pos h1 _) h2).le
  have hother : ∀ (q : ℕ) [Fact q.Prime] (i l : Fin s), q ∣ p i → l ≠ i →
      padicNorm q (p l : ℚ) = 1 := by
    intro q hq i l hqi hli
    refine (padicNorm.nat_eq_one_iff _).mpr (fun h => ?_)
    have := Nat.dvd_gcd h hqi
    rw [(hco l i hli).gcd_eq_one, Nat.dvd_one] at this
    exact hq.out.one_lt.ne' this
  -- no block takes part
  have hblock : ∀ t : {t // t ∈ B}, c (Sum.inr t) = 0 := by
    intro t0
    by_contra ht0
    set i := base t0.1 with hi
    set Bi : Finset {t // t ∈ B} :=
      univ.filter (fun t => base t.1 = i ∧ c (Sum.inr t) ≠ 0) with hBi
    have hBine : Bi.Nonempty := ⟨t0, mem_filter.mpr ⟨mem_univ _, hi.symm, ht0⟩⟩
    have hg : ∀ k, ∃ g ∈ Bi, ∀ u ∈ Bi, j k u.1 ≤ j k g.1 :=
      fun k => exists_max_image Bi (fun u => j k u.1) hBine
    choose g hgB hgmax using hg
    obtain ⟨t1, ht1, hg1⟩ := ev_const U g Bi (Eventually.of_forall hgB)
    obtain ⟨ht1b, ht1c⟩ := (mem_filter.mp ht1).2
    have hmax : ∀ᶠ k in (U : Filter ℕ), ∀ u ∈ Bi, j k u.1 ≤ j k t1.1 :=
      hg1.mono (fun k hk u hu => hk ▸ hgmax k u hu)
    have hgap : ∀ G0 : ℕ, ∀ᶠ k in (U : Filter ℕ), n k i + G0 ≤ j k t1.1 ∧
        ∀ u ∈ Bi, u ≠ t1 → j k u.1 + G0 ≤ j k t1.1 := by
      intro G0
      refine Eventually.and ?_ ?_
      · refine (good2.and (hwtop.eventually_ge_atTop ((G0 : ℝ) * log (p i)))).mono
          (fun k hk => ?_)
        obtain ⟨⟨⟨hy, _⟩, ht⟩, hwk⟩ := hk
        have hx := (ht t1.1).2.2
        rw [ht1b] at hx
        have h1 := (hmem k hy _ _ hx).2.2.2.2.1
        have h2 := (floor_pos_bounds (hp i) (basic k hy).2.1).1
        have h3 : ((n k i + G0 : ℕ) : ℝ) * log (p i) < (j k t1.1 : ℝ) * log (p i) := by
          push_cast
          rw [add_mul]
          change (n k i : ℝ) * log (p i) ≤ c0 k at h2
          linarith
        have h4' := lt_of_mul_lt_mul_right h3 (hL i).le
        exact le_of_lt (by exact_mod_cast h4')
      · have : ∀ u : {t // t ∈ B}, ∀ᶠ k in (U : Filter ℕ),
            u ∈ Bi → u ≠ t1 → j k u.1 + G0 ≤ j k t1.1 := by
          intro u
          by_cases hu : u ∈ Bi ∧ u ≠ t1
          · obtain ⟨huB, hne⟩ := hu
            have hub : base u.1 = i := (mem_filter.mp huB).2.1
            rcases int_dichotomy U (fun k => (j k u.1 : ℤ) - j k t1.1) with ⟨d, hd⟩ | hinf
            · exact absurd (Subtype.ext (uniq u.1 t1.1 u.2 t1.2
                ⟨hub.trans ht1b.symm, d, hd⟩)) hne
            · refine ((hinf G0).and hmax).mono (fun k hk _ _ => ?_)
              have h1 := hk.2 u huB
              have h2 := hk.1
              rw [abs_of_nonpos (by omega)] at h2
              omega
          · exact Eventually.of_forall (fun k h1 h2 => absurd ⟨h1, h2⟩ hu)
        exact (eventually_all.mpr this).mono (fun k hk u hu hne => hk u hu hne)
    obtain ⟨q, hq, hqi⟩ := Nat.exists_prime_and_dvd (show p i ≠ 1 by have := hp i; omega)
    have : Fact q.Prime := ⟨hq⟩
    set qn : ℚ := padicNorm q (p i : ℚ) with hqn
    have hqn0 : 0 < qn :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (hpq0 i)))
    have hqn1 : qn < 1 := (padicNorm.nat_lt_one_iff _).mpr hqi
    set ρ : ℚ := qn⁻¹ with hρ
    have hρ1 : 1 < ρ := (one_lt_inv₀ hqn0).mpr hqn1
    have hρ0 : 0 < ρ := lt_trans zero_lt_one hρ1
    set Kt : Fin s ⊕ {t // t ∈ B} → ℚ := Sum.elim
      (fun l => padicNorm q (c (Sum.inl l)) / padicNorm q ((p l : ℚ) - 1))
      (fun t => padicNorm q (c (Sum.inr t))) with hKt
    have hKt0 : ∀ v, 0 ≤ Kt v := by
      rintro (l | t)
      · exact div_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)
      · exact padicNorm.nonneg _
    set C : ℚ := ∑ v, Kt v with hC
    have hCv : ∀ v, Kt v ≤ C := fun v => single_le_sum (fun v _ => hKt0 v) (mem_univ v)
    have hct : 0 < padicNorm q (c (Sum.inr t1)) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero ht1c))
    obtain ⟨G0, hG0⟩ := pow_unbounded_of_one_lt (C / padicNorm q (c (Sum.inr t1))) hρ1
    rw [div_lt_iff₀ hct, mul_comm] at hG0
    obtain ⟨k, hk⟩ := (hsum.and (good2.and (hgap G0))).exists
    obtain ⟨hs0', ⟨⟨hy, _⟩, ht⟩, hgn, hgu⟩ := hk
    set E : ℕ := j k t1.1 - G0 with hEdef
    have hEj : E + G0 = j k t1.1 := Nat.sub_add_cancel (by omega)
    have hρE : (1 : ℚ) ≤ ρ ^ E := one_le_pow₀ hρ1.le
    have hnormpow : ∀ m : ℕ, (qn ^ m)⁻¹ = ρ ^ m := fun m => (inv_pow qn m).symm
    have hbound : ∀ v, v ≠ Sum.inr t1 → padicNorm q (term k v) ≤ Kt v * ρ ^ E := by
      rintro (l | u) hv
      · have h1 := hηnorm q k l
        have h2 : (padicNorm q (p l : ℚ) ^ (n k l))⁻¹ ≤ ρ ^ E := by
          by_cases hl : l = i
          · rw [hl, ← hqn, hnormpow]
            exact pow_le_pow_right₀ hρ1.le (by omega)
          · rw [hother q i l hqi hl, one_pow, inv_one]
            exact hρE
        simp only [hterm, hKt, Sum.elim_inl]
        rw [padicNorm.mul, div_mul_eq_mul_div, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (le_trans h1 ?_) (padicNorm.nonneg _)
        rw [one_div, mul_inv, div_eq_mul_inv (ρ ^ E)]
        exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (padicNorm.nonneg _))
      · have hu1 : u ≠ t1 := fun h => hv (by rw [h])
        simp only [hterm, hKt, Sum.elim_inr]
        by_cases hcu : c (Sum.inr u) = 0
        · rw [hcu, zero_div, padicNorm.zero, zero_mul]
        rw [padicNorm.div, IsAbsoluteValue.abv_pow (padicNorm q), div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
        by_cases hub : base u.1 = i
        · have huB : u ∈ Bi := mem_filter.mpr ⟨mem_univ _, hub, hcu⟩
          rw [hub, ← hqn, hnormpow]
          have := hgu u huB hu1
          exact pow_le_pow_right₀ hρ1.le (by omega)
        · rw [hother q i _ hqi hub, one_pow, inv_one]
          exact hρE
    have hmainnorm : padicNorm q (term k (Sum.inr t1))
        = padicNorm q (c (Sum.inr t1)) * ρ ^ G0 * ρ ^ E := by
      simp only [hterm, Sum.elim_inr]
      rw [padicNorm.div, IsAbsoluteValue.abv_pow (padicNorm q), ht1b, ← hqn, div_eq_mul_inv,
        hnormpow, ← hEj, pow_add]
      ring
    have hsplit' : term k (Sum.inr t1) = -∑ v ∈ univ.erase (Sum.inr t1), term k v := by
      have h := add_sum_erase univ (term k) (mem_univ (Sum.inr t1 : Fin s ⊕ {t // t ∈ B}))
      rw [hs0'] at h
      exact eq_neg_of_add_eq_zero_left h
    have hpos : 0 < padicNorm q (c (Sum.inr t1)) * ρ ^ G0 * ρ ^ E :=
      mul_pos (mul_pos hct (pow_pos hρ0 _)) (pow_pos hρ0 _)
    have hlt : padicNorm q (∑ v ∈ univ.erase (Sum.inr t1), term k v)
        < padicNorm q (c (Sum.inr t1)) * ρ ^ G0 * ρ ^ E := by
      refine padicNorm.sum_lt' (fun v hv => ?_) hpos
      refine lt_of_le_of_lt (hbound v (mem_erase.mp hv).1) ?_
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt (hCv v) hG0) (pow_pos hρ0 _)
    rw [← padicNorm.neg, ← hsplit', hmainnorm] at hlt
    exact lt_irrefl _ hlt
  -- conclusion
  obtain ⟨i0, hi0⟩ : ∃ i0, c (Sum.inl i0) ≠ 0 := by
    by_contra h
    refine hc_ne (funext (fun v => ?_))
    rcases v with i | t
    · by_contra hi
      exact h ⟨i, hi⟩
    · exact hblock t
  have hsum' : ∀ᶠ k in (U : Filter ℕ), ∑ i, c (Sum.inl i) * α k i (n k i) = 0 := by
    refine hsum.mono (fun k hk => ?_)
    rw [Fintype.sum_sum_type] at hk
    have h0' : ∑ t : {t // t ∈ B}, term k (Sum.inr t) = 0 :=
      sum_eq_zero (fun t _ => by simp only [hterm, Sum.elim_inr, hblock t, zero_div])
    rw [h0', add_zero] at hk
    exact hk
  have hq_bound : ∀ q ∈ (p i0).primeFactors, ∃ kq : ℕ, ∀ᶠ k in (U : Filter ℕ),
      padicNorm q (α k i0 (n k i0)) ≤ (q : ℚ) ^ kq := by
    intro q hqm
    have hq := Nat.prime_of_mem_primeFactors hqm
    have hqi := Nat.dvd_of_mem_primeFactors hqm
    have : Fact q.Prime := ⟨hq⟩
    set C : ℚ := ∑ l, padicNorm q (c (Sum.inl l)) / padicNorm q ((p l : ℚ) - 1) with hC
    have hC0 : 0 ≤ C := sum_nonneg (fun l _ => div_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _))
    have hct : 0 < padicNorm q (c (Sum.inl i0)) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hi0))
    have hq1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
    obtain ⟨kq, hkq⟩ := pow_unbounded_of_one_lt (C / padicNorm q (c (Sum.inl i0))) hq1
    rw [div_lt_iff₀ hct, mul_comm] at hkq
    refine ⟨kq, hsum'.mono (fun k hk => ?_)⟩
    have hsp := add_sum_erase univ (fun l => c (Sum.inl l) * α k l (n k l)) (mem_univ i0)
    rw [hk] at hsp
    have e := eq_neg_of_add_eq_zero_left hsp
    have hle : padicNorm q (∑ l ∈ univ.erase i0, c (Sum.inl l) * α k l (n k l)) ≤ C := by
      refine padicNorm.sum_le' (fun l hl => ?_) hC0
      have hli : l ≠ i0 := (mem_erase.mp hl).1
      have h1 := hηnorm q k l
      rw [hother q i0 l hqi hli, one_pow, one_mul] at h1
      rw [padicNorm.mul]
      refine le_trans (mul_le_mul_of_nonneg_left h1 (padicNorm.nonneg _)) ?_
      rw [mul_one_div]
      exact single_le_sum (f := fun l => padicNorm q (c (Sum.inl l)) / padicNorm q ((p l : ℚ) - 1))
        (fun l _ => div_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)) (mem_univ l)
    rw [← padicNorm.neg, ← e, padicNorm.mul] at hle
    exact le_of_mul_le_mul_left (le_trans hle hkq.le) hct
  have hkq : ∀ q, ∃ kq : ℕ, q ∈ (p i0).primeFactors → ∀ᶠ k in (U : Filter ℕ),
      padicNorm q (α k i0 (n k i0)) ≤ (q : ℚ) ^ kq := by
    intro q
    by_cases h : q ∈ (p i0).primeFactors
    · obtain ⟨kq, hk⟩ := hq_bound q h
      exact ⟨kq, fun _ => hk⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose kq hkq using hkq
  set Q : ℕ := ∏ q ∈ (p i0).primeFactors, q ^ (kq q) with hQ
  set M : ℕ := (p i0 - 1) * Q with hM
  have hQ0 : 0 < Q := prod_pos (fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)
  have hM0 : 0 < M := Nat.mul_pos (by have := hp i0; omega) hQ0
  refine ⟨c0, w, hwtop, ?_, i0, M, hM0, ?_⟩
  · exact hYpos.mono (fun k hk => ⟨(hc0 k hk).1, (basic k hk).1, (hc0 k hk).2.2⟩)
  have hall : ∀ᶠ k in (U : Filter ℕ), ∀ q ∈ (p i0).primeFactors,
      padicNorm q (α k i0 (n k i0)) ≤ (q : ℚ) ^ (kq q) :=
    (eventually_all_finset _).mpr (fun q hq => hkq q hq)
  refine hall.mono (fun k hk => ?_)
  show ∃ z : ℤ, α k i0 (n k i0) = z / M
  have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hint : ((M : ℚ) * α k i0 (n k i0)).den = 1 := by
    refine den_one_of_padic (fun l hl => ?_)
    have : Fact l.Prime := ⟨hl⟩
    by_cases hlp : l ∣ p i0
    · have hlm : l ∈ (p i0).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hl, hlp, by have := hp i0; omega⟩
      obtain ⟨c', hc'⟩ : l ^ (kq l) ∣ M := by
        rw [hM, hQ]
        exact (dvd_prod_of_mem (fun q => q ^ (kq q)) hlm).mul_left _
      have h1 : padicNorm l (M : ℚ) ≤ ((l : ℚ)⁻¹) ^ (kq l) := by
        rw [hc']
        push_cast
        rw [padicNorm.mul, IsAbsoluteValue.abv_pow (padicNorm l),
          padicNorm.padicNorm_p_of_prime]
        exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
          (padicNorm.of_nat _)
      rw [padicNorm.mul]
      refine le_trans (mul_le_mul h1 (hk l hlm) (padicNorm.nonneg _)
        (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)) (le_of_eq ?_)
      have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
      rw [← mul_pow, inv_mul_cancel₀ hl0, one_pow]
    · have e : (M : ℚ) * α k i0 (n k i0) = (Q : ℚ) * r k i0 / (p i0 : ℚ) ^ (n k i0) := by
        rw [hr k i0, hM]
        push_cast [Nat.cast_sub (show 1 ≤ p i0 by have := hp i0; omega)]
        have h1 := hpq0 i0
        have h2 := hpq1 i0
        field_simp
      have h1 : padicNorm l (p i0 : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).mpr hlp
      rw [e, padicNorm.div, IsAbsoluteValue.abv_pow (padicNorm l), h1, one_pow, div_one,
        padicNorm.mul]
      exact le_trans (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)) (padicNorm.of_int _)
  refine ⟨((M : ℚ) * α k i0 (n k i0)).num, ?_⟩
  rw [Rat.coe_int_num_of_den_eq_one hint, mul_div_cancel_left₀ _ hMQ]

/-! ## More than `K` marks -/

/-- **More than `K` marks in `(Y, RY]`** for several pairwise coprime bases and `R > s/(s-1)`. -/
theorem many_marks {s : ℕ} (p : Fin s → ℕ) (hs : 2 ≤ s) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hE : SubspaceThm (baseS p))
    {ξ : ℝ} (hξ : Irrational ξ) (α : Fin s → ℕ → ℚ) (hα : ∀ i, Approx (p i) ξ (α i))
    {R : ℝ} (hR : (s : ℝ) / ((s : ℝ) - 1) < R) (K : ℕ) :
    ∃ Y1 : ℝ, ∀ Y, Y1 ≤ Y → K + 1 ≤ ∑ i, (marksIn (p i) (α i) Y (R * Y)).card := by
  by_contra h
  have hk : ∀ k : ℕ, ∃ Y : ℝ, (k : ℝ) ≤ Y ∧ ∑ i, (marksIn (p i) (α i) Y (R * Y)).card ≤ K := by
    intro k
    by_contra hc
    refine h ⟨k, fun Y hY => ?_⟩
    by_contra h2
    exact hc ⟨Y, hY, by omega⟩
  choose Y hY1 hY2 using hk
  have hY : Tendsto Y atTop atTop := tendsto_atTop_mono hY1 tendsto_natCast_atTop_atTop
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hR' : (s : ℝ) * 1 < ((s : ℝ) - 1) * R := by
    rw [div_lt_iff₀ (by linarith)] at hR
    linarith
  have hξ0 : 0 < |ξ| := abs_pos.mpr (fun h => hξ ⟨0, by simp [h]⟩)
  obtain ⟨c0, w, _, h1, i0, M, hM, h2⟩ := core p hs hp hco hE le_rfl hR' K Y hY (fun _ => ξ) hξ0
    (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => α) (fun _ => hα) hY2
  set U : Ultrafilter ℕ := hyperfilter ℕ with hU
  have hUat : (U : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hirr : Irrational (ξ * M) := hξ.mul_natCast hM.ne'
  have hd : 0 < |ξ * M - round (ξ * M)| := abs_pos.mpr (sub_ne_zero.mpr (hirr.ne_int _))
  have hexp : Tendsto (fun k => (M : ℝ) * (p i0 * exp (-(Y k)))) (U : Filter ℕ) (𝓝 0) := by
    have := ((tendsto_exp_neg_atTop_nhds_zero.comp (hY.mono_left hUat)).const_mul
      (p i0 : ℝ)).const_mul (M : ℝ)
    rwa [mul_zero, mul_zero] at this
  have hpos : ∀ᶠ k in (U : Filter ℕ), 0 ≤ Y k :=
    ((hY.eventually_ge_atTop 0).filter_mono hUat)
  obtain ⟨k, hk⟩ := ((h1.and h2).and (hpos.and (hexp.eventually_lt_const hd))).exists
  obtain ⟨⟨⟨hc, _, _⟩, z, hz⟩, hy, hsm⟩ := hk
  rw [one_mul] at hc
  have hc00 : 0 ≤ c0 k := le_trans hy hc
  have h3 := close_at (hp i0) (hα i0) hc00
  rw [hz] at h3
  have h4 : |ξ - ((z : ℚ) / M : ℚ)| ≤ p i0 * exp (-(Y k)) :=
    le_trans h3 (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hc)) (Nat.cast_nonneg _))
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h5 : |ξ * M - z| ≤ (M : ℝ) * (p i0 * exp (-(Y k))) := by
    have e : ξ * M - z = M * (ξ - ((z : ℚ) / M : ℚ)) := by
      push_cast
      field_simp
    rw [e, abs_mul, abs_of_pos hM']
    exact mul_le_mul_of_nonneg_left h4 hM'.le
  exact absurd (lt_of_le_of_lt (le_trans (round_le (ξ * M) z) h5) hsm) (lt_irrefl _)

/-! ## The uniform form -/

set_option maxHeartbeats 1000000 in
/-- The uniform form for any family of approximations with denominators `p^n g` whose marks do not
change under integer translations. -/
theorem uniform_gen {s : ℕ} (p : Fin s → ℕ) (hs : 2 ≤ s) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hE : SubspaceThm (baseS p))
    (g : Fin s → ℕ) (hg : ∀ i, 0 < g i) (A : Fin s → ℝ → ℕ → ℚ)
    (hA : ∀ i ξ, Approx (p i) ξ (A i ξ))
    (hden : ∀ i ξ n, ∃ r : ℤ, A i ξ n = r / ((p i : ℚ) ^ n * (g i : ℚ)))
    (hshift : ∀ i ξ (m : ℤ) (a b : ℝ),
      marksIn (p i) (A i (ξ + m)) a b = marksIn (p i) (A i ξ) a b)
    {R β : ℝ} (hβ : 1 < β) (hβR : β < ((s : ℝ) - 1) * R / s) (K : ℕ) :
    ∃ Y0 : ℝ, ∀ ξ Y : ℝ, Y0 ≤ Y →
      ∑ i, (marksIn (p i) (A i ξ) Y (R * Y)).card ≤ K →
      ∃ z : ℤ, |ξ - z / ∏ i, (g i : ℝ)| ≤ (univ.sup p : ℕ) * exp (-(β * Y)) := by
  by_contra h
  have hk : ∀ k : ℕ, ∃ ξ Y : ℝ, (k : ℝ) ≤ Y ∧
      ∑ i, (marksIn (p i) (A i ξ) Y (R * Y)).card ≤ K ∧
      ∀ z : ℤ, ¬ |ξ - z / ∏ i, (g i : ℝ)| ≤ (univ.sup p : ℕ) * exp (-(β * Y)) := by
    intro k
    by_contra hc
    refine h ⟨k, fun ξ Y hY hm => ?_⟩
    by_contra h2
    exact hc ⟨ξ, Y, hY, hm, fun z hz => h2 ⟨z, hz⟩⟩
  choose ξ0 Y hY1 hfew hfar using hk
  have hY : Tendsto Y atTop atTop := tendsto_atTop_mono hY1 tendsto_natCast_atTop_atTop
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hR' : (s : ℝ) * β < ((s : ℝ) - 1) * R := by
    rw [lt_div_iff₀ (by linarith)] at hβR
    linarith
  set m : ℕ → ℤ := fun k => 1 - ⌊ξ0 k⌋ with hm
  set ξ : ℕ → ℝ := fun k => ξ0 k + m k with hξdef
  have hξ12 : ∀ k, 1 ≤ ξ k ∧ ξ k < 2 := by
    intro k
    have h1 := Int.floor_le (ξ0 k)
    have h2 := Int.lt_floor_add_one (ξ0 k)
    simp only [hξdef, hm]
    push_cast
    constructor <;> linarith
  have hξabs : ∀ k, 1 ≤ |ξ k| ∧ |ξ k| ≤ 2 := by
    intro k
    rw [abs_of_nonneg (le_trans zero_le_one (hξ12 k).1)]
    exact ⟨(hξ12 k).1, (hξ12 k).2.le⟩
  have hfew' : ∀ k, ∑ i, (marksIn (p i) (A i (ξ k)) (Y k) (R * Y k)).card ≤ K := by
    intro k
    simp only [hξdef, hshift]
    exact hfew k
  obtain ⟨c0, w, hwtop, h1, i0, M, hM, h2⟩ := core p hs hp hco hE hβ.le hR' K Y hY ξ one_pos hξabs
    (fun k i => A i (ξ k)) (fun k i => hA i (ξ k)) hfew'
  set U : Ultrafilter ℕ := hyperfilter ℕ with hU
  have hUat : (U : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hpos : ∀ᶠ k in (U : Filter ℕ), 0 ≤ Y k := (hY.eventually_ge_atTop 0).filter_mono hUat
  have hpr : ∀ i, (2 : ℝ) ≤ p i := fun i => by exact_mod_cast hp i
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have good : ∀ᶠ k in (U : Filter ℕ), 0 ≤ c0 k ∧ β * Y k ≤ c0 k ∧ 0 ≤ w k ∧
      ∀ i, |ξ k - (A i (ξ k) ⌊c0 k / log (p i)⌋₊ : ℝ)| < p i * exp (-(c0 k + w k)) := by
    refine (h1.and hpos).mono (fun k hk => ?_)
    obtain ⟨⟨hc, hw, hfree⟩, hy⟩ := hk
    have hc00 : 0 ≤ c0 k := le_trans (mul_nonneg (by linarith) hy) hc
    refine ⟨hc00, hc, hw, fun i => ?_⟩
    exact free_close (hp i) (hA i (ξ k)) hc00 (show c0 k ≤ c0 k + w k by linarith)
      (fun q q1 q2 q3 => hfree i q q1 q2 q3)
  set η : ℕ → Fin s → ℚ := fun k i => A i (ξ k) ⌊c0 k / log (p i)⌋₊ with hη
  have hηb : ∀ k i, |(η k i : ℝ)| ≤ 3 := by
    intro k i
    have h := (hA i (ξ k)).close ⌊c0 k / log (p i)⌋₊
    have h1' : (1 : ℝ) / (p i : ℝ) ^ ⌊c0 k / log (p i)⌋₊ ≤ 1 := by
      have : (1 : ℝ) ≤ (p i : ℝ) ^ ⌊c0 k / log (p i)⌋₊ := one_le_pow₀ (by linarith [hpr i])
      rw [div_le_one (by linarith)]; exact this
    have h3 := abs_sub_abs_le_abs_sub (η k i : ℝ) (ξ k)
    rw [abs_sub_comm] at h3
    have h4 := le_trans h h1'
    change |ξ k - (η k i : ℝ)| ≤ 1 at h4
    linarith [(hξabs k).2]
  choose zz hzz using fun k => (show ∃ z : ℤ, (∃ z' : ℤ, η k i0 = z' / M) → η k i0 = z / M by
    by_cases h : ∃ z' : ℤ, η k i0 = z' / M
    · obtain ⟨z', hz'⟩ := h
      exact ⟨z', fun _ => hz'⟩
    · exact ⟨0, fun h' => absurd h' h⟩)
  have h2' : ∀ᶠ k in (U : Filter ℕ), η k i0 = zz k / M := h2.mono (fun k hk => hzz k hk)
  have hzfin : ∀ᶠ k in (U : Filter ℕ), zz k ∈ Finset.Icc (-(3 * (M : ℤ))) (3 * M) := by
    refine h2'.mono (fun k hk => ?_)
    have h := hηb k i0
    rw [hk] at h
    push_cast at h
    rw [abs_div, abs_of_pos hM', div_le_iff₀ hM'] at h
    rw [Finset.mem_Icc]
    exact abs_le.mp (by exact_mod_cast h)
  obtain ⟨z0, _, hz0⟩ := ev_const U zz _ hzfin
  set r : ℚ := z0 / M with hrdef
  have hηr : ∀ᶠ k in (U : Filter ℕ), η k i0 = r :=
    (h2'.and hz0).mono (fun k hk => by rw [hk.1, hk.2])
  have hall : ∀ᶠ k in (U : Filter ℕ), ∀ i, η k i = r := by
    refine eventually_all.mpr (fun i => ?_)
    set C : ℝ := (g i : ℝ) * r.den * ((p i : ℝ) + p i0) with hC
    have hexp : Tendsto (fun k => C * exp (-(w k))) (U : Filter ℕ) (𝓝 0) := by
      have := (tendsto_exp_neg_atTop_nhds_zero.comp hwtop).const_mul C
      rwa [mul_zero] at this
    refine (good.and (hηr.and (hexp.eventually_lt_const zero_lt_one))).mono (fun k hk => ?_)
    obtain ⟨⟨c00, _, _, hcl⟩, hr0, hsm⟩ := hk
    by_contra hne
    set n := ⌊c0 k / log (p i)⌋₊ with hn
    obtain ⟨ri, hri⟩ := hden i (ξ k) n
    change η k i = _ at hri
    have hg' : (0 : ℝ) < g i := by exact_mod_cast hg i
    have hd' : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hpn : (0 : ℝ) < (p i : ℝ) ^ n := pow_pos (by linarith [hpr i]) _
    set v : ℤ := ri * r.den - r.num * ((p i : ℤ) ^ n * g i) with hv
    have hpq : (p i : ℚ) ^ n * (g i : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by have := hp i; omega : p i ≠ 0)))
        (by exact_mod_cast (hg i).ne')
    have hdq : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hvq : (η k i - r) * ((p i : ℚ) ^ n * g i * r.den) = v := by
      have e1 : η k i * ((p i : ℚ) ^ n * g i) = ri := by
        rw [hri, div_mul_cancel₀ _ hpq]
      have e2 : r * (r.den : ℚ) = r.num := Rat.mul_den_eq_num r
      rw [hv]
      push_cast
      linear_combination (r.den : ℚ) * e1 - ((p i : ℚ) ^ n * g i) * e2
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, Int.cast_zero] at hvq
      rcases mul_eq_zero.mp hvq with h' | h'
      · exact hne (sub_eq_zero.mp h')
      · exact mul_ne_zero hpq hdq h'
    have hlow : 1 ≤ |(η k i : ℝ) - r| * ((p i : ℝ) ^ n * g i * r.den) := by
      have h := congrArg (fun q : ℚ => (q : ℝ)) hvq
      simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast,
        Rat.cast_intCast] at h
      have hv1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hv0
      rw [← h, abs_mul, abs_of_pos (mul_pos (mul_pos hpn hg') hd')] at hv1
      exact hv1
    have hup : |(η k i : ℝ) - r| ≤ ((p i : ℝ) + p i0) * exp (-(c0 k + w k)) := by
      have a1 := hcl i
      have a2 := hcl i0
      change |ξ k - (η k i : ℝ)| < _ at a1
      change |ξ k - (η k i0 : ℝ)| < _ at a2
      rw [hr0] at a2
      rw [abs_sub_comm] at a1
      have a3 := abs_sub_le (η k i : ℝ) (ξ k) (r : ℝ)
      nlinarith
    have hpe : (p i : ℝ) ^ n ≤ exp (c0 k) := (floor_pos_bounds (hp i) c00).2.2
    have hfin : 1 ≤ C * exp (-(w k)) := by
      refine le_trans hlow ?_
      have h3 : |(η k i : ℝ) - r| * ((p i : ℝ) ^ n * g i * r.den)
          ≤ (((p i : ℝ) + p i0) * exp (-(c0 k + w k))) * (exp (c0 k) * g i * r.den) :=
        mul_le_mul hup
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpe hg'.le) hd'.le)
          (mul_pos (mul_pos hpn hg') hd').le
          (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (exp_pos _).le)
      refine le_trans h3 (le_of_eq ?_)
      have e : exp (-(w k)) = exp (-(c0 k + w k)) * exp (c0 k) := by
        rw [← exp_add]; ring_nf
      rw [hC, e]
      ring
    linarith
  obtain ⟨k, hk⟩ := (good.and (hηr.and hall)).exists
  obtain ⟨⟨_, hc, hw, hcl⟩, hr0, hrall⟩ := hk
  set G : ℕ := ∏ i, g i with hG
  have hmul : ∀ i, ∃ u : ℤ, (r * G) * (((p i) ^ ⌊c0 k / log (p i)⌋₊ : ℕ) : ℚ) = u := by
    intro i
    obtain ⟨ri, hri⟩ := hden i (ξ k) ⌊c0 k / log (p i)⌋₊
    change η k i = _ at hri
    rw [hrall i] at hri
    have hpq : (p i : ℚ) ^ ⌊c0 k / log (p i)⌋₊ * (g i : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by have := hp i; omega : p i ≠ 0)))
        (by exact_mod_cast (hg i).ne')
    have e1 : r * ((p i : ℚ) ^ ⌊c0 k / log (p i)⌋₊ * (g i : ℚ)) = ri := by
      rw [hri, div_mul_cancel₀ _ hpq]
    have eG : (G : ℚ) = (∏ l ∈ univ.erase i, (g l : ℚ)) * (g i : ℚ) := by
      rw [hG]; push_cast; exact (prod_erase_mul univ _ (mem_univ i)).symm
    refine ⟨ri * ∏ l ∈ univ.erase i, (g l : ℤ), ?_⟩
    rw [eG]
    push_cast
    linear_combination (∏ l ∈ univ.erase i, (g l : ℚ)) * e1
  set z1 : Fin s := ⟨0, by omega⟩ with hz1
  set z2 : Fin s := ⟨1, by omega⟩ with hz2
  have h12 : z1 ≠ z2 := by
    intro h
    have := congrArg Fin.val h
    simp [hz1, hz2] at this
  obtain ⟨u1, hu1⟩ := hmul z1
  obtain ⟨u2, hu2⟩ := hmul z2
  obtain ⟨zf, hzf⟩ := int_of_coprime
    (pow_ne_zero _ (by have := hp z1; omega)) (pow_ne_zero _ (by have := hp z2; omega))
    (Nat.Coprime.pow _ _ (hco _ _ h12)) hu1 hu2
  have hG0 : (0 : ℝ) < ∏ i, (g i : ℝ) :=
    prod_pos (fun i _ => by exact_mod_cast hg i)
  have hrz : (r : ℝ) = (zf : ℝ) / ∏ i, (g i : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hzf
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    rw [eq_div_iff hG0.ne', ← h, hG]
    push_cast
    rfl
  have hclose : |ξ k - (zf : ℝ) / ∏ i, (g i : ℝ)| ≤ (univ.sup p : ℕ) * exp (-(β * Y k)) := by
    have a := hcl i0
    change |ξ k - (η k i0 : ℝ)| < _ at a
    rw [hr0, hrz] at a
    refine le_trans a.le (mul_le_mul ?_ (exp_le_exp.mpr (by linarith)) (exp_pos _).le
      (Nat.cast_nonneg _))
    exact_mod_cast le_sup (f := p) (mem_univ i0)
  refine hfar k (zf - m k * G) ?_
  have e : ξ0 k - ((zf - m k * G : ℤ) : ℝ) / ∏ i, (g i : ℝ)
      = ξ k - (zf : ℝ) / ∏ i, (g i : ℝ) := by
    have eG : ((G : ℕ) : ℝ) = ∏ i, (g i : ℝ) := by rw [hG]; push_cast; rfl
    simp only [hξdef]
    push_cast
    rw [← eG]
    have : ((G : ℕ) : ℝ) ≠ 0 := by rw [eG]; exact hG0.ne'
    field_simp
    ring
  rw [e]
  exact hclose

/-! ## Digits -/

/-- The places `k` of the base `l` with a digit change and position in `(a, b]`. -/
noncomputable def changesIn (l : ℕ) (ξ a b : ℝ) : Finset ℕ :=
  (Icc 1 ⌊b / log l⌋₊).filter (fun k => digit l ξ k ≠ digit l ξ (k + 1) ∧ a < (k : ℝ) * log l)

/-- The places `k` of the base `l` with a non-zero digit and position in `(a, b]`. -/
noncomputable def nonzeroIn (l : ℕ) (ξ a b : ℝ) : Finset ℕ :=
  (Icc 1 ⌊b / log l⌋₊).filter (fun k => digit l ξ k ≠ 0 ∧ a < (k : ℝ) * log l)

lemma marksIn_DC {l : ℕ} (hl : 2 ≤ l) (ξ a b : ℝ) :
    marksIn l (alphaDC l ξ) a b = changesIn l ξ a b := by
  unfold marksIn marks changesIn
  rw [filter_filter]
  refine filter_congr (fun j hj => and_congr_left (fun _ => ?_))
  rw [mem_Icc] at hj
  have h := alphaDC_sub hl ξ hj.1
  have hden : (((l : ℚ) - 1) * (l : ℚ) ^ j) ≠ 0 := by
    have a : (2 : ℚ) ≤ l := by exact_mod_cast hl
    have b : (0 : ℚ) < (l : ℚ) - 1 := by linarith
    have c : (0 : ℚ) < l := by linarith
    exact (by positivity : (0 : ℚ) < _).ne'
  rw [ne_eq, ne_eq, ← sub_eq_zero, h, div_eq_zero_iff, or_iff_left hden, Int.cast_eq_zero,
    sub_eq_zero, eq_comm]

lemma marksIn_NZ {l : ℕ} (hl : 2 ≤ l) (ξ a b : ℝ) :
    marksIn l (alphaNZ l ξ) a b = nonzeroIn l ξ a b := by
  unfold marksIn marks nonzeroIn
  rw [filter_filter]
  refine filter_congr (fun j hj => and_congr_left (fun _ => ?_))
  rw [mem_Icc] at hj
  have h := alphaNZ_sub hl ξ hj.1
  have hden : ((l : ℚ) ^ j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : l ≠ 0))
  rw [ne_eq, ne_eq, ← sub_eq_zero, h, div_eq_zero_iff, or_iff_left hden, Int.cast_eq_zero]

lemma digit_shift (l : ℕ) (ξ : ℝ) (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    digit l (ξ + m) k = digit l ξ k := by
  have key : ∀ j : ℕ, ⌊(ξ + m) * (l : ℝ) ^ j⌋ = ⌊ξ * (l : ℝ) ^ j⌋ + m * (l : ℤ) ^ j := by
    intro j
    have e : (ξ + m) * (l : ℝ) ^ j = ξ * (l : ℝ) ^ j + ((m * (l : ℤ) ^ j : ℤ) : ℝ) := by
      push_cast; ring
    rw [e, Int.floor_add_intCast]
  have hp : (l : ℤ) ^ k = (l : ℤ) * (l : ℤ) ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold digit
  rw [key, key, hp]
  ring

lemma changesIn_shift (l : ℕ) (ξ a b : ℝ) (m : ℤ) :
    changesIn l (ξ + m) a b = changesIn l ξ a b := by
  unfold changesIn
  refine filter_congr (fun k hk => ?_)
  rw [mem_Icc] at hk
  rw [digit_shift l ξ m hk.1, digit_shift l ξ m (show 1 ≤ k + 1 by omega)]

lemma nonzeroIn_shift (l : ℕ) (ξ a b : ℝ) (m : ℤ) :
    nonzeroIn l (ξ + m) a b = nonzeroIn l ξ a b := by
  unfold nonzeroIn
  refine filter_congr (fun k hk => ?_)
  rw [mem_Icc] at hk
  rw [digit_shift l ξ m hk.1]

/-- **More than `K` digit changes, and more than `K` non-zero digits**, in `(Y, RY]`. -/
theorem many_digits {s : ℕ} (p : Fin s → ℕ) (hs : 2 ≤ s) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hE : SubspaceThm (baseS p))
    {ξ : ℝ} (hξ : Irrational ξ) {R : ℝ} (hR : (s : ℝ) / ((s : ℝ) - 1) < R) (K : ℕ) :
    ∃ Y1 : ℝ, ∀ Y, Y1 ≤ Y →
      K + 1 ≤ ∑ i, (changesIn (p i) ξ Y (R * Y)).card ∧
      K + 1 ≤ ∑ i, (nonzeroIn (p i) ξ Y (R * Y)).card := by
  obtain ⟨Y1, h1⟩ := many_marks p hs hp hco hE hξ (fun i => alphaDC (p i) ξ)
    (fun i => approxDC (hp i) ξ) hR K
  obtain ⟨Y2, h2⟩ := many_marks p hs hp hco hE hξ (fun i => alphaNZ (p i) ξ)
    (fun i => approxNZ (hp i) ξ) hR K
  refine ⟨max Y1 Y2, fun Y hY => ⟨?_, ?_⟩⟩
  · have h := h1 Y (le_trans (le_max_left _ _) hY)
    simp only [marksIn_DC (hp _)] at h
    exact h
  · have h := h2 Y (le_trans (le_max_right _ _) hY)
    simp only [marksIn_NZ (hp _)] at h
    exact h

/-- **The uniform form** for every real number. -/
theorem uniform_digits {s : ℕ} (p : Fin s → ℕ) (hs : 2 ≤ s) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hE : SubspaceThm (baseS p))
    {R β : ℝ} (hβ : 1 < β) (hβR : β < ((s : ℝ) - 1) * R / s) (K : ℕ) :
    ∃ Y0 : ℝ, ∀ ξ Y : ℝ, Y0 ≤ Y →
      (∑ i, (changesIn (p i) ξ Y (R * Y)).card ≤ K →
        ∃ z : ℤ, |ξ - z / ∏ i, ((p i : ℝ) - 1)| ≤ (univ.sup p : ℕ) * exp (-(β * Y))) ∧
      (∑ i, (nonzeroIn (p i) ξ Y (R * Y)).card ≤ K →
        ∃ z : ℤ, |ξ - z| ≤ (univ.sup p : ℕ) * exp (-(β * Y))) := by
  have hcast : ∀ i, (((p i - 1 : ℕ)) : ℝ) = (p i : ℝ) - 1 := fun i => by
    rw [Nat.cast_sub (by have := hp i; omega : 1 ≤ p i), Nat.cast_one]
  obtain ⟨Y1, h1⟩ := uniform_gen p hs hp hco hE (fun i => p i - 1)
    (fun i => by have := hp i; omega) (fun i ξ => alphaDC (p i) ξ)
    (fun i ξ => approxDC (hp i) ξ)
    (fun i ξ n => by
      obtain ⟨r, hr⟩ := (approxDC (hp i) ξ).num n
      refine ⟨r, ?_⟩
      rw [hr, Nat.cast_sub (by have := hp i; omega : 1 ≤ p i), Nat.cast_one])
    (fun i ξ m a b => by
      rw [marksIn_DC (hp i), marksIn_DC (hp i), changesIn_shift]) hβ hβR K
  obtain ⟨Y2, h2⟩ := uniform_gen p hs hp hco hE (fun _ => 1) (fun _ => one_pos)
    (fun i ξ => alphaNZ (p i) ξ) (fun i ξ => approxNZ (hp i) ξ)
    (fun i ξ n => ⟨⌊ξ * (p i : ℝ) ^ n⌋, by rw [Nat.cast_one, mul_one]; rfl⟩)
    (fun i ξ m a b => by
      rw [marksIn_NZ (hp i), marksIn_NZ (hp i), nonzeroIn_shift]) hβ hβR K
  refine ⟨max Y1 Y2, fun ξ Y hY => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨z, hz⟩ := h1 ξ Y (le_trans (le_max_left _ _) hY)
      (by simp only [marksIn_DC (hp _)]; exact h)
    simp only [hcast] at hz
    exact ⟨z, hz⟩
  · obtain ⟨z, hz⟩ := h2 ξ Y (le_trans (le_max_right _ _) hY)
      (by simp only [marksIn_NZ (hp _)]; exact h)
    simp only [Nat.cast_one, prod_const_one, div_one] at hz
    exact ⟨z, hz⟩

end TwoPrimesMarks
