import LeanCheck.ThreePrimesThirdPrimeM35

/-!
# ThreePrimesConsequencesM38: consequences of diagonal density

The statements of the section "Consequences for three bases" of the article.  Diagonal density
(`DiagDense`) is an explicit hypothesis; for three pairwise coprime bases it is supplied at the end
from `ThreePrimesMainM28.diagonal_density` and its three classical hypotheses.

* `uniform_avoidance`: a ball element not divisible by `r`, bounded independently of `r`, for every
  `r` having a prime factor coprime to the bases.
* `pair_uniform`: the same for two prime bases, from density with two auxiliary primes.
* `sup_formula`: the numbers `M` which bound the least such element for all these `r` are exactly
  those which bound the least ball element `u` and the finitely many prime divisors of `u`.
* `residues`: prescribed residues modulo powers of the bases.
* `split`: targets `1` on a block and `0` on the rest.
* `forced_dvd`, `valuations_iff`, `common_divisor_iff`, `closure_eq`: the forced divisor, the
  valuation vectors, the greatest common divisor and the generated subgroup.
* `log_forced`: `a² log b = log(1/δ)² / (4 log b) + O(log(1/δ))` for the forced exponent `a`.

Not formalised: the description of the continuous characters, and every computability statement.
-/

namespace ThreePrimesConsequencesM38

open Real Finset ThreePrimesThirdPrimeM35

/-- All terms `k / b ^ n²` are within `δ` of an integer. -/
def Near (b : ℕ) (δ : ℝ) (k : ℤ) : Prop :=
  ∀ n : ℕ, dist1 ((k : ℝ) / (b : ℝ) ^ (n ^ 2)) < δ

lemma dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

lemma base_pos {b : ℕ} (hb : 2 ≤ b) : (0 : ℝ) < b := by
  exact_mod_cast (show 0 < b by omega)

lemma dist1_div_le (k : ℤ) {q : ℝ} (hq : 0 < q) : dist1 ((k : ℝ) / q) ≤ |(k : ℝ)| / q := by
  have h := dist1_le ((k : ℝ) / q) 0
  rwa [Int.cast_zero, sub_zero, abs_div, abs_of_pos hq] at h

/-- A strict bound at every level leaves room: the supremum is attained. -/
lemma margin {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} {k : ℤ} (h : Near b δ k) :
    ∃ δ' < δ, ∀ n : ℕ, dist1 ((k : ℝ) / (b : ℝ) ^ (n ^ 2)) ≤ δ' := by
  have hδ : 0 < δ := lt_of_le_of_lt (dist1_nonneg _) (h 0)
  have hbp := base_pos hb
  obtain ⟨n0, hn0⟩ := exists_nat_gt (2 * |(k : ℝ)| / δ)
  have hbig : 2 * |(k : ℝ)| / δ < (b : ℝ) ^ (n0 ^ 2) := by
    have h1 : (n0 : ℝ) < (2 : ℝ) ^ n0 := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ n0 ≤ (b : ℝ) ^ n0 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _
    have h3 : (b : ℝ) ^ n0 ≤ (b : ℝ) ^ (n0 ^ 2) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega))
        (Nat.le_self_pow two_ne_zero n0)
    linarith
  have htail : |(k : ℝ)| / (b : ℝ) ^ (n0 ^ 2) < δ / 2 := by
    rw [div_lt_iff₀ (pow_pos hbp _)]
    rw [div_lt_iff₀ hδ] at hbig
    linarith
  set f : ℕ → ℝ := fun n => dist1 ((k : ℝ) / (b : ℝ) ^ (n ^ 2)) with hf
  have hne : (Finset.range (n0 + 1)).Nonempty := ⟨0, by simp⟩
  refine ⟨max (δ / 2) ((Finset.range (n0 + 1)).sup' hne f),
    max_lt (by linarith) ((Finset.sup'_lt_iff hne).mpr (fun n _ => h n)), fun n => ?_⟩
  rcases le_or_gt n n0 with hn | hn
  · exact le_trans (Finset.le_sup' f (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
  · refine le_trans (le_trans (dist1_div_le k (pow_pos hbp _)) ?_) (le_max_left _ _)
    refine le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hbp _) ?_) htail.le
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega))
      (Nat.pow_le_pow_left hn.le 2)

/-- A term closer than `1 / q` to an integer is an integer. -/
lemma dvd_of_dist1_lt (k : ℤ) {q : ℕ} (hq : 0 < q) (h : dist1 ((k : ℝ) / q) < 1 / q) :
    (q : ℤ) ∣ k := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set m : ℤ := round ((k : ℝ) / q) with hm
  have h1 : |((k - m * q : ℤ) : ℝ)| < 1 := by
    have e : ((k - m * q : ℤ) : ℝ) = ((k : ℝ) / q - m) * q := by
      push_cast; field_simp
    rw [e, abs_mul, Nat.abs_cast]
    have h2 : |(k : ℝ) / q - m| < 1 / q := h
    have := mul_lt_mul_of_pos_right h2 hqr
    rwa [one_div_mul_cancel hqr.ne'] at this
  have h3 : k - m * q = 0 := by
    have : |k - m * q| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp this
  exact ⟨m, by rw [mul_comm]; omega⟩

lemma dvd_of_dist1_lt_pow (k : ℤ) {b e : ℕ} (hb : 2 ≤ b)
    (h : dist1 ((k : ℝ) / (b : ℝ) ^ e) < 1 / (b : ℝ) ^ e) : (b : ℤ) ^ e ∣ k := by
  have hq : 0 < b ^ e := pow_pos (by omega) _
  have := dvd_of_dist1_lt k hq (by push_cast; exact h)
  exact_mod_cast this

lemma exists_pos_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty f, ?_, fun i => Finset.inf'_le f (mem_univ i)⟩
    exact (Finset.lt_inf'_iff _).mpr (fun i _ => hf i)

section Family

variable {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)

include hp in
/-- **Prescribed residues** modulo powers of the bases. -/
theorem residues (hD : DiagDense p) (δ : ℝ) (k : ι → ℤ) (hk : ∀ i, Near (p i) δ (k i))
    (N : ι → ℕ) :
    ∃ w : ℤ, (∀ i, Near (p i) δ w) ∧ ∀ i, (p i : ℤ) ^ (N i) ∣ w - k i := by
  classical
  set t : ℕ := ∑ i, N i with ht
  choose δ' hδ' hle using fun i => margin (hp i) (hk i)
  have hpos : ∀ i, 0 < min (δ - δ' i) (1 / (p i : ℝ) ^ (t ^ 2)) := by
    intro i
    have := base_pos (hp i)
    exact lt_min (sub_pos.mpr (hδ' i)) (by positivity)
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le _ hpos
  obtain ⟨w, hw⟩ := hD k ε hε
  refine ⟨w, fun i n => ?_, fun i => ?_⟩
  · have e : (w : ℝ) / (p i : ℝ) ^ (n ^ 2)
        = (((w - k i : ℤ)) : ℝ) / (p i : ℝ) ^ (n ^ 2) + (k i : ℝ) / (p i : ℝ) ^ (n ^ 2) := by
      push_cast; ring
    rw [e]
    have h1 := hw i n
    have h2 := le_trans (hεle i) (min_le_left _ _)
    have h3 := hle i n
    exact lt_of_le_of_lt (dist1_add _ _) (by linarith)
  · have h1 := lt_of_lt_of_le (hw i t) (le_trans (hεle i) (min_le_right _ _))
    have h2 := dvd_of_dist1_lt_pow (w - k i) (hp i) h1
    refine dvd_trans (pow_dvd_pow _ ?_) h2
    exact le_trans (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ i))
      (Nat.le_self_pow two_ne_zero t)

/-- **Split targets**: `1` on a block and `0` on the rest. -/
theorem split (hD : DiagDense p) (A : ι → Prop) [DecidablePred A] (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℤ, (∀ i, A i → Near (p i) ε (k - 1)) ∧ ∀ i, ¬ A i → Near (p i) ε k := by
  obtain ⟨w, hw⟩ := hD (fun i => if A i then 1 else 0) ε hε
  refine ⟨w, fun i hi n => ?_, fun i hi n => ?_⟩
  · have := hw i n
    rwa [if_pos hi] at this
  · have := hw i n
    rwa [if_neg hi, sub_zero] at this

lemma coprime_of_prime_gt {b ℓ : ℕ} (hℓ : ℓ.Prime) (hb : 0 < b) (h : b < ℓ) :
    Nat.Coprime b ℓ := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr (fun hd => ?_))
  have := Nat.le_of_dvd hb hd
  omega

include hp in
lemma exists_large_prime (n : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ n < ℓ ∧ ∀ i, Nat.Coprime (p i) ℓ := by
  obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes ((∏ i, p i) + n + 1)
  refine ⟨ℓ, hℓ, by omega, fun i => ?_⟩
  have h1 : p i ≤ ∏ j, p j :=
    Nat.le_of_dvd (prod_pos (fun j _ => by have := hp j; omega))
      (dvd_prod_of_mem p (mem_univ i))
  exact coprime_of_prime_gt hℓ (by have := hp i; omega) (by omega)

/-- `x` is a positive ball element of the family at radius `δ`. -/
def Good (δ : ℝ) (x : ℕ) : Prop := 0 < x ∧ ∀ i, Near (p i) δ (x : ℤ)

include hp in
lemma good_not_dvd (hD : DiagDense p) (δ : ℝ) (hδ : 0 < δ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hco : ∀ i, Nat.Coprime (p i) ℓ) : ∃ x : ℕ, Good p δ x ∧ ¬ ℓ ∣ x := by
  obtain ⟨x, hx, hnd, hball⟩ := avoidance p hp ℓ hℓ.two_le hco hD δ hδ
  refine ⟨x, ⟨hx, fun i n => ?_⟩, hnd⟩
  simpa using hball i n

include hp in
/-- **A bound independent of the modulus.** -/
theorem uniform_avoidance (hD : DiagDense p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ r : ℕ, (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ r ∧ ∀ i, Nat.Coprime (p i) ℓ) →
      ∃ x : ℕ, Good p δ x ∧ x ≤ M ∧ ¬ r ∣ x := by
  classical
  have one : ∀ ℓ : ℕ, ℓ.Prime ∧ (∀ i, Nat.Coprime (p i) ℓ) → ∃ x : ℕ, Good p δ x ∧ ¬ ℓ ∣ x :=
    fun ℓ h => good_not_dvd p hp hD δ hδ h.1 h.2
  obtain ⟨q0, hq0, _, hq0co⟩ := exists_large_prime p hp 0
  obtain ⟨x0, hx0, hx0nd⟩ := one q0 ⟨hq0, hq0co⟩
  set f : ℕ → ℕ := fun ℓ =>
    if h : ℓ.Prime ∧ (∀ i, Nat.Coprime (p i) ℓ) then (one ℓ h).choose else 0 with hf
  refine ⟨x0 + ∑ ℓ ∈ Finset.range (x0 + 1), f ℓ, ?_⟩
  rintro r ⟨ℓ, hℓ, hℓr, hco⟩
  rcases lt_or_ge x0 ℓ with h | h
  · refine ⟨x0, hx0, Nat.le_add_right _ _, fun hr => ?_⟩
    have := Nat.le_of_dvd hx0.1 (dvd_trans hℓr hr)
    omega
  · have hc : ℓ.Prime ∧ (∀ i, Nat.Coprime (p i) ℓ) := ⟨hℓ, hco⟩
    have hfl : f ℓ = (one ℓ hc).choose := by rw [hf]; exact dif_pos hc
    have hspec := (one ℓ hc).choose_spec
    refine ⟨f ℓ, by rw [hfl]; exact hspec.1, ?_, fun hr => ?_⟩
    · exact le_trans (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))) (Nat.le_add_left _ _)
    · rw [hfl] at hr
      exact hspec.2 (dvd_trans hℓr hr)

include hp in
/-- **The least possible bound.** `M` bounds the least ball element not divisible by `r`, for all
`r` of the class, if and only if it bounds `u` and does so for the prime divisors of `u`. -/
theorem sup_formula (δ : ℝ) (u : ℕ) (hu : Good p δ u) (hmin : ∀ x, Good p δ x → u ≤ x)
    (M : ℕ) :
    (∀ r : ℕ, (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ r ∧ ∀ i, Nat.Coprime (p i) ℓ) →
        ∃ x : ℕ, Good p δ x ∧ x ≤ M ∧ ¬ r ∣ x)
      ↔ u ≤ M ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ u → (∀ i, Nat.Coprime (p i) ℓ) →
          ∃ x : ℕ, Good p δ x ∧ x ≤ M ∧ ¬ ℓ ∣ x := by
  constructor
  · intro h
    refine ⟨?_, fun ℓ hℓ _ hco => h ℓ ⟨ℓ, hℓ, dvd_rfl, hco⟩⟩
    obtain ⟨ℓ, hℓ, _, hco⟩ := exists_large_prime p hp u
    obtain ⟨x, hx, hxM, _⟩ := h ℓ ⟨ℓ, hℓ, dvd_rfl, hco⟩
    exact le_trans (hmin x hx) hxM
  · rintro ⟨huM, h⟩ r ⟨ℓ, hℓ, hℓr, hco⟩
    by_cases hd : ℓ ∣ u
    · obtain ⟨x, hx, hxM, hnd⟩ := h ℓ hℓ hd hco
      exact ⟨x, hx, hxM, fun hr => hnd (dvd_trans hℓr hr)⟩
    · exact ⟨u, hu, huM, fun hr => hd (dvd_trans hℓr hr)⟩

end Family

/-- **Pairs**: a bound independent of the modulus, from density with two auxiliary primes. -/
theorem pair_uniform {p q s s' : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hs' : s'.Prime) (hss : s ≠ s')
    (hD : DiagDense ![p, q, s]) (hD' : DiagDense ![p, q, s']) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ r : ℕ, (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ r ∧ ℓ ≠ p ∧ ℓ ≠ q) →
      ∃ x : ℕ, 0 < x ∧ x ≤ M ∧ ¬ r ∣ x ∧ Near p δ x ∧ Near q δ x := by
  have two : ∀ t : ℕ, t.Prime → ∀ i : Fin 3, 2 ≤ ![p, q, t] i := by
    intro t ht i
    fin_cases i
    · exact hp.two_le
    · exact hq.two_le
    · exact ht.two_le
  obtain ⟨M, hM⟩ := uniform_avoidance ![p, q, s] (two s hs) hD δ hδ
  obtain ⟨M', hM'⟩ := uniform_avoidance ![p, q, s'] (two s' hs') hD' δ hδ
  refine ⟨max M M', ?_⟩
  rintro r ⟨ℓ, hℓ, hℓr, hℓp, hℓq⟩
  have hco : ∀ t : ℕ, t.Prime → ℓ ≠ t → ∀ i : Fin 3, Nat.Coprime (![p, q, t] i) ℓ := by
    intro t ht hlt i
    fin_cases i
    · exact (Nat.coprime_primes hp hℓ).mpr (Ne.symm hℓp)
    · exact (Nat.coprime_primes hq hℓ).mpr (Ne.symm hℓq)
    · exact (Nat.coprime_primes ht hℓ).mpr (Ne.symm hlt)
  by_cases h : ℓ = s
  · have h' : ℓ ≠ s' := fun e => hss (h.symm.trans e)
    obtain ⟨x, hx, hxM, hnd⟩ := hM' r ⟨ℓ, hℓ, hℓr, hco s' hs' h'⟩
    exact ⟨x, hx.1, le_trans hxM (le_max_right _ _), hnd, hx.2 0, hx.2 1⟩
  · obtain ⟨x, hx, hxM, hnd⟩ := hM r ⟨ℓ, hℓ, hℓr, hco s hs h⟩
    exact ⟨x, hx.1, le_trans hxM (le_max_left _ _), hnd, hx.2 0, hx.2 1⟩

/-! ## The forced divisor, valuations and the greatest common divisor -/

/-- The forced exponent: the least `a` with `b ^ -(2a+1) < δ`. -/
noncomputable def aExp (b : ℕ) (δ : ℝ) : ℕ := sInf {a : ℕ | (1 / (b : ℝ)) ^ (2 * a + 1) < δ}

lemma aExp_spec {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    (1 / (b : ℝ)) ^ (2 * aExp b δ + 1) < δ := by
  have hbp := base_pos hb
  have h1 : 1 / (b : ℝ) < 1 := by
    rw [div_lt_one hbp]; exact_mod_cast (show 1 < b by omega)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ h1
  have hne : {a : ℕ | (1 / (b : ℝ)) ^ (2 * a + 1) < δ}.Nonempty :=
    ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) h1.le (by omega)) hn⟩
  exact Nat.sInf_mem hne

lemma le_of_lt_aExp {b : ℕ} {δ : ℝ} {n : ℕ} (h : n < aExp b δ) :
    δ ≤ (1 / (b : ℝ)) ^ (2 * n + 1) :=
  not_lt.mp (fun hc => Nat.notMem_of_lt_sInf h hc)

/-- **The forced divisor** divides every ball element. -/
theorem forced_dvd {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} {k : ℤ} (h : Near b δ k) :
    (b : ℤ) ^ (aExp b δ ^ 2) ∣ k := by
  have hbp := base_pos hb
  have key : ∀ n, n ≤ aExp b δ → (b : ℤ) ^ (n ^ 2) ∣ k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨c, hc⟩ := ih (by omega)
      have h1 := le_of_lt_aExp (show n < aExp b δ by omega)
      have h2 := h (n + 1)
      have e : (k : ℝ) / (b : ℝ) ^ ((n + 1) ^ 2) = (c : ℝ) / (b : ℝ) ^ (2 * n + 1) := by
        have es : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        rw [hc, es, pow_add]
        push_cast
        have := (pow_pos hbp (n ^ 2)).ne'
        field_simp
      rw [e] at h2
      rw [div_pow, one_pow] at h1
      have h3 := dvd_of_dist1_lt_pow c hb (lt_of_lt_of_le h2 h1)
      have es : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      rw [es, pow_add, hc]
      exact mul_dvd_mul_left _ h3
  exact key _ le_rfl

/-- The least power: `b ^ m` is in the ball as soon as `b ^ (m - j²) < δ`, `j = ⌊√m⌋ + 1`. -/
lemma near_pow {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {δ : ℝ}
    (h : (b : ℝ) ^ m / (b : ℝ) ^ ((Nat.sqrt m + 1) ^ 2) < δ) : Near b δ ((b : ℤ) ^ m) := by
  have hbp := base_pos hb
  have hδ : 0 < δ := lt_trans (div_pos (pow_pos hbp _) (pow_pos hbp _)) h
  intro n
  rcases le_or_gt (n ^ 2) m with hn | hn
  · have e : (((b : ℤ) ^ m : ℤ) : ℝ) / (b : ℝ) ^ (n ^ 2)
        = (((b : ℤ) ^ (m - n ^ 2) : ℤ) : ℝ) := by
      rw [div_eq_iff (pow_pos hbp _).ne']
      push_cast
      rw [← pow_add, Nat.sub_add_cancel hn]
    rw [e, dist1_int]
    exact hδ
  · have hj : Nat.sqrt m + 1 ≤ n := Nat.sqrt_lt'.mpr hn
    refine lt_of_le_of_lt (dist1_div_le _ (pow_pos hbp _)) (lt_of_le_of_lt ?_ h)
    have e : |(((b : ℤ) ^ m : ℤ) : ℝ)| = (b : ℝ) ^ m := by
      push_cast; exact abs_of_pos (pow_pos hbp _)
    rw [e]
    exact div_le_div_of_nonneg_left (pow_pos hbp _).le (pow_pos hbp _)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) (Nat.pow_le_pow_left hj 2))

/-- Necessity: a ball element of exact valuation `m` forces `b ^ (m - j²) < δ`. -/
lemma lt_of_near_exact {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {δ : ℝ} {k : ℤ} (h : Near b δ k)
    (hd : (b : ℤ) ^ m ∣ k) (hnd : ¬ (b : ℤ) ^ (m + 1) ∣ k) :
    (b : ℝ) ^ m / (b : ℝ) ^ ((Nat.sqrt m + 1) ^ 2) < δ := by
  have hbp := base_pos hb
  obtain ⟨w, hw⟩ := hd
  set j := Nat.sqrt m + 1 with hj
  have hmj : m < j ^ 2 := Nat.lt_succ_sqrt' m
  obtain ⟨e, he⟩ : ∃ e, j ^ 2 = m + e := ⟨j ^ 2 - m, by omega⟩
  have he1 : 1 ≤ e := by omega
  have hbw : ¬ (b : ℤ) ^ e ∣ w := by
    intro hc
    apply hnd
    have h1 : (b : ℤ) ∣ w := dvd_trans (dvd_pow_self _ (by omega)) hc
    rw [hw, pow_succ]
    exact mul_dvd_mul_left _ h1
  have h1 : 1 / (b : ℝ) ^ e ≤ dist1 ((w : ℝ) / (b : ℝ) ^ e) :=
    not_lt.mp (fun hc => hbw (dvd_of_dist1_lt_pow w hb hc))
  have h2 := h j
  have e1 : (k : ℝ) / (b : ℝ) ^ (j ^ 2) = (w : ℝ) / (b : ℝ) ^ e := by
    rw [hw, he, pow_add]
    push_cast
    have := (pow_pos hbp m).ne'
    field_simp
  rw [e1] at h2
  have e2 : (b : ℝ) ^ m / (b : ℝ) ^ (j ^ 2) = 1 / (b : ℝ) ^ e := by
    rw [he, pow_add]
    have := (pow_pos hbp m).ne'
    field_simp
  rw [e2]
  exact lt_of_le_of_lt h1 h2

lemma not_pow_succ_dvd_pow {b : ℕ} (hb : 2 ≤ b) (m : ℕ) : ¬ (b : ℤ) ^ (m + 1) ∣ (b : ℤ) ^ m := by
  intro h
  have h1 : b ^ (m + 1) ∣ b ^ m := by exact_mod_cast h
  have h2 := Nat.le_of_dvd (pow_pos (by omega) _) h1
  have h3 : b ^ m < b ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

section Family2

variable {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)

include hp in
/-- **Valuation vectors** of nonzero ball elements. -/
theorem valuations_iff (hD : DiagDense p) (δ : ℝ) (m : ι → ℕ) :
    (∃ k : ℤ, k ≠ 0 ∧ (∀ i, Near (p i) δ k)
        ∧ ∀ i, (p i : ℤ) ^ (m i) ∣ k ∧ ¬ (p i : ℤ) ^ (m i + 1) ∣ k)
      ↔ ∀ i, (p i : ℝ) ^ (m i) / (p i : ℝ) ^ ((Nat.sqrt (m i) + 1) ^ 2) < δ := by
  constructor
  · rintro ⟨k, _, hball, hv⟩ i
    exact lt_of_near_exact (hp i) (m i) (hball i) (hv i).1 (hv i).2
  · intro h
    obtain ⟨w, hw, hdvd⟩ := residues p hp hD δ (fun i => (p i : ℤ) ^ (m i))
      (fun i => near_pow (hp i) (m i) (h i)) (fun i => m i + 1)
    have hv : ∀ i, (p i : ℤ) ^ (m i) ∣ w ∧ ¬ (p i : ℤ) ^ (m i + 1) ∣ w := by
      intro i
      have h1 := hdvd i
      refine ⟨?_, fun hc => not_pow_succ_dvd_pow (hp i) (m i) ?_⟩
      · have h2 := dvd_trans (pow_dvd_pow (p i : ℤ) (Nat.le_succ (m i))) h1
        have := dvd_add h2 (dvd_refl ((p i : ℤ) ^ (m i)))
        rwa [sub_add_cancel] at this
      · have := dvd_sub hc h1
        rwa [sub_sub_cancel] at this
    refine ⟨w, fun h0 => ?_, hw, hv⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hv i).2 (h0 ▸ dvd_zero _)

variable (hpr : ∀ i, (p i).Prime) (hinj : Function.Injective p)

include hpr hinj in
/-- **The greatest common divisor** of the ball is the forced divisor. -/
theorem common_divisor_iff (hD : DiagDense p) (δ : ℝ) (hδ : 0 < δ) (g : ℕ) :
    (∀ k : ℤ, (∀ i, Near (p i) δ k) → (g : ℤ) ∣ k)
      ↔ g ∣ ∏ i, p i ^ (aExp (p i) δ ^ 2) := by
  have hp : ∀ i, 2 ≤ p i := fun i => (hpr i).two_le
  constructor
  · intro h
    have hcond : ∀ i, (p i : ℝ) ^ (aExp (p i) δ ^ 2)
        / (p i : ℝ) ^ ((Nat.sqrt (aExp (p i) δ ^ 2) + 1) ^ 2) < δ := by
      intro i
      have hbp := base_pos (hp i)
      rw [Nat.sqrt_eq']
      have e : (aExp (p i) δ + 1) ^ 2 = aExp (p i) δ ^ 2 + (2 * aExp (p i) δ + 1) := by ring
      have e2 : (p i : ℝ) ^ (aExp (p i) δ ^ 2) / (p i : ℝ) ^ ((aExp (p i) δ + 1) ^ 2)
          = (1 / (p i : ℝ)) ^ (2 * aExp (p i) δ + 1) := by
        rw [e, pow_add, div_pow, one_pow]
        have := (pow_pos hbp (aExp (p i) δ ^ 2)).ne'
        field_simp
      rw [e2]
      exact aExp_spec (hp i) hδ
    obtain ⟨k0, _, hball, hv⟩ :=
      (valuations_iff p hp hD δ (fun i => aExp (p i) δ ^ 2)).mpr hcond
    have hg0 := h k0 hball
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro ℓ e hℓ he
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · simp [he0]
    by_cases hex : ∃ i, p i = ℓ
    · obtain ⟨i, hi⟩ := hex
      have h1 : (p i : ℤ) ^ e ∣ k0 := by
        have h2 : ((ℓ ^ e : ℕ) : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.mpr he
        rw [hi]
        exact dvd_trans (by exact_mod_cast h2) hg0
      have h3 : e ≤ aExp (p i) δ ^ 2 := by
        by_contra hc
        exact (hv i).2 (dvd_trans (pow_dvd_pow _ (by omega)) h1)
      rw [← hi]
      exact dvd_trans (pow_dvd_pow _ h3)
        (dvd_prod_of_mem (fun i => p i ^ (aExp (p i) δ ^ 2)) (mem_univ i))
    · exfalso
      have hco : ∀ i, Nat.Coprime (p i) ℓ :=
        fun i => (Nat.coprime_primes (hpr i) hℓ).mpr (fun e' => hex ⟨i, e'⟩)
      obtain ⟨x, hx, hnd⟩ := good_not_dvd p hp hD δ hδ hℓ hco
      have h1 := h (x : ℤ) hx.2
      have h2 : g ∣ x := Int.natCast_dvd_natCast.mp h1
      exact hnd (dvd_trans (dvd_trans (dvd_pow_self ℓ (by omega)) he) h2)
  · intro hg k hk
    have h1 : ((∏ i, p i ^ (aExp (p i) δ ^ 2) : ℕ) : ℤ) ∣ k := by
      push_cast
      refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_)
        (fun i _ => forced_dvd (hp i) (hk i))
      have h2 : Nat.Coprime (p i) (p j) :=
        (Nat.coprime_primes (hpr i) (hpr j)).mpr (fun e => hij (hinj e))
      have h3 := Nat.Coprime.isCoprime
        (Nat.Coprime.pow (aExp (p i) δ ^ 2) (aExp (p j) δ ^ 2) h2)
      push_cast at h3
      exact h3
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hg) h1

include hpr hinj in
/-- **The generated subgroup** is the multiples of the forced divisor. -/
theorem closure_eq (hD : DiagDense p) (δ : ℝ) (hδ : 0 < δ) :
    AddSubgroup.closure {k : ℤ | ∀ i, Near (p i) δ k}
      = AddSubgroup.zmultiples ((∏ i, p i ^ (aExp (p i) δ ^ 2) : ℕ) : ℤ) := by
  set Dn : ℕ := ∏ i, p i ^ (aExp (p i) δ ^ 2) with hDn
  refine le_antisymm ?_ ?_
  · rw [AddSubgroup.closure_le]
    intro k hk
    rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
    exact (common_divisor_iff p hpr hinj hD δ hδ Dn).mpr dvd_rfl k hk
  · set H := AddSubgroup.closure {k : ℤ | ∀ i, Near (p i) δ k} with hH
    obtain ⟨g0, hg0⟩ := (inferInstance : IsAddCyclic H).exists_zsmul_surjective
    set a : ℤ := (g0 : ℤ) with haa
    have ha : H = AddSubgroup.zmultiples a := by
      refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le.mpr g0.2)
      obtain ⟨n, hn⟩ := hg0 ⟨y, hy⟩
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n, ?_⟩
      have := congrArg (fun z : H => (z : ℤ)) hn
      simpa using this
    have hall : ∀ k : ℤ, (∀ i, Near (p i) δ k) → ((a.natAbs : ℕ) : ℤ) ∣ k := by
      intro k hk
      have h1 : k ∈ H := by
        rw [hH]; exact AddSubgroup.subset_closure hk
      rw [ha, Int.mem_zmultiples_iff] at h1
      exact Int.natAbs_dvd.mpr h1
    have h2 := (common_divisor_iff p hpr hinj hD δ hδ a.natAbs).mp hall
    rw [AddSubgroup.zmultiples_le, ha, Int.mem_zmultiples_iff]
    exact Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr h2)

end Family2

/-- The size of the forced divisor: one summand of `c_S`. -/
theorem log_forced {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |(aExp b δ : ℝ) ^ 2 * log b - log (1 / δ) ^ 2 / (4 * log b)|
      ≤ log (1 / δ) / 2 + log b / 4 := by
  have hbp := base_pos hb
  have hl : 0 < log (b : ℝ) := log_pos (by exact_mod_cast (show 1 < b by omega))
  set L : ℝ := log (1 / δ) with hL
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hLd : log δ = -L := by rw [hL, one_div, log_inv, neg_neg]
  have hlog : ∀ n : ℕ, log ((1 / (b : ℝ)) ^ n) = -(n * log b) := by
    intro n
    rw [log_pow, one_div, log_inv]; ring
  set x : ℝ := L / (2 * log b) with hx
  have hxl : 2 * log b * x = L := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := div_nonneg hL0 (by positivity)
  set a : ℕ := aExp b δ with ha
  have h1 : x - 1 / 2 ≤ a := by
    have h := log_lt_log (pow_pos (by positivity) _) (aExp_spec hb hδ)
    rw [hlog, hLd, ← ha] at h
    push_cast at h
    have h' : 2 * log b * (x - 1 / 2) < 2 * log b * a := by nlinarith
    exact (lt_of_mul_lt_mul_left h' (by positivity)).le
  have h2 : (a : ℝ) ≤ x + 1 / 2 := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0]; push_cast; linarith
    · have h := log_le_log hδ (le_of_lt_aExp (b := b) (δ := δ) (n := a - 1) (by omega))
      rw [hlog, hLd] at h
      have e : ((2 * (a - 1) + 1 : ℕ) : ℝ) = 2 * (a : ℝ) - 1 := by
        have : 2 * (a - 1) + 1 = 2 * a - 1 := by omega
        rw [this, Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at h
      have h' : 2 * log b * a ≤ 2 * log b * (x + 1 / 2) := by nlinarith
      exact le_of_mul_le_mul_left h' (by positivity)
  have e : (a : ℝ) ^ 2 * log b - L ^ 2 / (4 * log b) = ((a : ℝ) - x) * (a + x) * log b := by
    rw [← hxl]; field_simp; ring
  have h3 : |(a : ℝ) - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : |(a : ℝ) + x| ≤ 2 * x + 1 / 2 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  rw [e, abs_mul, abs_mul, abs_of_pos hl]
  have h5 := mul_le_mul h3 h4 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h6 := mul_le_mul_of_nonneg_right h5 hl.le
  have e2 : 1 / 2 * (2 * x + 1 / 2) * log b = L / 2 + log b / 4 := by
    rw [← hxl]; ring
  linarith

/-! ## Three pairwise coprime bases -/

/-- Density for three pairwise coprime bases, from M28 and its three classical hypotheses. -/
theorem dense_three (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : ThreePrimesMainM28.TwoLogForms p) (hS : ThreePrimesMainM28.TwoTermSeparation p)
    (hGS : ThreePrimesRaysM17.NotQuadratic (sqrt (log (p 0)) / sqrt (log (p 1)))) :
    DiagDense p :=
  fun z ε hε => ThreePrimesMainM28.diagonal_density p hp h01 h12 hco hM hS hGS z ε hε

/-- The bound independent of the modulus for three pairwise coprime bases. -/
theorem three_bases_uniform (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : ThreePrimesMainM28.TwoLogForms p) (hS : ThreePrimesMainM28.TwoTermSeparation p)
    (hGS : ThreePrimesRaysM17.NotQuadratic (sqrt (log (p 0)) / sqrt (log (p 1))))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ r : ℕ, (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ r ∧ ∀ i, Nat.Coprime (p i) ℓ) →
      ∃ x : ℕ, Good p δ x ∧ x ≤ M ∧ ¬ r ∣ x :=
  uniform_avoidance p hp (dense_three p hp h01 h12 hco hM hS hGS) δ hδ

end ThreePrimesConsequencesM38
