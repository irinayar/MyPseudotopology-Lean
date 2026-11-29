import LeanCheck.ThreePrimesStepM27
import LeanCheck.ThreePrimesRelationM21
import LeanCheck.ThreePrimesDensityM13

/-!
# Diagonal density for three pairwise coprime bases (Sections 6.6-6.9)

The main theorem, `diagonal_density`, under three classical statements taken as hypotheses:

* `TwoLogForms`: a lower bound for linear forms in two logarithms (Matveev);
* `TwoTermSeparation`: Lemma 6.2 of the article (it follows from Matveev's theorem);
* `NotQuadratic (sqrt (log p₀) / sqrt (log p₁))`: this ratio is not a root of a nonzero integer
  polynomial of degree at most two (it is transcendental by Gelfond-Schneider).

Also here: Corollary 6.21 (`small_triples_indep`) and the second statement of Corollary 6.23
(`small_triples_relation`).
-/

namespace ThreePrimesMainM28

open Real Filter Finset
open ThreePrimesCountsM18 (Logs)
open ThreePrimesShiftsM23 (Buffered exists_buffered)
open ThreePrimesStepM27 (NB count_relation realised_count)

/-! ### The classical statements -/

/-- A lower bound for linear forms in the logarithms of two of the bases. -/
def TwoLogForms (p : Fin 3 → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ i j : Fin 3, i ≠ j → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
    ∀ M : ℝ, |(a : ℝ)| ≤ M → |(b : ℝ)| ≤ M → c / M ^ K ≤ |a * log (p i) - b * log (p j)|

/-- Lemma 6.2: for periods `Q = p_i^(m^2) < Q' = p_j^(m'^2)` of different bases, `D < Q` and
integers `(a, d) ≠ (0, 0)` of modulus at most `D`,
`|a Q' / Q + d| ≥ exp (-C (1 + log D) (1 + log log Q'))`. -/
def TwoTermSeparation (p : Fin 3 → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ, ∀ i j : Fin 3, i ≠ j → ∀ m m' : ℕ, T ≤ m → T ≤ m' →
    (m : ℝ) ^ 2 * log (p i) < (m' : ℝ) ^ 2 * log (p j) → ∀ D : ℝ, 1 ≤ D →
    log D < (m : ℝ) ^ 2 * log (p i) → ∀ a d : ℤ, (a ≠ 0 ∨ d ≠ 0) → |(a : ℝ)| ≤ D → |(d : ℝ)| ≤ D →
      exp (-(C * (1 + log D) * (1 + log ((m' : ℝ) ^ 2 * log (p j)))))
        ≤ |(a : ℝ) * exp ((m' : ℝ) ^ 2 * log (p j) - (m : ℝ) ^ 2 * log (p i)) + d|

/-- The bounded-coefficient form used by the counts follows from Lemma 6.2. -/
lemma sep_bounded {p : Fin 3 → ℕ} (hp : ∀ i, 2 ≤ p i) (h : TwoTermSeparation p) (B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ K T : ℕ, ∀ i j : Fin 3, i ≠ j → ∀ m m' : ℕ, T ≤ m → T ≤ m' →
      (m : ℝ) ^ 2 * log (p i) < (m' : ℝ) ^ 2 * log (p j) → ∀ a d : ℤ, (a ≠ 0 ∨ d ≠ 0) →
        |a| ≤ B → |d| ≤ B →
        c / ((m' : ℝ) ^ 2 * log (p j)) ^ K
          ≤ |(a : ℝ) * exp ((m' : ℝ) ^ 2 * log (p j) - (m : ℝ) ^ 2 * log (p i)) + d| := by
  obtain ⟨C, hC, T0, hs⟩ := h
  set D : ℝ := max (B : ℝ) 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hlogD : 0 ≤ log D := log_nonneg hD1
  set E : ℝ := C * (1 + log D) with hE
  have hE0 : 0 ≤ E := mul_nonneg hC (by linarith)
  set T1 : ℕ := ⌈log D / log 2⌉₊ + 2 with hT1
  refine ⟨exp (-E), exp_pos _, ⌈E⌉₊, max T0 T1, fun i j hij m m' hm hm' hlt a d had ha hd => ?_⟩
  have hl2 : (0.69 : ℝ) ≤ log 2 := by
    have := log_two_gt_d9
    linarith
  have hlog : ∀ k : Fin 3, log 2 ≤ log (p k) := fun k =>
    log_le_log (by norm_num) (by exact_mod_cast hp k)
  have hmT : T1 ≤ m := le_trans (le_max_right _ _) hm
  have hm'T : T1 ≤ m' := le_trans (le_max_right _ _) hm'
  have hsq : ∀ k : ℕ, T1 ≤ k → (k : ℝ) ≤ (k : ℝ) ^ 2 ∧ (2 : ℝ) ≤ k := by
    intro k hk
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    refine ⟨?_, h2⟩
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ k by linarith) (show (0 : ℝ) ≤ k by linarith)
    rw [mul_one, ← sq] at this
    exact this
  have hDm : log D < (m : ℝ) ^ 2 * log (p i) := by
    have h1 : log D / log 2 + 2 ≤ (m : ℝ) := by
      have h2 : ((⌈log D / log 2⌉₊ + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmT
      push_cast at h2
      have := Nat.le_ceil (log D / log 2)
      linarith
    have h3 : log D < (m : ℝ) * log 2 := by
      have h4 : log D / log 2 < m := by linarith
      rwa [div_lt_iff₀ (by linarith)] at h4
    refine lt_of_lt_of_le h3 (mul_le_mul (hsq m hmT).1 (hlog i) (by linarith) (sq_nonneg _))
  have hlam : 1 ≤ (m' : ℝ) ^ 2 * log (p j) := by
    obtain ⟨-, h2⟩ := hsq m' hm'T
    have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 2
    have h4 := mul_le_mul h3 (le_trans hl2 (hlog j)) (by norm_num) (sq_nonneg _)
    refine le_trans (by norm_num) h4
  have hcast : ∀ z : ℤ, |z| ≤ (B : ℤ) → |(z : ℝ)| ≤ D := by
    intro z hz
    have : ((|z| : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by exact_mod_cast hz
    exact le_trans (by simpa [Int.cast_abs] using this) (le_max_left _ _)
  have h1 := hs i j hij m m' (le_trans (le_max_left _ _) hm) (le_trans (le_max_left _ _) hm') hlt
    D hD1 hDm a d had (hcast a ha) (hcast d hd)
  refine le_trans ?_ h1
  set lam' : ℝ := (m' : ℝ) ^ 2 * log (p j) with hlam'
  have hlam0 : 0 < lam' := lt_of_lt_of_le one_pos hlam
  have hl : 0 ≤ log lam' := log_nonneg hlam
  rw [← hE, div_le_iff₀ (pow_pos hlam0 _)]
  have h2 : lam' ^ ⌈E⌉₊ = exp ((⌈E⌉₊ : ℝ) * log lam') := by
    rw [exp_nat_mul, exp_log hlam0]
  rw [h2, ← exp_add]
  refine exp_le_exp.2 ?_
  have h3 := mul_le_mul_of_nonneg_right (Nat.le_ceil E) hl
  have e : E * (1 + log lam') = E + E * log lam' := by ring
  linarith

/-- The `Logs` of three increasing bases. -/
noncomputable def mkLogs (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1) (h12 : p 1 < p 2)
    (h2 : TwoLogForms p) (hs : TwoTermSeparation p) : Logs where
  l i := log (p i)
  hl2 i := log_le_log (by norm_num) (by exact_mod_cast hp i)
  h01 := log_lt_log (by exact_mod_cast lt_of_lt_of_le two_pos (hp 0)) (by exact_mod_cast h01)
  h12 := log_lt_log (by exact_mod_cast lt_of_lt_of_le two_pos (hp 1)) (by exact_mod_cast h12)
  twoLog := h2
  sep := sep_bounded hp hs

/-! ### Corollaries 6.21 and 6.23 -/

variable (ps : Fin 3 → ℕ) [∀ i, NeZero (ps i)] (P : Logs) (R : ℝ) (B : ℕ)

/-- **Corollary 6.21.** In the independent case `N_B(X) = O (sqrt (log log X))` at arbitrarily
large buffered `X`. -/
theorem small_triples_indep (hps : ∀ i, 2 ≤ ps i) (hl : ∀ i, P.l i = log (ps i))
    (hR0 : 0 < R) (hR1 : R ≤ 1) (hI : ThreePrimesIndepM20.Indep P) :
    ∃ A : ℝ, ∀ X1 : ℕ, ∃ X : ℕ, X1 ≤ X ∧ Buffered R ps X
      ∧ (NB ps P B X : ℝ) ≤ A * sqrt (log (log X)) := by
  obtain ⟨T, M, hI'⟩ := ThreePrimesIndepM20.indep_count P hI B
  obtain ⟨C, hC⟩ := count_relation (ps := ps) (P := P) hps hl B T
  obtain ⟨Y0, hY0⟩ := exists_buffered R hR0 hR1 ps hps
  refine ⟨(M : ℝ) + 1, fun X1 => ?_⟩
  set L0 : ℝ := max (4 * ((Y0 : ℝ) + (X1 : ℝ) ^ 2 + 1)) (max (C : ℝ) 100) with hL0
  obtain ⟨H, hH, hcount⟩ := hI' (⌈exp L0⌉₊ + 1)
  set L : ℝ := log H with hL
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hLL0 : L0 ≤ L := by
    rw [hL, le_log_iff_exp_le hHpos]
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast (show ⌈exp L0⌉₊ ≤ H by omega)
  have hLa : 4 * ((Y0 : ℝ) + (X1 : ℝ) ^ 2 + 1) ≤ L := le_trans (le_max_left _ _) hLL0
  have hLC : (C : ℝ) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL0
  have hL100 : 100 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLL0
  set N : ℝ := exp (L ^ 2) with hN
  have hLL : L ≤ L ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith) (show 0 ≤ L by linarith)
    rw [mul_one, ← sq] at this
    exact this
  have hNL : L ≤ N := by
    have := add_one_le_exp (L ^ 2)
    rw [← hN] at this
    linarith
  have hN100 : 100 ≤ N := le_trans hL100 hNL
  set Y : ℕ := ⌊exp (N ^ 2 / 16)⌋₊ with hY
  have hN2 : (0 : ℝ) ≤ N ^ 2 / 16 := by positivity
  have hYlow : N ^ 2 / 16 ≤ (Y : ℝ) := by
    have h1 := Nat.lt_floor_add_one (exp (N ^ 2 / 16))
    have h2 := add_one_le_exp (N ^ 2 / 16)
    rw [← hY] at h1
    linarith
  have hbig : (Y0 : ℝ) + (X1 : ℝ) ^ 2 + 1 ≤ N ^ 2 / 16 := by
    have h1 : 4 * ((Y0 : ℝ) + (X1 : ℝ) ^ 2 + 1) ≤ N := le_trans hLa hNL
    have h2 : (1 : ℝ) ≤ (Y0 : ℝ) + (X1 : ℝ) ^ 2 + 1 := by
      have : (0 : ℝ) ≤ (Y0 : ℝ) := Nat.cast_nonneg _
      have := sq_nonneg (X1 : ℝ)
      linarith
    have h3 := pow_le_pow_left₀ (by linarith) h1 2
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (Y0 : ℝ) + (X1 : ℝ) ^ 2 + 1 by linarith)
    rw [mul_one, ← sq] at h4
    have e : (4 * ((Y0 : ℝ) + (X1 : ℝ) ^ 2 + 1)) ^ 2
        = 16 * ((Y0 : ℝ) + (X1 : ℝ) ^ 2 + 1) ^ 2 := by ring
    linarith
  have hYY0 : Y0 ≤ Y := by
    have : (Y0 : ℝ) ≤ (Y : ℝ) := by
      have := sq_nonneg (X1 : ℝ)
      linarith
    exact_mod_cast this
  have hYX1 : (X1 : ℝ) ^ 2 ≤ (Y : ℝ) := by
    have : (0 : ℝ) ≤ (Y0 : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨X, hbuf, hXlow, hXup⟩ := hY0 Y hYY0
  have hY1 : (1 : ℝ) ≤ Y := by
    have : (0 : ℝ) ≤ (Y0 : ℝ) := Nat.cast_nonneg _
    have := sq_nonneg (X1 : ℝ)
    linarith
  have hX1' : (X1 : ℝ) ≤ X := by
    refine le_trans ?_ hXlow
    exact le_sqrt_of_sq_le hYX1
  have hX1'' : (1 : ℝ) ≤ X := by
    refine le_trans ?_ hXlow
    exact le_sqrt_of_sq_le (by linarith)
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX1''
  refine ⟨X, by exact_mod_cast hX1', hbuf, ?_⟩
  obtain ⟨S, hS, hNB⟩ := hC X (by exact_mod_cast hX1'')
  have hlogXY : log X ≤ N ^ 2 / 16 := by
    have h1 : (X : ℝ) ≤ exp (N ^ 2 / 16) := by
      refine le_trans (Nat.cast_le.2 hXup) ?_
      exact Nat.floor_le (exp_pos _).le
    have h2 := log_le_log hXpos h1
    rwa [log_exp] at h2
  have hsqrt : 2 * sqrt (log X) ≤ N := by
    have h1 := sqrt_le_sqrt hlogXY
    rw [sqrt_div (sq_nonneg _), sqrt_sq (by linarith),
      show sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at h1
    linarith
  have hScard : (S.card : ℝ) ≤ M * L := by
    refine hcount S fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := hS z hz
    exact ⟨h1, h2, le_trans h3 hsqrt⟩
  have hloglog : L ^ 2 ≤ log (log X) := by
    have h1 : log Y / 2 ≤ log X := by
      have h2 := log_le_log (sqrt_pos.2 (lt_of_lt_of_le one_pos hY1)) hXlow
      rwa [log_sqrt (Nat.cast_nonneg _)] at h2
    have h3 : N ^ 2 / 16 - log 2 ≤ log Y := by
      have h4 : exp (N ^ 2 / 16) / 2 ≤ (Y : ℝ) := by
        have h5 := Nat.lt_floor_add_one (exp (N ^ 2 / 16))
        rw [← hY] at h5
        have h6 := add_one_le_exp (N ^ 2 / 16)
        have h7 : (1 : ℝ) ≤ N ^ 2 / 16 := by
          have : (0 : ℝ) ≤ (Y0 : ℝ) := Nat.cast_nonneg _
          have := sq_nonneg (X1 : ℝ)
          linarith
        linarith
      have h8 := log_le_log (div_pos (exp_pos _) two_pos) h4
      rwa [log_div (exp_pos _).ne' two_ne_zero, log_exp] at h8
    have h9 : log 2 < 0.7 := by
      have := log_two_lt_d9
      linarith
    have hNN : (10000 : ℝ) ≤ N ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hN100 2
      linarith
    have h10 : N ^ 2 / 64 ≤ log X := by linarith
    have h11 := log_le_log (by positivity) h10
    have h12 : log (N ^ 2 / 64) = 2 * L ^ 2 - 6 * log 2 := by
      rw [log_div (pow_ne_zero _ (by linarith)) (by norm_num), log_pow, hN, log_exp,
        show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]
      push_cast
      ring
    have h13 : (10000 : ℝ) ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hL100 2
      linarith
    linarith
  have hLsqrt : L ≤ sqrt (log (log X)) := le_sqrt_of_sq_le hloglog
  have h1 : (NB ps P B X : ℝ) ≤ (S.card : ℝ) + C := by exact_mod_cast hNB
  have h2 := mul_le_mul_of_nonneg_left hLsqrt (show (0 : ℝ) ≤ (M : ℝ) + 1 by positivity)
  have e : ((M : ℝ) + 1) * L = M * L + L := by ring
  linarith

/-- **Corollary 6.23**, second statement. In case of an exact relation
`N_B(X) = o (log log X)`. -/
theorem small_triples_relation (hps : ∀ i, 2 ≤ ps i) (hl : ∀ i, P.l i = log (ps i))
    (hI : ¬ ThreePrimesIndepM20.Indep P)
    (hGS : ThreePrimesRaysM17.NotQuadratic (ThreePrimesCountsM18.alpha P 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, (NB ps P B X : ℝ) ≤ ε * log (log X) := by
  intro ε hε
  obtain ⟨T, h⟩ := ThreePrimesRelationM21.relation_count P hI hGS B
  obtain ⟨C, hC⟩ := count_relation (ps := ps) (P := P) hps hl B T
  obtain ⟨N0, hN0⟩ := h (ε / 2) (by linarith)
  have hlog : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun X : ℕ => log (log X)) atTop atTop := tendsto_log_atTop.comp hlog
  filter_upwards [hll.eventually (eventually_ge_atTop (2 * (C : ℝ) / ε)),
    hll.eventually (eventually_ge_atTop (2 * log 2)),
    hlog.eventually (eventually_ge_atTop (((N0 : ℝ) + 1) ^ 2)), eventually_ge_atTop 1]
    with X h1 h2 h3 h4
  obtain ⟨S, hS, hNB⟩ := hC X h4
  set N : ℕ := ⌊2 * sqrt (log X)⌋₊ with hN
  have hN0pos : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
  have hsq : (N0 : ℝ) + 1 ≤ sqrt (log X) := le_sqrt_of_sq_le h3
  have hs1 : 1 ≤ sqrt (log X) := by linarith
  have hlogX : 0 < log X := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (show (1 : ℝ) ≤ (N0 : ℝ) + 1 by linarith) 2
    linarith
  have hNN0 : N0 ≤ N := by
    refine Nat.le_floor ?_
    linarith
  have hNpos : (0 : ℝ) < N := by
    have h5 : 1 ≤ N := by
      refine Nat.le_floor ?_
      rw [Nat.cast_one]
      linarith
    exact_mod_cast h5
  have hScard : (S.card : ℝ) ≤ ε / 2 * log N := by
    refine hN0 N hNN0 S fun z hz => ?_
    obtain ⟨a, b, c⟩ := hS z hz
    exact ⟨a, b, Nat.le_floor c⟩
  have hlogN : log N ≤ log (log X) := by
    have h5 : (N : ℝ) ≤ 2 * sqrt (log X) := Nat.floor_le (by positivity)
    have h6 := log_le_log hNpos h5
    rw [log_mul two_ne_zero (by linarith), log_sqrt hlogX.le] at h6
    linarith
  have h7 : (NB ps P B X : ℝ) ≤ (S.card : ℝ) + C := by exact_mod_cast hNB
  have h8 : (C : ℝ) ≤ ε / 2 * log (log X) := by
    rw [div_le_iff₀ hε] at h1
    have e : ε / 2 * log (log X) = log (log X) * ε / 2 := by ring
    linarith
  have h9 := mul_le_mul_of_nonneg_left hlogN (show 0 ≤ ε / 2 by linarith)
  have e : ε * log (log X) = ε / 2 * log (log X) + ε / 2 * log (log X) := by ring
  linarith

/-- Both cases: there are arbitrarily large buffered `X` with few small triples. -/
theorem few_small_triples (hps : ∀ i, 2 ≤ ps i) (hl : ∀ i, P.l i = log (ps i))
    (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hGS : ThreePrimesRaysM17.NotQuadratic (ThreePrimesCountsM18.alpha P 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ X1 : ℕ, ∃ X : ℕ, X1 ≤ X ∧ Buffered R ps X
      ∧ (NB ps P B X : ℝ) ≤ ε * log (log X) := by
  intro ε hε X1
  have hlog : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun X : ℕ => log (log X)) atTop atTop := tendsto_log_atTop.comp hlog
  by_cases hI : ThreePrimesIndepM20.Indep P
  · obtain ⟨A, hA⟩ := small_triples_indep ps P R B hps hl hR0 hR1 hI
    obtain ⟨X2, hX2⟩ := eventually_atTop.1
      (hll.eventually (eventually_ge_atTop (max ((A / ε) ^ 2) 0)))
    obtain ⟨X, hX, hbuf, hNB⟩ := hA (max X1 X2)
    refine ⟨X, le_trans (le_max_left _ _) hX, hbuf, le_trans hNB ?_⟩
    have h1 := hX2 X (le_trans (le_max_right _ _) hX)
    have h0 : 0 ≤ log (log X) := le_trans (le_max_right _ _) h1
    have h2 : A / ε ≤ sqrt (log (log X)) := by
      refine le_trans (le_abs_self _) ?_
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (le_trans (le_max_left _ _) h1)
    rw [div_le_iff₀ hε] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg (log (log X)))
    have e : sqrt (log (log X)) * ε * sqrt (log (log X))
        = ε * (sqrt (log (log X)) * sqrt (log (log X))) := by ring
    rw [e, mul_self_sqrt h0] at h3
    exact h3
  · obtain ⟨X2, hX2⟩ := eventually_atTop.1
      (small_triples_relation ps P B hps hl hI hGS ε hε)
    obtain ⟨Y0, hY0⟩ := exists_buffered R hR0 hR1 ps hps
    set Z : ℕ := max X1 X2 with hZ
    obtain ⟨X, hbuf, hXlow, -⟩ := hY0 (max Y0 (Z ^ 2)) (le_max_left _ _)
    have h1 : Z ≤ X := by
      have h2 : (Z : ℝ) ≤ sqrt ((max Y0 (Z ^ 2) : ℕ) : ℝ) := by
        refine le_sqrt_of_sq_le ?_
        exact_mod_cast le_max_right Y0 (Z ^ 2)
      exact_mod_cast le_trans h2 hXlow
    exact ⟨X, le_trans (le_max_left _ _) h1, hbuf, hX2 X (le_trans (le_max_right _ _) h1)⟩

/-! ### The main theorem -/

lemma small_mono {p : ℕ} {s t : ℝ} {k : ℤ} (h : TwoPrimesEffective.Small p s k) (hst : s ≤ t) :
    TwoPrimesEffective.Small p t k := fun n => lt_of_lt_of_le (h n) hst

/-- **Theorem 6.1** (diagonal density for three pairwise coprime bases), under the classical
statements `TwoLogForms`, `TwoTermSeparation` and the Gelfond-Schneider consequence.
For all integers `b i` and `ε > 0` there is an integer `k` such that every term
`‖(k - b i) / p_i ^ (n^2)‖` is less than `ε`. -/
theorem diagonal_density (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : TwoLogForms p) (hS : TwoTermSeparation p)
    (hGS : ThreePrimesRaysM17.NotQuadratic (sqrt (log (p 0)) / sqrt (log (p 1))))
    (b : Fin 3 → ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℤ, ∀ i : Fin 3, ∀ n : ℕ,
      |((k - b i : ℤ) : ℝ) / (p i : ℝ) ^ (n ^ 2)
        - round (((k - b i : ℤ) : ℝ) / (p i : ℝ) ^ (n ^ 2))| < ε := by
  haveI : ∀ i, NeZero (p i) := fun i => ⟨by have := hp i; omega⟩
  set P : Logs := mkLogs p hp h01 h12 hM hS with hP
  have hl : ∀ i, P.l i = log (p i) := fun _ => rfl
  have hsep : ThreePrimesLossM26.SepG P := hS
  have hGS' : ThreePrimesRaysM17.NotQuadratic (ThreePrimesCountsM18.alpha P 1) := hGS
  refine ThreePrimesDensityM13.diagonal_of_sparse_M13 (m := 2) (by norm_num) p hp hco
    (fun D hD => ?_) b ε hε
  set E : ℕ := max D 8 with hE
  have hE8 : (8 : ℝ) ≤ E := by exact_mod_cast le_max_right D 8
  have hDE : (D : ℝ) ≤ E := by exact_mod_cast le_max_left D 8
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  set γ : ℝ := 1 / (48 * (E : ℝ) ^ 2 * log 3) with hγ
  have hEpos : (0 : ℝ) < E := by linarith
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  refine ⟨γ, ?_, fun X0 => ?_⟩
  · have e : ((2 + 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [e]
    have h1 : γ * (24 * (D : ℝ) ^ 2 * log 3) = (D : ℝ) ^ 2 / (E : ℝ) ^ 2 / 2 := by
      rw [hγ]
      field_simp
      ring
    rw [h1]
    have h2 : (D : ℝ) ^ 2 / (E : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hEpos 2)]
      exact pow_le_pow_left₀ (by linarith) hDE 2
    linarith
  set R : ℝ := 1 / (2 * (E : ℝ)) with hR
  have hR0 : 0 < R := by rw [hR]; positivity
  have hR16 : R ≤ 1 / 16 := by
    rw [hR]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hR1 : R ≤ 1 := le_trans hR16 (by norm_num)
  set B : ℕ := ⌈3 / (4 * R)⌉₊ - 1 with hB
  have hB' : 3 / (4 * R) ≤ (B : ℝ) + 1 := by
    have h1 : 0 < ⌈3 / (4 * R)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h2 : (B : ℝ) + 1 = (⌈3 / (4 * R)⌉₊ : ℝ) := by
      exact_mod_cast (show B + 1 = ⌈3 / (4 * R)⌉₊ by omega)
    rw [h2]
    exact Nat.le_ceil _
  obtain ⟨c, hc, X2, hreal⟩ := realised_count (ps := p) (P := P) (R := R) (B := B) hp hl hsep
    hR0 hR16 hB'
  set β : ℝ := 2 * ThreePrimesWindowsM25.sstar R with hβ
  have hβ1 : 1 ≤ β := ThreePrimesLossM26.one_le_beta R hR0 (lt_of_le_of_lt hR16 (by norm_num))
  have hβpos : 0 < β := lt_of_lt_of_le one_pos hβ1
  have hlogβ : 0 ≤ log β := log_nonneg hβ1
  set ε' : ℝ := γ / (2 * (log β + 1)) with hε'
  have hε'0 : 0 < ε' := div_pos hγ0 (by linarith)
  have hlog : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun X : ℕ => log (log X)) atTop atTop := tendsto_log_atTop.comp hlog
  obtain ⟨X3, hX3⟩ := eventually_atTop.1
    ((hll.eventually (eventually_ge_atTop (max (2 * (-log c) / γ) 0))).and
      (hlog.eventually (eventually_ge_atTop 1)))
  obtain ⟨X, hX, hbuf, hNB⟩ := few_small_triples p P R B hp hl hR0 hR1 hGS' ε' hε'0
    (max X0 (max X2 (max X3 1)))
  have hX0X : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX2X : X2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3X : X3 ≤ X :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  have hX1 : 1 ≤ X :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  obtain ⟨h5, h6⟩ := hX3 X hX3X
  obtain ⟨S, u, hcard, hw, hu, hs0, hs1⟩ := hreal X hX2X hbuf
  have h2R : 2 * R ≤ 1 / (D : ℝ) := by
    have e : 2 * R = 1 / (E : ℝ) := by rw [hR]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) hDE
  refine ⟨X, hX0X, S, u, ?_, hw, hu, fun w h => small_mono (hs0 w h) h2R,
    fun w h i => small_mono (hs1 w h i) h2R⟩
  have hlogX : 0 < log X := lt_of_lt_of_le one_pos h6
  have hll0 : 0 ≤ log (log X) := le_trans (le_max_right _ _) h5
  have hpow : β ^ NB p P B X ≤ exp (γ / 2 * log (log X)) := by
    have e : β ^ NB p P B X = exp ((NB p P B X : ℝ) * log β) := by
      rw [exp_nat_mul, exp_log hβpos]
    rw [e]
    refine exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right hNB hlogβ
    have h2 : ε' * log β ≤ γ / 2 := by
      rw [hε', div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
      have e1 : γ * (2 * (log β + 1)) = γ * log β * 2 + 2 * γ := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hll0
    have e2 : ε' * log (log X) * log β = ε' * log β * log (log X) := by ring
    linarith
  have hcinv : c⁻¹ ≤ exp (γ / 2 * log (log X)) := by
    have h1 : -log c ≤ γ / 2 * log (log X) := by
      have h2 := le_trans (le_max_left _ _) h5
      rw [div_le_iff₀ hγ0] at h2
      have e : γ / 2 * log (log X) = log (log X) * γ / 2 := by ring
      linarith
    have h3 := exp_le_exp.2 h1
    rwa [exp_neg, exp_log hc] at h3
  have hfinal : (X : ℝ) ^ 2 ≤ exp (γ / 2 * log (log X)) * exp (γ / 2 * log (log X)) * S.card := by
    have h1 : (X : ℝ) ^ 2 ≤ c⁻¹ * (β ^ NB p P B X * S.card) := by
      rw [le_inv_mul_iff₀ hc]
      exact hcard
    refine le_trans h1 ?_
    rw [mul_assoc]
    exact mul_le_mul hcinv (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg hβpos.le _) (Nat.cast_nonneg _)) (exp_pos _).le
  refine le_trans hfinal (le_of_eq ?_)
  rw [← exp_add, rpow_def_of_pos hlogX]
  congr 2
  ring

end ThreePrimesMainM28
