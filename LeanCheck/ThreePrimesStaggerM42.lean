import LeanCheck.ThreePrimesDensityM13

/-!
# ThreePrimesStaggerM42: staggered windows

`s = m + 1` prime-square chains with pairwise coprime bases.  The windows of the different chains
start at different places among `w k, …, w (k + m)` and end together at `w (k + s)`.

* `colour_lemma`: boundaries `w 0 < w 1 < ⋯` and at most `V` marked positions, each with one of `s`
  colours; there are `k ≤ V` and a bijection of the colours with the starts `w k, …, w (k + s - 1)`
  such that no colour has a position between its start and `w (k + s)`.
* `recurrence`: the window identity.
* `rigidity_M42`, `witness_of_density_M42`: the finite theorem, with the height
  `X ≥ exp (w (V + s) ^ 2)`.
* `exists_root`, `diagonal_of_sparse_M42`: diagonal density if for every `D` there are such sets with
  `K = (log X) ^ γ` and `γ · 12 D² log lam < 1`, where `1 < lam < 2` and
  `∑_{j<s} lam^j = lam^s`.

The existence of the sets is a hypothesis.
-/

namespace ThreePrimesStaggerM42

open Finset Real TwoPrimesEffective ThreePrimesDensityM13

/-! ## The colouring of the marked positions -/

lemma colour_lemma {s V : ℕ} (_hs : 0 < s) (w : ℕ → ℝ) (hw : StrictMono w) (P : Fin s → Finset ℝ)
    (hV : ∑ i, (P i).card ≤ V) :
    ∃ k ≤ V, ∃ tau : Equiv.Perm (Fin s), ∀ r : Fin s, ∀ x ∈ P (tau r),
      w (k + (r : ℕ)) < x → x ≤ w (k + s) → False := by
  classical
  set F : ℕ → ℕ → Fin s → Finset ℝ :=
    fun a b i => (P i).filter (fun x => w a < x ∧ x ≤ w b) with hF
  set N : ℕ → ℕ := fun k => ∑ i, (F 0 (k + s) i).card with hN
  have hNV : ∀ k, N k ≤ V :=
    fun k => le_trans (sum_le_sum (fun i _ => card_filter_le _ _)) hV
  have hex : ∃ k, N k ≤ k := ⟨V, hNV V⟩
  obtain ⟨k, hkdef⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
  have hk : N k ≤ k := hkdef ▸ Nat.find_spec hex
  have hkV : k ≤ V := hkdef ▸ Nat.find_le (hNV V)
  have hmin : ∀ l < k, l < N l := by
    intro l hl
    rw [hkdef] at hl
    exact not_le.mp (Nat.find_min hex hl)
  set top : ℝ := w (k + s) with htop
  have hne : ∀ i, (insert (w 0) ((P i).filter (fun x => x ≤ top))).Nonempty :=
    fun i => insert_nonempty _ _
  set M : Fin s → ℝ := fun i => (insert (w 0) ((P i).filter (fun x => x ≤ top))).max' (hne i)
    with hM
  set tau := Tuple.sort M with htau
  have hmono : Monotone (M ∘ tau) := Tuple.monotone_sort M
  have key : ∀ r : Fin s, M (tau r) ≤ w (k + (r : ℕ)) := by
    intro r
    by_contra hcon
    have hcon' : w (k + (r : ℕ)) < M (tau r) := not_le.mp hcon
    have hr : (r : ℕ) < s := r.isLt
    -- every later colour has a position beyond the start
    have hlater : ∀ r' ∈ Ici r, 1 ≤ (F (k + r) (k + s) (tau r')).card := by
      intro r' hr'
      have h1 : M (tau r) ≤ M (tau r') := hmono (mem_Ici.mp hr')
      have h2 : w (k + (r : ℕ)) < M (tau r') := lt_of_lt_of_le hcon' h1
      have h3 : M (tau r') ∈ insert (w 0) ((P (tau r')).filter (fun x => x ≤ top)) :=
        max'_mem _ (hne (tau r'))
      rcases mem_insert.mp h3 with h4 | h4
      · exfalso
        rw [h4] at h2
        exact absurd h2 (not_lt.mpr (hw.monotone (Nat.zero_le _)))
      · rw [mem_filter] at h4
        refine card_pos.mpr ⟨M (tau r'), ?_⟩
        simp only [hF, mem_filter]
        exact ⟨h4.1, h2, h4.2⟩
    have hge : s - (r : ℕ) ≤ ∑ i, (F (k + r) (k + s) i).card := by
      have h1 : (Ici r).card ≤ ∑ r' ∈ Ici r, (F (k + r) (k + s) (tau r')).card := by
        rw [card_eq_sum_ones]
        exact sum_le_sum hlater
      have h2 : ∑ r' ∈ Ici r, (F (k + r) (k + s) (tau r')).card
          ≤ ∑ r', (F (k + r) (k + s) (tau r')).card :=
        sum_le_sum_of_subset (subset_univ _)
      have h3 : ∑ r', (F (k + r) (k + s) (tau r')).card = ∑ i, (F (k + r) (k + s) i).card :=
        Equiv.sum_comp tau (fun i => (F (k + r) (k + s) i).card)
      rw [Fin.card_Ici] at h1
      omega
    have hle : ∑ i, (F (k + r) (k + s) i).card + 1 ≤ s - (r : ℕ) := by
      by_cases hj : s - (r : ℕ) ≤ k
      · have hlt : k - (s - r) < k := by omega
        have h1 := hmin _ hlt
        have e : k - (s - (r : ℕ)) + s = k + r := by omega
        have hsplit : ∀ i, (F 0 (k + s) i).card
            = (F 0 (k + r) i).card + (F (k + r) (k + s) i).card := by
          intro i
          have hu : F 0 (k + s) i = F 0 (k + r) i ∪ F (k + r) (k + s) i := by
            ext x
            simp only [hF, mem_union, mem_filter]
            constructor
            · rintro ⟨hx, h0, hs'⟩
              rcases le_or_gt x (w (k + r)) with h | h
              · exact Or.inl ⟨hx, h0, h⟩
              · exact Or.inr ⟨hx, h, hs'⟩
            · rintro (⟨hx, h0, h⟩ | ⟨hx, h, hs'⟩)
              · exact ⟨hx, h0, le_trans h (hw.monotone (by omega))⟩
              · exact ⟨hx, lt_of_le_of_lt (hw.monotone (Nat.zero_le _)) h, hs'⟩
          rw [hu, card_union_of_disjoint]
          rw [disjoint_left]
          intro x h1 h2
          simp only [hF, mem_filter] at h1 h2
          exact absurd h2.2.1 (not_lt.mpr h1.2.2)
        have h2 : N k = N (k - (s - r)) + ∑ i, (F (k + r) (k + s) i).card := by
          simp only [hN]
          rw [e, ← sum_add_distrib]
          exact sum_congr rfl (fun i _ => hsplit i)
        omega
      · have h1 : ∑ i, (F (k + r) (k + s) i).card ≤ N k := by
          refine sum_le_sum (fun i _ => card_le_card (fun x hx => ?_))
          simp only [hF, mem_filter] at hx ⊢
          exact ⟨hx.1, lt_of_le_of_lt (hw.monotone (Nat.zero_le _)) hx.2.1, hx.2.2⟩
        omega
    omega
  refine ⟨k, hkV, tau, fun r x hx h1 h2 => ?_⟩
  have h3 : x ≤ M (tau r) := by
    refine le_max' _ _ (mem_insert_of_mem ?_)
    exact mem_filter.mpr ⟨hx, h2⟩
  exact absurd h1 (not_lt.mpr (le_trans h3 (key r)))

/-! ## The boundaries -/

/-- `A = ∑_{j<s} a^j`. -/
noncomputable def Asum (a : ℝ) (s : ℕ) : ℝ := ∑ j ∈ range s, a ^ j

/-- The additive constant of the windows. -/
noncomputable def cC (a c : ℝ) (s : ℕ) : ℝ := 2 * c * (Asum a s + a ^ s) / (Asum a s - a ^ s)

/-- The boundary number `n`. -/
noncomputable def bd (a c t0 : ℝ) (s n : ℕ) : ℝ := a ^ n * (t0 + cC a c s) - cC a c s

/-- The margin at the first window. -/
noncomputable def margin (a c t0 : ℝ) (s : ℕ) : ℝ :=
  2 * (t0 + cC a c s) * c * (Asum a s + a ^ s) + (cC a c s + c) ^ 2 - s * (cC a c s - c) ^ 2

lemma pow_lt_Asum {a : ℝ} {s : ℕ} (hs : 2 ≤ s) (ha : 1 < a)
    (hchar : ∑ j ∈ range s, a ^ (2 * j) = a ^ (2 * s)) : a ^ s < Asum a s := by
  have ha0 : 0 < a := by linarith
  have hA : 0 ≤ Asum a s := sum_nonneg (fun _ _ => by positivity)
  have h1 : ∑ j ∈ range s, a ^ (2 * j) < ∑ j ∈ range s, a ^ j * Asum a s := by
    have hle : ∀ j ∈ range s, a ^ (2 * j) ≤ a ^ j * Asum a s := by
      intro j hj
      have e : a ^ (2 * j) = a ^ j * a ^ j := by rw [two_mul, pow_add]
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun j => a ^ j) (fun _ _ => by positivity) hj) (by positivity)
    refine sum_lt_sum hle ⟨0, mem_range.mpr (by omega), ?_⟩
    have h2 : a ^ 0 + a ^ 1 ≤ Asum a s := by
      have := sum_le_sum_of_subset_of_nonneg (f := fun j => a ^ j)
        (range_subset_range.mpr hs) (fun _ _ _ => by positivity)
      rw [sum_range_succ, sum_range_one] at this
      exact this
    simp only [mul_zero, pow_zero, one_mul] at h2 ⊢
    rw [pow_one] at h2
    linarith
  have h3 : (a ^ s) ^ 2 < (Asum a s) ^ 2 := by
    have e : (a ^ s) ^ 2 = a ^ (2 * s) := by rw [← pow_mul, mul_comm]
    have e2 : ∑ j ∈ range s, a ^ j * Asum a s = (Asum a s) ^ 2 := by
      rw [← sum_mul, sq]; rfl
    rw [e, ← hchar, ← e2]
    exact h1
  exact (pow_lt_pow_iff_left₀ (by positivity) hA two_ne_zero).mp h3

/-- **The window identity.** -/
lemma recurrence {a c t0 : ℝ} {s : ℕ} (hAb : Asum a s - a ^ s ≠ 0)
    (hchar : ∑ j ∈ range s, a ^ (2 * j) = a ^ (2 * s)) (k : ℕ) :
    (bd a c t0 s (k + s) - c) ^ 2 - ∑ j ∈ range s, (bd a c t0 s (k + j) + c) ^ 2
      = 2 * a ^ k * (t0 + cC a c s) * c * (Asum a s + a ^ s)
        + (cC a c s + c) ^ 2 - s * (cC a c s - c) ^ 2 := by
  set C := cC a c s with hC
  set z : ℝ := a ^ k * (t0 + C) with hz
  have hCAb : C * (Asum a s - a ^ s) = 2 * c * (Asum a s + a ^ s) := by
    rw [hC, cC]; field_simp
  have h1 : bd a c t0 s (k + s) - c = a ^ s * z - (C + c) := by
    rw [bd, ← hC, hz, pow_add]; ring
  have h2 : ∀ j, bd a c t0 s (k + j) + c = a ^ j * z - (C - c) := by
    intro j
    rw [bd, ← hC, hz, pow_add]; ring
  have h3 : ∑ j ∈ range s, (bd a c t0 s (k + j) + c) ^ 2
      = (a ^ s) ^ 2 * z ^ 2 - 2 * (C - c) * z * Asum a s + s * (C - c) ^ 2 := by
    have e : ∀ j ∈ range s, (bd a c t0 s (k + j) + c) ^ 2
        = a ^ (2 * j) * z ^ 2 - (2 * (C - c) * z) * a ^ j + (C - c) ^ 2 := by
      intro j _
      have e2 : a ^ (2 * j) = (a ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [h2, e2]; ring
    have e3 : (a ^ s) ^ 2 = ∑ j ∈ range s, a ^ (2 * j) := by
      rw [hchar, ← pow_mul, mul_comm]
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← e3,
      sum_const, card_range, nsmul_eq_mul]
    rfl
  rw [h1, h3]
  have e4 : 2 * a ^ k * (t0 + C) * c * (Asum a s + a ^ s) = 2 * z * c * (Asum a s + a ^ s) := by
    rw [hz]; ring
  rw [e4]
  linear_combination (2 * z) * hCAb

/-- The conditions on the constants. -/
structure Good (m D : ℕ) (p : Fin (m + 1) → ℕ) (a c t0 : ℝ) : Prop where
  ha : 1 < a
  hchar : ∑ j ∈ range (m + 1), a ^ (2 * j) = a ^ (2 * (m + 1))
  hc0 : 0 < c
  hc : ∀ j, sqrt (log (p j)) ≤ c
  ht0 : c ≤ t0
  ht5 : log (5 * m) ≤ t0 ^ 2
  htD : ∀ j, log (2 * D) ^ 2 ≤ 4 * t0 ^ 2 * log (p j)
  hgap : 2 * c ≤ (a - 1) * (t0 + cC a c (m + 1))
  hmargin : 1 + log ((m + 1 : ℕ) : ℝ) ≤ margin a c t0 (m + 1)

/-! ## Rigidity -/

theorem rigidity_M42 {m D V : ℕ} (hm : 1 ≤ m) (p N : Fin (m + 1) → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hD : 1 ≤ D) {η a c t0 : ℝ}
    (hg : Good m D p a c t0)
    (θ : Fin (m + 1) → ℝ) (hθ : θ 0 = ∑ i : Fin m, θ i.succ) (hη : 0 < η)
    (hV : 24 * (D : ℝ) ^ 2 * (-log η) < V + 1)
    (hN : ∀ j, N j = ⌊bd a c t0 (m + 1) (V + (m + 1)) / sqrt (log (p j))⌋₊)
    (h : η ≤ ∏ j, |prodDigit (p j) D (N j) (θ j)|) (i : Fin m) :
    ∃ z : ℤ, |θ i.succ - z| ≤ exp (-(2 * t0 ^ 2)) / 2 := by
  classical
  have ha1 : 1 < a := hg.ha
  have ha0 : 0 < a := by linarith
  have hc0 := hg.hc0
  have hAb : a ^ (m + 1) < Asum a (m + 1) := pow_lt_Asum (by omega) ha1 hg.hchar
  have hC0 : 0 ≤ cC a c (m + 1) := by
    have h1 : 0 < Asum a (m + 1) - a ^ (m + 1) := by linarith
    have h2 : 0 ≤ Asum a (m + 1) + a ^ (m + 1) := by
      have : 0 < a ^ (m + 1) := pow_pos ha0 _
      linarith
    unfold cC
    exact div_nonneg (mul_nonneg (by linarith) h2) h1.le
  have ht00 : 0 < t0 := lt_of_lt_of_le hc0 hg.ht0
  set T : ℝ := t0 + cC a c (m + 1) with hT
  have hT0 : 0 < T := by rw [hT]; linarith
  set w : ℕ → ℝ := fun n => bd a c t0 (m + 1) n with hw
  have hwn : ∀ n, w n = a ^ n * T - cC a c (m + 1) := fun n => rfl
  have hw0 : w 0 = t0 := by rw [hwn, pow_zero, one_mul, hT]; ring
  have hstep : ∀ n, w (n + 1) - w n = a ^ n * ((a - 1) * T) := by
    intro n; rw [hwn, hwn, pow_succ]; ring
  have hwmono : StrictMono w := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    have h1 : 0 < a ^ n * ((a - 1) * T) :=
      mul_pos (pow_pos ha0 _) (mul_pos (by linarith) hT0)
    have := hstep n
    linarith
  set σ : Fin (m + 1) → ℝ := fun j => sqrt (log (p j)) with hσ
  have hl : ∀ j, 0 < log (p j : ℝ) := fun j => log_pos' (hp j)
  have hσ0 : ∀ j, 0 < σ j := fun j => sqrt_pos.mpr (hl j)
  have hσ2 : ∀ j, σ j ^ 2 = log (p j : ℝ) := fun j => sq_sqrt (hl j).le
  have hσc : ∀ j, σ j ≤ c := hg.hc
  -- the marked positions
  set Mk : Fin (m + 1) → Finset ℕ := fun j => marked (p j) D (N j) (θ j) with hMk
  have htot : (∑ j, (Mk j).card) ≤ V := by
    have h1 := lt_of_le_of_lt (card_marked_joint p N θ hD hη h) hV
    have : (∑ j, (Mk j).card) < V + 1 := by exact_mod_cast h1
    omega
  set P : Fin (m + 1) → Finset ℝ := fun j => (Mk j).image (fun n : ℕ => (n : ℝ) * σ j) with hP
  have hPV : ∑ j, (P j).card ≤ V := le_trans (sum_le_sum (fun j _ => card_image_le)) htot
  obtain ⟨k, hk, tau, htau⟩ := colour_lemma (s := m + 1) (by omega) w hwmono P hPV
  set x : Fin (m + 1) → ℝ := fun j => w (k + (tau.symm j : ℕ)) with hx
  set y : ℝ := w (k + (m + 1)) with hy
  have hxt : ∀ j, t0 ≤ x j := fun j => hw0 ▸ hwmono.monotone (Nat.zero_le _)
  have hyt : t0 ≤ y := hw0 ▸ hwmono.monotone (Nat.zero_le _)
  have hyx : ∀ j, 2 * c ≤ y - x j := by
    intro j
    have hr : (tau.symm j : ℕ) ≤ m := Nat.lt_succ_iff.mp (tau.symm j).isLt
    have h1 : x j ≤ w (k + m) := hwmono.monotone (by omega)
    have h2 : y - w (k + m) = a ^ (k + m) * ((a - 1) * T) := hstep (k + m)
    have h3 : (a - 1) * T ≤ a ^ (k + m) * ((a - 1) * T) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hT0.le) (one_le_pow₀ ha1.le)
    have h4 : 2 * c ≤ (a - 1) * T := hg.hgap
    linarith
  set n1 : Fin (m + 1) → ℕ := fun j => ⌊x j / σ j⌋₊ + 1 with hn1
  set n2 : Fin (m + 1) → ℕ := fun j => ⌊y / σ j⌋₊ with hn2
  have hx0 : ∀ j, 0 ≤ x j := fun j => le_trans ht00.le (hxt j)
  have h12 : ∀ j, n1 j ≤ n2 j := by
    intro j
    have h0 : 0 ≤ x j / σ j := div_nonneg (hx0 j) (hσ0 j).le
    have h1 : x j / σ j + ((2 : ℕ) : ℝ) ≤ y / σ j := by
      rw [le_div_iff₀ (hσ0 j), add_mul, div_mul_cancel₀ _ (hσ0 j).ne']
      have := hyx j
      have := hσc j
      push_cast
      linarith
    have h2 := Nat.floor_le_floor h1
    rw [Nat.floor_add_natCast h0] at h2
    simp only [hn1, hn2]
    omega
  have hn2N : ∀ j, n2 j ≤ N j := by
    intro j
    rw [hN j]
    refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ (hσ0 j).le)
    exact hwmono.monotone (by omega)
  -- levels of the run
  have hlev : ∀ j n, n1 j ≤ n → x j < (n : ℝ) * σ j := by
    intro j n hn
    have h1 : x j / σ j < (n : ℝ) := by
      have h2 : x j / σ j < (⌊x j / σ j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((⌊x j / σ j⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h3
      linarith
    rwa [div_lt_iff₀ (hσ0 j)] at h1
  have hrange : ∀ j n, n1 j ≤ n → 1 ≤ range' (p j) D n := by
    intro j n hn
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have h1 : t0 < (n : ℝ) * σ j := lt_of_le_of_lt (hxt j) (hlev j n hn)
    have h2 : log (2 * D) ≤ 2 * n * log (p j) := by
      have h3 : log (2 * (D : ℝ)) ^ 2 ≤ (2 * n * log (p j)) ^ 2 := by
        have h4 : t0 ^ 2 ≤ ((n : ℝ) * σ j) ^ 2 := pow_le_pow_left₀ ht00.le h1.le 2
        rw [mul_pow, hσ2] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 4 * log (p j) by
          have := hl j
          positivity)
        have := hg.htD j
        nlinarith
      have h6 : 0 ≤ log (2 * (D : ℝ)) := log_nonneg (by linarith)
      exact (pow_le_pow_iff_left₀ h6 (by have := hl j; positivity) two_ne_zero).mp h3
    have h7 : (2 * D : ℝ) ≤ (p j : ℝ) ^ (2 * n + 1) := by
      rw [pow_eq_exp (hp j), ← exp_log (show (0 : ℝ) < 2 * D by positivity)]
      apply exp_le_exp.mpr
      have := hl j
      push_cast
      nlinarith
    have h8 : 2 * D ≤ p j ^ (2 * n + 1) := by exact_mod_cast h7
    exact (Nat.one_le_div_iff (by omega)).mpr h8
  have chain : ∀ j, ∃ b : ℤ, |θ j - b / (p j : ℝ) ^ ((n1 j) ^ 2)|
      ≤ 1 / (2 * (p j : ℝ) ^ ((n2 j) ^ 2)) := by
    intro j
    refine run hD (h12 j) (fun n hn _ => hrange j n hn) (fun n hn hlt => ?_)
      (by have := hp j; omega)
    by_contra hcon
    have hmark : n ∈ Mk j := by
      simp only [hMk, marked, mem_filter, Finset.mem_range]
      exact ⟨lt_of_lt_of_le hlt (hn2N j), hrange j n hn, not_lt.mp hcon⟩
    have hpos : (n : ℝ) * σ j ∈ P (tau (tau.symm j)) := by
      rw [Equiv.apply_symm_apply]
      exact mem_image.mpr ⟨n, hmark, rfl⟩
    refine htau (tau.symm j) _ hpos (hlev j n hn) ?_
    have h1 : (n : ℝ) ≤ y / σ j := by
      have h2 : (n : ℝ) ≤ (n2 j : ℝ) := by exact_mod_cast hlt.le
      exact le_trans h2 (Nat.floor_le (div_nonneg (le_trans ht00.le hyt) (hσ0 j).le))
    rwa [le_div_iff₀ (hσ0 j)] at h1
  choose b hb using chain
  set Q : Fin (m + 1) → ℕ := fun j => p j ^ ((n1 j) ^ 2) with hQ
  have hQr : ∀ j, (p j : ℝ) ^ ((n1 j) ^ 2) = (Q j : ℝ) := by
    intro j; simp only [hQ]; push_cast; rfl
  have hQpos : ∀ j, (0 : ℝ) < Q j := by
    intro j
    rw [← hQr j]
    exact pow_pos (by exact_mod_cast (show 0 < p j by have := hp j; omega)) _
  have hexpsq : ∀ (j : Fin (m + 1)) (n : ℕ), (p j : ℝ) ^ (n ^ 2) = exp (((n : ℝ) * σ j) ^ 2) := by
    intro j n
    rw [pow_eq_exp (hp j), mul_pow, hσ2]
    push_cast
    rfl
  have hQle : ∀ j, (Q j : ℝ) ≤ exp ((x j + c) ^ 2) := by
    intro j
    rw [← hQr j, hexpsq]
    apply exp_le_exp.mpr
    refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (hσ0 j).le) ?_ 2
    have h1 : (⌊x j / σ j⌋₊ : ℝ) ≤ x j / σ j := Nat.floor_le (div_nonneg (hx0 j) (hσ0 j).le)
    have h2 : (n1 j : ℝ) ≤ x j / σ j + 1 := by
      simp only [hn1]; push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (hσ0 j).le
    rw [add_mul, div_mul_cancel₀ _ (hσ0 j).ne', one_mul] at h3
    have := hσc j
    linarith
  have hyc : 0 ≤ y - c := by
    have := hg.ht0
    linarith
  have herr : ∀ j, |θ j - b j / (Q j : ℝ)| ≤ exp (-(y - c) ^ 2) / 2 := by
    intro j
    have h1 : exp ((y - c) ^ 2) ≤ (p j : ℝ) ^ ((n2 j) ^ 2) := by
      rw [hexpsq]
      apply exp_le_exp.mpr
      refine pow_le_pow_left₀ hyc ?_ 2
      have h2 : y / σ j < (⌊y / σ j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : y / σ j - 1 ≤ (n2 j : ℝ) := by
        simp only [hn2]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (hσ0 j).le
      rw [sub_mul, div_mul_cancel₀ _ (hσ0 j).ne', one_mul] at h4
      have := hσc j
      linarith
    have e : exp (-(y - c) ^ 2) / 2 = 1 / (2 * exp ((y - c) ^ 2)) := by
      rw [exp_neg]; field_simp
    rw [← hQr j, e]
    exact le_trans (hb j) (one_div_le_one_div_of_le (by positivity) (by linarith))
  set Pall : ℝ := ∏ j, (Q j : ℝ) with hPall
  have hPallpos : 0 < Pall := prod_pos (fun j _ => hQpos j)
  set Sw : ℝ := ∑ r ∈ range (m + 1), (w (k + r) + c) ^ 2 with hSw
  have hPallle : Pall ≤ exp Sw := by
    have h1 : Pall ≤ ∏ j : Fin (m + 1), exp ((x j + c) ^ 2) :=
      prod_le_prod₀ (fun j _ => (hQpos j).le) (fun j _ => hQle j)
    have h2 : ∑ j : Fin (m + 1), (x j + c) ^ 2 = Sw := by
      have h3 := Equiv.sum_comp tau.symm (fun r : Fin (m + 1) => (w (k + (r : ℕ)) + c) ^ 2)
      rw [hSw, ← Fin.sum_univ_eq_sum_range (fun r => (w (k + r) + c) ^ 2)]
      exact h3
    rw [← exp_sum, h2] at h1
    exact h1
  -- the margin
  have hrec : ∀ l : ℕ, (w (l + (m + 1)) - c) ^ 2 - ∑ r ∈ range (m + 1), (w (l + r) + c) ^ 2
      = 2 * a ^ l * T * c * (Asum a (m + 1) + a ^ (m + 1))
        + (cC a c (m + 1) + c) ^ 2 - ((m + 1 : ℕ) : ℝ) * (cC a c (m + 1) - c) ^ 2 :=
    fun l => recurrence (by have := hAb; intro h0; linarith) hg.hchar l
  have hAs : 0 ≤ Asum a (m + 1) + a ^ (m + 1) := by
    have : 0 < a ^ (m + 1) := pow_pos ha0 _
    linarith
  have hmar : ∀ l : ℕ, 1 + log ((m + 1 : ℕ) : ℝ)
      ≤ (w (l + (m + 1)) - c) ^ 2 - ∑ r ∈ range (m + 1), (w (l + r) + c) ^ 2 := by
    intro l
    rw [hrec l]
    refine le_trans hg.hmargin ?_
    unfold margin
    rw [← hT]
    have h1 : 2 * T * c * (Asum a (m + 1) + a ^ (m + 1))
        ≤ 2 * a ^ l * T * c * (Asum a (m + 1) + a ^ (m + 1)) := by
      have h2 : 0 ≤ 2 * T * c * (Asum a (m + 1) + a ^ (m + 1)) :=
        mul_nonneg (mul_nonneg (by linarith) hc0.le) hAs
      have h3 := le_mul_of_one_le_left h2 (one_le_pow₀ ha1.le : 1 ≤ a ^ l)
      refine le_trans h3 (le_of_eq (by ring))
    linarith
  -- the integer combination
  set Z : ℤ := b 0 * (∏ i' : Fin m, (Q i'.succ : ℤ))
    - ∑ i' : Fin m, b i'.succ * ∏ l ∈ univ.erase i'.succ, (Q l : ℤ) with hZ
  have hZr : (Z : ℝ) = Pall * ((b 0 : ℝ) / Q 0 - ∑ i' : Fin m, (b i'.succ : ℝ) / Q i'.succ) := by
    rw [hZ]
    push_cast
    rw [mul_sub, mul_sum]
    congr 1
    · have e : Pall = (Q 0 : ℝ) * ∏ i' : Fin m, (Q i'.succ : ℝ) := Fin.prod_univ_succ _
      rw [e]
      have := (hQpos 0).ne'
      field_simp
    · refine sum_congr rfl (fun i' _ => ?_)
      have e : Pall = (Q i'.succ : ℝ) * ∏ l ∈ univ.erase i'.succ, (Q l : ℝ) :=
        (mul_prod_erase univ (fun l => (Q l : ℝ)) (mem_univ i'.succ)).symm
      rw [e]
      have := (hQpos i'.succ).ne'
      field_simp
  have hcomb : |(b 0 : ℝ) / Q 0 - ∑ i' : Fin m, (b i'.succ : ℝ) / Q i'.succ|
      ≤ ((m + 1 : ℕ) : ℝ) * (exp (-(y - c) ^ 2) / 2) := by
    have e : (b 0 : ℝ) / Q 0 - ∑ i' : Fin m, (b i'.succ : ℝ) / Q i'.succ
        = -(θ 0 - b 0 / Q 0) + ∑ i' : Fin m, (θ i'.succ - b i'.succ / Q i'.succ) := by
      rw [sum_sub_distrib, ← hθ]; ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg]
    have h1 : |∑ i' : Fin m, (θ i'.succ - b i'.succ / Q i'.succ)|
        ≤ (m : ℝ) * (exp (-(y - c) ^ 2) / 2) := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      refine le_trans (sum_le_sum (fun i' _ => herr i'.succ)) (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : ((m + 1 : ℕ) : ℝ) * (exp (-(y - c) ^ 2) / 2)
        = exp (-(y - c) ^ 2) / 2 + (m : ℝ) * (exp (-(y - c) ^ 2) / 2) := by
      push_cast; ring
    rw [e2]
    exact add_le_add (herr 0) h1
  have hZ0 : Z = 0 := by
    have h1 : |(Z : ℝ)| < 1 := by
      rw [hZr, abs_mul, abs_of_pos hPallpos]
      have h2 := mul_le_mul hPallle hcomb (abs_nonneg _) (exp_pos _).le
      refine lt_of_le_of_lt h2 ?_
      have hs0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have e : exp Sw * (((m + 1 : ℕ) : ℝ) * (exp (-(y - c) ^ 2) / 2))
          = ((m + 1 : ℕ) : ℝ) / 2 * exp (Sw + -(y - c) ^ 2) := by
        rw [exp_add]; ring
      rw [e]
      have h3 : Sw + -(y - c) ^ 2 ≤ -(1 + log ((m + 1 : ℕ) : ℝ)) := by
        have h4 := hmar k
        rw [← hy, ← hSw] at h4
        linarith
      have h5 : ((m + 1 : ℕ) : ℝ) / 2 * exp (Sw + -(y - c) ^ 2)
          ≤ ((m + 1 : ℕ) : ℝ) / 2 * exp (-(1 + log ((m + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr h3) (by positivity)
      refine lt_of_le_of_lt h5 ?_
      have e2 : ((m + 1 : ℕ) : ℝ) / 2 * exp (-(1 + log ((m + 1 : ℕ) : ℝ)))
          = 1 / (2 * exp 1) := by
        rw [exp_neg, exp_add, exp_log hs0]
        field_simp
      rw [e2, div_lt_one (by positivity)]
      have := add_one_le_exp (1 : ℝ)
      linarith
    have h8 : |Z| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp h8
  have hdvd : (Q i.succ : ℤ) ∣ b i.succ := by
    have hsum : b 0 * (∏ i' : Fin m, (Q i'.succ : ℤ))
        = ∑ i' : Fin m, b i'.succ * ∏ l ∈ univ.erase i'.succ, (Q l : ℤ) := by
      have := hZ0; rw [hZ] at this; omega
    have hL : (Q i.succ : ℤ) ∣ b 0 * (∏ i' : Fin m, (Q i'.succ : ℤ)) :=
      Dvd.dvd.mul_left (dvd_prod_of_mem (fun i' : Fin m => (Q i'.succ : ℤ)) (mem_univ i)) _
    rw [hsum, ← add_sum_erase univ _ (mem_univ i)] at hL
    have hrest : (Q i.succ : ℤ) ∣ ∑ i' ∈ univ.erase i,
        b i'.succ * ∏ l ∈ univ.erase i'.succ, (Q l : ℤ) := by
      refine dvd_sum (fun i' hi' => Dvd.dvd.mul_left ?_ _)
      refine dvd_prod_of_mem (fun l => (Q l : ℤ)) (mem_erase.mpr ⟨?_, mem_univ _⟩)
      intro e
      exact (mem_erase.mp hi').1 (Fin.succ_injective _ e).symm
    have hterm := (dvd_add_left hrest).mp hL
    have hcop : IsCoprime (Q i.succ : ℤ) (∏ l ∈ univ.erase i.succ, (Q l : ℤ)) := by
      have h1 : Nat.Coprime (Q i.succ) (∏ l ∈ univ.erase i.succ, Q l) := by
        refine Nat.Coprime.prod_right (fun l hl => ?_)
        exact Nat.Coprime.pow _ _ (hco _ _ (mem_erase.mp hl).1.symm)
      have h2 := Nat.Coprime.isCoprime h1
      push_cast at h2
      exact h2
    exact hcop.dvd_of_dvd_mul_right hterm
  obtain ⟨z, hz⟩ := hdvd
  refine ⟨z, ?_⟩
  have e : (b i.succ : ℝ) / Q i.succ = z := by
    have := (hQpos i.succ).ne'
    rw [hz]; push_cast; field_simp
  have h1 := herr i.succ
  rw [e] at h1
  refine le_trans h1 (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num))
  -- `(y - c)² ≥ 2 t0²`
  have h2 : ∑ r ∈ range (m + 1), (w (0 + r) + c) ^ 2 ≤ (w (0 + (m + 1)) - c) ^ 2 := by
    have h3 := hmar 0
    have h4 : 0 ≤ log ((m + 1 : ℕ) : ℝ) := log_natCast_nonneg _
    linarith
  have h5 : (w 0 + c) ^ 2 + (w 1 + c) ^ 2 ≤ ∑ r ∈ range (m + 1), (w (0 + r) + c) ^ 2 := by
    have h6 := sum_le_sum_of_subset_of_nonneg (f := fun r => (w (0 + r) + c) ^ 2)
      (range_subset_range.mpr (show 2 ≤ m + 1 by omega)) (fun _ _ _ => sq_nonneg _)
    rw [sum_range_succ, sum_range_one] at h6
    simpa only [Nat.zero_add] using h6
  have h7 : t0 ^ 2 ≤ (w 0 + c) ^ 2 := by
    rw [hw0]; exact pow_le_pow_left₀ ht00.le (by linarith) 2
  have h8 : t0 ^ 2 ≤ (w 1 + c) ^ 2 := by
    have : w 0 ≤ w 1 := hwmono.monotone (Nat.zero_le _)
    exact pow_le_pow_left₀ ht00.le (by linarith) 2
  have h9 : (w (0 + (m + 1)) - c) ^ 2 ≤ (y - c) ^ 2 := by
    have h10 : w (0 + (m + 1)) ≤ y := hwmono.monotone (by omega)
    have h11 : t0 ≤ w (0 + (m + 1)) := hw0 ▸ hwmono.monotone (Nat.zero_le _)
    have := hg.ht0
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

/-! ## The finite theorem -/

/-- **Witnesses from a sparse set of shifts, with staggered windows.** -/
theorem witness_of_density_M42 {m D : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hD : 1 ≤ D) {K r a c t0 : ℝ} (hK : 1 ≤ K)
    (hgood : Good m D p a c t0)
    {V : ℕ} (hV : V = ⌊12 * (D : ℝ) ^ 2 * log (5 * 17 ^ m * K)⌋₊)
    {X : ℕ} (hX : exp (bd a c t0 (m + 1) (V + (m + 1)) ^ 2) ≤ X)
    (W : Finset (Fin m → ℤ)) (hW : (X : ℝ) ^ m ≤ K * W.card)
    (hbox : ∀ w ∈ W, ∀ i, |w i| ≤ 2 * (X : ℤ))
    (u : (Fin m → ℤ) → ℤ) (huX : ∀ w ∈ W, |u w| ≤ (X : ℤ))
    (h0 : ∀ w ∈ W, Small (p 0) r (u w)) (h1 : ∀ w ∈ W, ∀ i : Fin m, Small (p i.succ) r (u w - w i))
    (t : Fin m → ℤ) (ht : ∑ i, |(t i : ℝ)| ≤ exp (t0 ^ 2)) :
    ∃ k : ℤ, |k| ≤ 8 * (X : ℤ) ∧ Small (p 0) (4 * (r + 1 / D)) k
      ∧ ∀ i : Fin m, Small (p i.succ) (4 * (r + 1 / D)) (k - t i) := by
  classical
  have hKpos : (0 : ℝ) < K := by linarith
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (exp_pos _) hX
  have hX1 : 1 ≤ X := by
    have : 0 < X := by exact_mod_cast hXpos
    omega
  have hWpos : (0 : ℝ) < W.card := by
    by_contra hcon
    have h00 : (W.card : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg _)
    rw [h00, mul_zero] at hW
    exact absurd hW (not_le.mpr (pow_pos hXpos m))
  set N : Fin (m + 1) → ℕ :=
    fun j => ⌊bd a c t0 (m + 1) (V + (m + 1)) / sqrt (log (p j))⌋₊ with hNdef
  have hbd0 : 0 ≤ bd a c t0 (m + 1) (V + (m + 1)) := by
    have ha1 := hgood.ha
    have hAb : a ^ (m + 1) < Asum a (m + 1) := pow_lt_Asum (by omega) ha1 hgood.hchar
    have hC0 : 0 ≤ cC a c (m + 1) := by
      have h2 : 0 ≤ Asum a (m + 1) + a ^ (m + 1) := by
        have : 0 < a ^ (m + 1) := pow_pos (by linarith) _
        linarith
      exact div_nonneg (mul_nonneg (by linarith [hgood.hc0]) h2) (by linarith)
    have ht00 : 0 ≤ t0 := le_trans hgood.hc0.le hgood.ht0
    have h3 := le_mul_of_one_le_left (add_nonneg ht00 hC0)
      (one_le_pow₀ ha1.le : 1 ≤ a ^ (V + (m + 1)))
    unfold bd
    linarith
  have hfit : ∀ j, (p j : ℝ) ^ ((N j) ^ 2) ≤ X := by
    intro j
    refine le_trans ?_ hX
    have hl := log_pos' (hp j)
    have hσ : 0 < sqrt (log (p j)) := sqrt_pos.mpr hl
    rw [pow_eq_exp (hp j)]
    apply exp_le_exp.mpr
    have h1 : (N j : ℝ) ≤ bd a c t0 (m + 1) (V + (m + 1)) / sqrt (log (p j)) :=
      Nat.floor_le (div_nonneg hbd0 hσ.le)
    rw [le_div_iff₀ hσ] at h1
    have h2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hσ.le) h1 2
    rw [mul_pow, sq_sqrt hl.le] at h2
    push_cast
    exact h2
  set Y := Fintype.piFinset (fun j : Fin (m + 1) => vectors (p j) D (N j)) with hY
  set I' := W ×ˢ Y with hI'
  set g : (Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ) → (Fin m → ℤ) :=
    fun x l => x.1 l + value (p 0) (x.2 0) - value (p l.succ) (x.2 l.succ) with hg
  set M : ℤ := 16 * (X : ℤ) + 1 + ∑ l : Fin m, |t l| with hM
  have htsum : 0 ≤ ∑ l : Fin m, |t l| := sum_nonneg (fun _ _ => abs_nonneg _)
  have htle : ∀ l, |t l| ≤ ∑ l : Fin m, |t l| :=
    fun l => single_le_sum (f := fun l => |t l|) (fun _ _ => abs_nonneg _) (mem_univ l)
  set G : (Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ) → ℤ := fun x => enc M (g x) with hG
  have hYne : Y.Nonempty := by
    rw [hY, Fintype.piFinset_nonempty]
    exact fun j => vectors_nonempty _ _ _
  have hWne : W.Nonempty := card_pos.mp (by exact_mod_cast hWpos)
  have hIne : I'.Nonempty := hWne.product hYne
  have hcard : (I'.card : ℝ) = W.card * Y.card := by rw [hI', card_product]; push_cast; ring
  have hmem : ∀ x ∈ I', x.1 ∈ W ∧ ∀ j, x.2 j ∈ vectors (p j) D (N j) := by
    intro x hx
    rw [hI', mem_product, hY, Fintype.mem_piFinset] at hx
    exact hx
  have hv : ∀ j, ∀ y ∈ vectors (p j) D (N j), |value (p j) y| ≤ (X : ℤ) := by
    intro j y hy
    have := le_trans (abs_value_le (hp j) hD hy) (hfit j)
    exact_mod_cast this
  have hgbox : ∀ x ∈ I', ∀ l, |g x l| ≤ 4 * (X : ℤ) := by
    intro x hx l
    obtain ⟨hw, hy⟩ := hmem x hx
    have a1 := hbox _ hw l
    have a2 := hv 0 _ (hy 0)
    have a3 := hv l.succ _ (hy l.succ)
    rw [abs_le] at a1 a2 a3
    rw [abs_le]; simp only [hg]; omega
  have hdiffbox : ∀ x ∈ I', ∀ y ∈ I', ∀ l, |(g x - g y) l| ≤ 8 * (X : ℤ) := by
    intro x hx y hy l
    have a := hgbox x hx l
    have b := hgbox y hy l
    rw [abs_le] at a b
    rw [abs_le, Pi.sub_apply]; omega
  set R : ℕ := ∑ l : Fin m, 4 * X * M.natAbs ^ (l : ℕ) with hRdef
  have hR : ∀ x ∈ I', |G x| ≤ (R : ℤ) := by
    intro x hx
    simp only [hG, enc]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    rw [hRdef]
    push_cast
    refine sum_le_sum (fun l _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hgbox x hx l) le_rfl (by positivity) (by positivity)
  -- collisions
  have hcoll : (((I' ×ˢ I').filter (fun x => G x.1 - G x.2 = 0)).card : ℝ)
      ≤ (1 / W.card) * (I'.card : ℝ) ^ 2 := by
    have c1 : ((I' ×ˢ I').filter (fun x => G x.1 - G x.2 = 0)).card ≤ (I' ×ˢ Y).card := by
      refine card_le_card_of_injOn (fun x => (x.1, x.2.2)) ?_ ?_
      · intro x hx
        rw [mem_coe, mem_filter, mem_product] at hx
        rw [mem_coe, mem_product]
        refine ⟨hx.1.1, ?_⟩
        have := hx.1.2
        rw [hI', mem_product] at this
        exact this.2
      · intro x hx y hy hxy
        rw [mem_coe, mem_filter, mem_product] at hx hy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨e1, e2⟩ := hxy
        have geq : ∀ z : ((Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ))
              × ((Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ)),
            z.1 ∈ I' → z.2 ∈ I' → G z.1 - G z.2 = 0 → g z.1 = g z.2 := by
          intro z hz1 hz2 hz
          have h2 : enc M (g z.1 - g z.2) = 0 := by rw [enc_sub]; exact hz
          have h3 := enc_eq_zero (g z.1 - g z.2) (fun l => by
            have := hdiffbox _ hz1 _ hz2 l
            omega) h2
          exact sub_eq_zero.mp h3
        have gx := geq x hx.1.1 hx.1.2 hx.2
        have gy := geq y hy.1.1 hy.1.2 hy.2
        have e4 : g x.2 = g y.2 := by rw [← gx, ← gy, e1]
        have e3 : x.2.1 = y.2.1 := by
          funext l
          have := congrFun e4 l
          simp only [hg, e2] at this
          omega
        exact Prod.ext e1 (Prod.ext e3 e2)
    have c2 : (((I' ×ˢ I').filter (fun x => G x.1 - G x.2 = 0)).card : ℝ)
        ≤ (I'.card : ℝ) * Y.card := by
      rw [card_product I' Y] at c1
      exact_mod_cast c1
    refine le_trans c2 (le_of_eq ?_)
    rw [hcard]; field_simp
  have hsupp : ((I' ×ˢ I').image (fun x => G x.1 - G x.2)).card ≤ (16 * X + 1) ^ m := by
    set Box : Finset (Fin m → ℤ) :=
      Fintype.piFinset (fun _ : Fin m => Icc (-(8 * (X : ℤ))) (8 * (X : ℤ))) with hBox
    have hsub : (I' ×ˢ I').image (fun x => G x.1 - G x.2) ⊆ Box.image (enc M) := by
      intro y hy
      rw [mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [mem_product] at hx
      rw [mem_image]
      refine ⟨g x.1 - g x.2, ?_, enc_sub _ _ _⟩
      rw [hBox, Fintype.mem_piFinset]
      intro l
      have := hdiffbox _ hx.1 _ hx.2 l
      rw [abs_le] at this
      exact mem_Icc.mpr this
    refine le_trans (card_le_card hsub) (le_trans card_image_le (le_of_eq ?_))
    have hc : (Icc (-(8 * (X : ℤ))) (8 * (X : ℤ))).card = 16 * X + 1 := by
      rw [Int.card_Icc]; omega
    rw [hBox, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hc]
  -- the large values of the exponential sum
  set η : ℝ := sqrt (1 / (5 * 17 ^ m * K)) with hη
  have hbase : (0 : ℝ) < 5 * 17 ^ m * K := by positivity
  have hηpos : 0 < η := sqrt_pos.mpr (by positivity)
  have hη2 : η ^ 2 = 1 / (5 * 17 ^ m * K) := sq_sqrt (by positivity)
  have hlogη : -log η = log (5 * 17 ^ m * K) / 2 := by
    rw [hη, log_sqrt (by positivity), one_div, log_inv]; ring
  have hVlt : 24 * (D : ℝ) ^ 2 * (-log η) < V + 1 := by
    have h := Nat.lt_floor_add_one (12 * (D : ℝ) ^ 2 * log (5 * 17 ^ m * K))
    rw [← hV] at h
    rw [hlogη]
    linarith
  set Θ : ℝ → Fin (m + 1) → ℝ := fun θ =>
    Fin.cons (∑ l : Fin m, (M : ℝ) ^ (l : ℕ) * θ) (fun l : Fin m => (M : ℝ) ^ (l : ℕ) * θ)
    with hΘ
  set φ : ℝ → Fin (m + 1) → ℝ := fun θ =>
    Fin.cons (∑ l : Fin m, (M : ℝ) ^ (l : ℕ) * θ) (fun l : Fin m => -((M : ℝ) ^ (l : ℕ) * θ))
    with hφ
  have hfactor : ∀ θ : ℝ, TwoPrimesEffective.S I' G θ
      = (∑ w ∈ W, e ((enc M w : ℝ) * θ))
        * ∏ j : Fin (m + 1), ∑ y ∈ vectors (p j) D (N j), e ((value (p j) y : ℝ) * φ θ j) := by
    intro θ
    rw [TwoPrimesEffective.S, hI', sum_product, sum_mul]
    refine sum_congr rfl (fun w _ => ?_)
    rw [prod_univ_sum, ← hY, mul_sum]
    refine sum_congr rfl (fun y _ => ?_)
    have hexp : ∀ (n : ℕ) (f : Fin n → ℝ), ∏ j, e (f j) = e (∑ j, f j) := by
      intro n f
      unfold e
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [mul_sum, sum_mul]
    rw [hexp, ← e_add]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [hφ, Fin.cons_zero, Fin.cons_succ, hG, hg, enc]
    push_cast
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun l _ => by ring)
  have heven : ∀ (θ : ℝ) (j : Fin (m + 1)),
      |prodDigit (p j) D (N j) (φ θ j)| = |prodDigit (p j) D (N j) (Θ θ j)| := by
    intro θ j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [hφ, hΘ, Fin.cons_zero]
    · simp only [hφ, hΘ, Fin.cons_succ]
      have : prodDigit (p l.succ) D (N l.succ) (-((M : ℝ) ^ (l : ℕ) * θ))
          = prodDigit (p l.succ) D (N l.succ) ((M : ℝ) ^ (l : ℕ) * θ) := by
        unfold prodDigit
        exact prod_congr rfl (fun n _ => by rw [mul_neg, digit_neg])
      rw [this]
  have hspec : ∀ θ : ℝ, η * I'.card ≤ ‖TwoPrimesEffective.S I' G θ‖
      → 4 / 5 ≤ Real.cos (2 * π * ((enc M t : ℤ) * θ)) := by
    intro θ hθ
    have hIpos : (0 : ℝ) < I'.card := by exact_mod_cast card_pos.mpr hIne
    have hWs : ‖∑ w ∈ W, e ((enc M w : ℝ) * θ)‖ ≤ (W.card : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      have : ∀ w ∈ W, ‖e ((enc M w : ℝ) * θ)‖ = 1 := by
        intro w _
        unfold e
        exact Complex.norm_exp_ofReal_mul_I _
      rw [sum_congr rfl this]; simp
    have hprodn : ‖∏ j : Fin (m + 1),
          ∑ y ∈ vectors (p j) D (N j), e ((value (p j) y : ℝ) * φ θ j)‖
        = (Y.card : ℝ) * ∏ j, |prodDigit (p j) D (N j) (Θ θ j)| := by
      rw [norm_prod, hY, Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl (fun j _ => ?_)
      rw [sum_vectors, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast, heven]
    have hnorm : ‖TwoPrimesEffective.S I' G θ‖
        ≤ (I'.card : ℝ) * ∏ j, |prodDigit (p j) D (N j) (Θ θ j)| := by
      rw [hfactor, norm_mul, hprodn, hcard, mul_assoc]
      exact mul_le_mul_of_nonneg_right hWs (by positivity)
    have hbig : η ≤ ∏ j, |prodDigit (p j) D (N j) (Θ θ j)| := by
      have := le_trans hθ hnorm
      rw [mul_comm η] at this
      exact le_of_mul_le_mul_left this hIpos
    have hΘ0 : Θ θ 0 = ∑ i : Fin m, Θ θ i.succ := by
      simp only [hΘ, Fin.cons_zero, Fin.cons_succ]
    have hrig : ∀ l : Fin m, ∃ z : ℤ, |(M : ℝ) ^ (l : ℕ) * θ - z|
        ≤ exp (-(2 * t0 ^ 2)) / 2 := by
      intro l
      have := rigidity_M42 hm p N hp hco hD hgood (Θ θ) hΘ0 hηpos hVlt (fun j => rfl) hbig l
      simpa only [hΘ, Fin.cons_succ] using this
    choose z hz using hrig
    set y : ℝ := ∑ l : Fin m, (t l : ℝ) * ((M : ℝ) ^ (l : ℕ) * θ - z l) with hy
    have hyabs : |y| ≤ 1 / 10 := by
      have h2 : |y| ≤ (∑ l : Fin m, |(t l : ℝ)|) * (exp (-(2 * t0 ^ 2)) / 2) := by
        rw [hy, sum_mul]
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun l _ => ?_))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz l) (abs_nonneg _)
      have h3 := le_trans h2 (mul_le_mul_of_nonneg_right ht (by positivity))
      refine le_trans h3 ?_
      have e1 : exp (t0 ^ 2) * (exp (-(2 * t0 ^ 2)) / 2) = exp (-(t0 ^ 2)) / 2 := by
        rw [mul_div_assoc', ← exp_add]; congr 2; ring
      rw [e1]
      have h4 : exp (-(t0 ^ 2)) ≤ 1 / 5 := by
        have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have h5 : (5 : ℝ) ≤ exp (t0 ^ 2) := by
          have h6 := exp_le_exp.mpr hgood.ht5
          rw [exp_log (by positivity)] at h6
          linarith
        rw [exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h5
      linarith
    have hcos : Real.cos (2 * π * ((enc M t : ℤ) * θ)) = Real.cos (2 * π * y) := by
      have e1 : ((enc M t : ℤ) : ℝ) * θ = y + ((∑ l : Fin m, t l * z l : ℤ) : ℝ) := by
        rw [hy, enc]
        push_cast
        rw [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl (fun l _ => by ring)
      have : 2 * π * (((enc M t : ℤ) : ℝ) * θ)
          = 2 * π * y + ((∑ l : Fin m, t l * z l : ℤ) : ℝ) * (2 * π) := by
        rw [e1]; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [hcos]
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
    have h6 : |2 * π * y| ≤ 0.63 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have := mul_le_mul_of_nonneg_left hyabs (show (0 : ℝ) ≤ 2 * π by positivity)
      have hpi : π < 3.15 := pi_lt_d2
      linarith
    have h7 : (2 * π * y) ^ 2 ≤ 0.63 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h6 2
    linarith [show (0.63 : ℝ) ^ 2 ≤ 0.4 by norm_num]
  have hnum : 2 * η ^ 2 * (1 / (W.card : ℝ)) < (4 / 5) / (((16 * X + 1) ^ m : ℕ) : ℝ) := by
    rw [hη2]
    have hXm : (0 : ℝ) < (X : ℝ) ^ m := pow_pos hXpos m
    have e1 : 1 / (W.card : ℝ) ≤ K / (X : ℝ) ^ m := by
      rw [div_le_div_iff₀ hWpos hXm, one_mul]; exact hW
    have e2 := mul_le_mul_of_nonneg_left e1
      (show (0 : ℝ) ≤ 2 * (1 / (5 * 17 ^ m * K)) by positivity)
    have e3 : 2 * (1 / (5 * 17 ^ m * K)) * (K / (X : ℝ) ^ m) = (2 / 5) / (17 * (X : ℝ)) ^ m := by
      rw [mul_pow]; field_simp
    refine lt_of_le_of_lt (le_trans e2 (le_of_eq e3)) ?_
    have e4 : (((16 * X + 1) ^ m : ℕ) : ℝ) ≤ (17 * (X : ℝ)) ^ m := by
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have : (1 : ℝ) ≤ X := by exact_mod_cast hX1
      linarith
    have e5 : (0 : ℝ) < (((16 * X + 1) ^ m : ℕ) : ℝ) := by positivity
    have e6 : (0 : ℝ) < (17 * (X : ℝ)) ^ m := by positivity
    rw [div_lt_div_iff₀ e6 e5]
    linarith
  obtain ⟨i1, m1, i2, m2, i3, m3, i4, m4, hsum⟩ :=
    exists_four I' G (enc M t) R ((16 * X + 1) ^ m) η (1 / W.card) hIne hR hcoll hsupp hspec hnum
  have hvec : ∀ l, (g i1 l - g i2 l) + (g i3 l - g i4 l) = t l := by
    have h2 : enc M (((g i1 - g i2) + (g i3 - g i4)) - t) = 0 := by
      rw [enc_sub, enc_add, enc_sub, enc_sub]
      simp only [hG] at hsum
      omega
    have h3 := enc_eq_zero _ (fun l => by
      have a := hdiffbox _ m1 _ m2 l
      have b := hdiffbox _ m3 _ m4 l
      have c := htle l
      rw [Pi.sub_apply] at a b
      rw [abs_le] at a b
      have c' := abs_le.mp c
      have d' := abs_le.mp (le_refl |t l|)
      rw [abs_lt]
      simp only [Pi.sub_apply, Pi.add_apply]
      rcases abs_cases (t l) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega) h2
    intro l
    have := congrFun h3 l
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this
    omega
  set Pf : (Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ) → ℤ :=
    fun x => u x.1 + value (p 0) (x.2 0) with hPf
  set Qf : Fin m → (Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ) → ℤ :=
    fun l x => u x.1 - x.1 l + value (p l.succ) (x.2 l.succ) with hQf
  have hPQ : ∀ x l, g x l = Pf x - Qf l x := by
    intro x l
    simp only [hg, hPf, hQf]; ring
  have sP : ∀ x ∈ I', Small (p 0) (r + 1 / D) (Pf x) := fun x hx =>
    (h0 _ (hmem x hx).1).add (small_value (hp 0) hD ((hmem x hx).2 0))
  have sQ : ∀ l, ∀ x ∈ I', Small (p l.succ) (r + 1 / D) (Qf l x) := fun l x hx =>
    (h1 _ (hmem x hx).1 l).add (small_value (hp l.succ) hD ((hmem x hx).2 l.succ))
  have e4 : 4 * (r + 1 / (D : ℝ))
      = ((r + 1 / D) + (r + 1 / D)) + ((r + 1 / D) + (r + 1 / D)) := by ring
  refine ⟨(Pf i1 - Pf i2) + (Pf i3 - Pf i4), ?_, ?_, ?_⟩
  · have bound : ∀ x ∈ I', |Pf x| ≤ 2 * (X : ℤ) := by
      intro x hx
      have a1 := huX _ (hmem x hx).1
      have a2 := hv 0 _ ((hmem x hx).2 0)
      have := abs_add_le (u x.1) (value (p 0) (x.2 0))
      simp only [hPf]; omega
    have b1 := bound _ m1
    have b2 := bound _ m2
    have b3 := bound _ m3
    have b4 := bound _ m4
    rw [abs_le] at b1 b2 b3 b4
    rw [abs_le]; omega
  · rw [e4]
    exact ((sP _ m1).sub (sP _ m2)).add ((sP _ m3).sub (sP _ m4))
  · intro l
    have hk : (Pf i1 - Pf i2) + (Pf i3 - Pf i4) - t l
        = (Qf l i1 - Qf l i2) + (Qf l i3 - Qf l i4) := by
      have h2 := hvec l
      rw [hPQ i1, hPQ i2, hPQ i3, hPQ i4] at h2
      omega
    rw [e4, hk]
    exact ((sQ l _ m1).sub (sQ l _ m2)).add ((sQ l _ m3).sub (sQ l _ m4))

/-! ## Diagonal density -/

/-- The ratio of the windows: the root `lam ∈ (1, 2)` of `∑_{j<s} lam^j = lam^s`, `s ≥ 2`. -/
lemma exists_root {s : ℕ} (hs : 2 ≤ s) :
    ∃ lam : ℝ, 1 < lam ∧ lam < 2 ∧ ∑ j ∈ range s, lam ^ j = lam ^ s := by
  set f : ℝ → ℝ := fun x => x ^ s - ∑ j ∈ range s, x ^ j with hf
  have hcont : ContinuousOn f (Set.Icc 1 2) := by
    rw [hf]; fun_prop
  have h1 : f 1 < 0 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    simp only [hf, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    linarith
  have h2 : 0 < f 2 := by
    have h := geom_sum_mul (2 : ℝ) s
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    rw [e, mul_one] at h
    simp only [hf, h]
    linarith
  obtain ⟨lam, hl, h0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont
    (show (0 : ℝ) ∈ Set.Ioo (f 1) (f 2) from ⟨h1, h2⟩)
  refine ⟨lam, hl.1, hl.2, ?_⟩
  simp only [hf] at h0
  linarith

set_option maxHeartbeats 800000 in
/-- **Diagonal density from sparser sets of shifts than with common windows.** -/
theorem diagonal_of_sparse_M42 {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) {lam : ℝ} (hlam : 1 < lam)
    (hroot : ∑ j ∈ range (m + 1), lam ^ j = lam ^ (m + 1))
    (H : ∀ D : ℕ, 1 ≤ D → ∃ γ : ℝ, γ * (12 * (D : ℝ) ^ 2 * log lam) < 1 ∧
      ∀ X0 : ℕ, ∃ X : ℕ, X0 ≤ X ∧ ∃ (W : Finset (Fin m → ℤ)) (u : (Fin m → ℤ) → ℤ),
        (X : ℝ) ^ m ≤ (log X) ^ γ * W.card ∧ (∀ w ∈ W, ∀ i, |w i| ≤ 2 * (X : ℤ)) ∧
        (∀ w ∈ W, |u w| ≤ (X : ℤ)) ∧ (∀ w ∈ W, Small (p 0) (1 / D) (u w)) ∧
        (∀ w ∈ W, ∀ i : Fin m, Small (p i.succ) (1 / D) (u w - w i)))
    (b : Fin (m + 1) → ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℤ, ∀ j, Small (p j) ε (z - b j) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 8 / ε < D := exists_nat_gt _
  have hDpos : (0 : ℝ) < D := lt_trans (by positivity) hD
  have hD1 : 1 ≤ D := by
    have : 0 < D := by exact_mod_cast hDpos
    omega
  have hrad : 4 * (1 / (D : ℝ) + 1 / D) < ε := by
    have h1 : 8 < (D : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hD
    have e : 4 * (1 / (D : ℝ) + 1 / D) = 8 / D := by ring
    rw [e, div_lt_iff₀ hDpos]; linarith
  obtain ⟨γ0, hγ0, Hs⟩ := H D hD1
  set t : Fin m → ℤ := fun i => b i.succ - b 0 with ht
  -- the constants
  have hlam0 : 0 < lam := by linarith
  set a : ℝ := sqrt lam with ha
  have ha2 : a ^ 2 = lam := sq_sqrt hlam0.le
  have ha1 : 1 < a := by
    rw [ha, lt_sqrt (by norm_num)]; linarith
  have ha0 : 0 < a := by linarith
  have hchar : ∑ j ∈ range (m + 1), a ^ (2 * j) = a ^ (2 * (m + 1)) := by
    simp only [pow_mul, ha2]
    exact hroot
  have hAb : a ^ (m + 1) < Asum a (m + 1) := pow_lt_Asum (by omega) ha1 hchar
  have hAs : 0 < Asum a (m + 1) + a ^ (m + 1) := by
    have : 0 < a ^ (m + 1) := pow_pos ha0 _
    linarith
  have hlp : ∀ j, 0 < log (p j : ℝ) := fun j => log_pos' (hp j)
  set c : ℝ := ∑ j, sqrt (log (p j)) with hc
  have hcj : ∀ j, sqrt (log (p j)) ≤ c := fun j =>
    single_le_sum (f := fun j => sqrt (log (p j))) (fun _ _ => sqrt_nonneg _) (mem_univ j)
  have hc0 : 0 < c := lt_of_lt_of_le (sqrt_pos.mpr (hlp 0)) (hcj 0)
  set C : ℝ := cC a c (m + 1) with hC
  have hC0 : 0 ≤ C := div_nonneg (mul_nonneg (by linarith) hAs.le) (by linarith)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have e1 : 0 ≤ log (5 * m) := log_nonneg (by linarith)
  have e2 : 0 ≤ ∑ j, log (2 * D) ^ 2 / (4 * log (p j : ℝ)) :=
    sum_nonneg (fun j _ => by have := hlp j; positivity)
  have e3 : 0 ≤ ∑ i, |(t i : ℝ)| := sum_nonneg (fun _ _ => abs_nonneg _)
  have e4 : 0 ≤ 2 * c / (a - 1) := div_nonneg (by linarith) (by linarith)
  set E : ℝ := (1 + log ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * (C - c) ^ 2)
    / (2 * c * (Asum a (m + 1) + a ^ (m + 1))) with hE
  have hden : 0 < 2 * c * (Asum a (m + 1) + a ^ (m + 1)) := mul_pos (by linarith) hAs
  have e5 : 0 ≤ E := by
    have : 0 ≤ log ((m + 1 : ℕ) : ℝ) := log_natCast_nonneg _
    exact div_nonneg (by positivity) hden.le
  set t0 : ℝ := c + log (5 * m) + (∑ j, log (2 * D) ^ 2 / (4 * log (p j : ℝ)))
    + (∑ i, |(t i : ℝ)|) + 2 * c / (a - 1) + E + 1 with ht0def
  have ht01 : 1 ≤ t0 := by rw [ht0def]; linarith
  have ht0t : t0 ≤ t0 ^ 2 := by
    have := le_mul_of_one_le_left (show 0 ≤ t0 by linarith) ht01
    rw [sq]; exact this
  have hg : Good m D p a c t0 := by
    refine ⟨ha1, hchar, hc0, hcj, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht0def]; linarith
    · refine le_trans ?_ ht0t
      rw [ht0def]; linarith
    · intro j
      have h1 : log (2 * D) ^ 2 / (4 * log (p j : ℝ)) ≤ t0 := by
        have h2 := single_le_sum (f := fun j => log (2 * D) ^ 2 / (4 * log (p j : ℝ)))
          (fun j _ => by have := hlp j; positivity) (mem_univ j)
        rw [ht0def]; linarith
      have h3 := le_trans h1 ht0t
      rw [div_le_iff₀ (by have := hlp j; positivity)] at h3
      linarith
    · have h1 : 2 * c / (a - 1) ≤ t0 + C := by rw [ht0def]; linarith
      rw [div_le_iff₀ (by linarith)] at h1
      rw [← hC]; linarith
    · have h1 : E ≤ t0 + C := by rw [ht0def]; linarith
      rw [hE, div_le_iff₀ hden] at h1
      unfold margin
      rw [← hC]
      have e : (t0 + C) * (2 * c * (Asum a (m + 1) + a ^ (m + 1)))
          = 2 * (t0 + C) * c * (Asum a (m + 1) + a ^ (m + 1)) := by ring
      rw [e] at h1
      have := sq_nonneg (C + c)
      linarith
  have htexp : ∑ i, |(t i : ℝ)| ≤ exp (t0 ^ 2) := by
    have h1 : ∑ i, |(t i : ℝ)| ≤ t0 := by rw [ht0def]; linarith
    have h2 := add_one_le_exp (t0 ^ 2)
    linarith
  -- the height
  set L : ℝ := log lam with hL
  have hL0 : 0 < L := log_pos hlam
  set γ : ℝ := max γ0 0 with hγ
  have hγnn : 0 ≤ γ := le_max_right _ _
  set θ : ℝ := γ * (12 * (D : ℝ) ^ 2 * L) with hθ
  have hθ1 : θ < 1 := by
    rcases le_total γ0 0 with h | h
    · rw [hθ, hγ, max_eq_right h, zero_mul]; exact one_pos
    · rw [hθ, hγ, max_eq_left h]; exact hγ0
  set T : ℝ := t0 + C with hT
  have hT0 : 0 < T := by rw [hT]; linarith
  set c1 : ℝ := log (5 * 17 ^ m) with hc1
  have hc1nn : 0 ≤ c1 := by
    refine log_nonneg ?_
    have : (1 : ℝ) ≤ 17 ^ m := one_le_pow₀ (by norm_num)
    linarith
  set C' : ℝ := exp (L * (12 * (D : ℝ) ^ 2 * c1 + ((m + 1 : ℕ) : ℝ))) * T ^ 2 with hC'
  have hC'pos : 0 < C' := mul_pos (exp_pos _) (pow_pos hT0 2)
  set U : ℝ := max 1 (C' ^ (1 / (1 - θ))) with hU
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℕ, exp U < X0 := exists_nat_gt _
  obtain ⟨X, hXX0, W, u, hW, hbox, huX, h0, h1⟩ := Hs X0
  have hXexp : exp U < X := lt_of_lt_of_le hX0 (by exact_mod_cast hXX0)
  have hXpos : (0 : ℝ) < X := lt_trans (exp_pos _) hXexp
  have hlogX : U < log X := by
    have := log_lt_log (exp_pos _) hXexp
    rwa [log_exp] at this
  have hlog1 : 1 ≤ log X := le_trans (le_max_left _ _) hlogX.le
  have hlogpos : 0 < log (X : ℝ) := by linarith
  set K : ℝ := (log X) ^ γ with hK
  have hK1 : 1 ≤ K := one_le_rpow hlog1 hγnn
  have hWK : (X : ℝ) ^ m ≤ K * W.card := by
    refine le_trans hW (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  set V : ℕ := ⌊12 * (D : ℝ) ^ 2 * log (5 * 17 ^ m * K)⌋₊ with hV
  have hfit : exp (bd a c t0 (m + 1) (V + (m + 1)) ^ 2) ≤ X := by
    rw [← exp_log hXpos]
    apply exp_le_exp.mpr
    have hKpos : 0 < K := by linarith
    have hlogK : log (5 * 17 ^ m * K) = c1 + γ * log (log X) := by
      rw [log_mul (by positivity) hKpos.ne', hK, log_rpow hlogpos]
    have hVle : (V : ℝ) ≤ 12 * (D : ℝ) ^ 2 * (c1 + γ * log (log X)) := by
      rw [← hlogK, hV]
      refine Nat.floor_le (mul_nonneg (by positivity) (log_nonneg ?_))
      have h17 : (1 : ℝ) ≤ 17 ^ m := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ 5 * 17 ^ m := by linarith
      exact one_le_mul_of_one_le_of_one_le this hK1
    have hbd : bd a c t0 (m + 1) (V + (m + 1)) = a ^ (V + (m + 1)) * T - C := rfl
    have hbd0 : 0 ≤ bd a c t0 (m + 1) (V + (m + 1)) := by
      have h3 := le_mul_of_one_le_left hT0.le (one_le_pow₀ ha1.le : 1 ≤ a ^ (V + (m + 1)))
      rw [hbd]
      have : C ≤ T := by rw [hT]; linarith
      linarith
    have hsq : bd a c t0 (m + 1) (V + (m + 1)) ^ 2 ≤ lam ^ (V + (m + 1)) * T ^ 2 := by
      have h2 : bd a c t0 (m + 1) (V + (m + 1)) ≤ a ^ (V + (m + 1)) * T := by
        rw [hbd]; linarith
      have h3 := pow_le_pow_left₀ hbd0 h2 2
      have e : (a ^ (V + (m + 1)) * T) ^ 2 = lam ^ (V + (m + 1)) * T ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (V + (m + 1)) 2, pow_mul, ha2]
      rwa [e] at h3
    have hpow : lam ^ (V + (m + 1)) * T ^ 2 ≤ C' * (log X) ^ θ := by
      have e1 : lam ^ (V + (m + 1)) = exp (L * ((V : ℝ) + ((m + 1 : ℕ) : ℝ))) := by
        have : exp (((V + (m + 1) : ℕ) : ℝ) * L) = lam ^ (V + (m + 1)) := by
          rw [exp_nat_mul, hL, exp_log hlam0]
        rw [← this]
        congr 1; push_cast; ring
      have e2 : C' * (log X) ^ θ
          = exp (L * (12 * (D : ℝ) ^ 2 * c1 + ((m + 1 : ℕ) : ℝ)) + log (log X) * θ) * T ^ 2 := by
        rw [hC', rpow_def_of_pos hlogpos, exp_add]; ring
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hVle hL0.le
      have e3 : L * (12 * (D : ℝ) ^ 2 * c1 + ((m + 1 : ℕ) : ℝ)) + log (log X) * θ
          = L * (12 * (D : ℝ) ^ 2 * (c1 + γ * log (log X))) + L * ((m + 1 : ℕ) : ℝ) := by
        rw [hθ]; ring
      rw [e3, mul_add]
      exact add_le_add h2 le_rfl
    have hfin : C' ≤ (log X) ^ (1 - θ) := by
      have h1θ : 0 < 1 - θ := by linarith
      have h2 : C' ^ (1 / (1 - θ)) ≤ log X := le_trans (le_max_right _ _) hlogX.le
      have h3 := rpow_le_rpow (rpow_nonneg hC'pos.le _) h2 h1θ.le
      rwa [← rpow_mul hC'pos.le, one_div_mul_cancel h1θ.ne', rpow_one] at h3
    have hsplit : (log X) ^ θ * (log X) ^ (1 - θ) = log X := by
      rw [← rpow_add hlogpos]
      have : θ + (1 - θ) = 1 := by ring
      rw [this, rpow_one]
    calc bd a c t0 (m + 1) (V + (m + 1)) ^ 2
        ≤ C' * (log X) ^ θ := le_trans hsq hpow
      _ = (log X) ^ θ * C' := by ring
      _ ≤ (log X) ^ θ * (log X) ^ (1 - θ) :=
          mul_le_mul_of_nonneg_left hfin (rpow_nonneg hlogpos.le _)
      _ = log X := hsplit
  obtain ⟨k, _, hk0, hk1⟩ := witness_of_density_M42 hm p hp hco hD1 hK1 hg hV hfit W hWK hbox
    u huX h0 h1 t htexp
  refine ⟨k + b 0, fun j => ?_⟩
  have weaken : ∀ (q : ℕ) (x : ℤ), Small q (4 * (1 / (D : ℝ) + 1 / D)) x → Small q ε x :=
    fun q x h n => lt_trans (h n) hrad
  refine Fin.cases ?_ (fun i => ?_) j
  · have : k + b 0 - b 0 = k := by ring
    rw [this]; exact weaken _ _ hk0
  · have : k + b 0 - b i.succ = k - t i := by simp only [ht]; ring
    rw [this]; exact weaken _ _ (hk1 i)

end ThreePrimesStaggerM42
