import LeanCheck.ThreePrimesLinesM19

/-!
# Counting small triples, third part (diagonal density for three bases, Sections 6.4 and 6.6)

Contents: Proposition 6.15 (`block_bound`, `prefix_bound`), Lemma 6.19 (`cutoffs`) and
Proposition 6.20 (`indep_count`).
-/

namespace ThreePrimesIndepM20

open Real Filter Topology ThreePrimesCountsM18 ThreePrimesLinesM19

variable (P : Logs)

lemma alpha_zero : alpha P 0 = 1 := by
  unfold alpha
  exact div_self (sqrt_pos.mpr (l_pos P 0)).ne'

/-- A linear form in two square roots of logarithms is not very small. -/
lemma twoLog_sqrt : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ i j : Fin 3, i ≠ j → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
    ∀ H : ℝ, 1 ≤ H → |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H →
      c / H ^ (2 * K + 1) ≤ |a * sqrt (P.l i) - b * sqrt (P.l j)| := by
  obtain ⟨c0, hc0, K, htwo⟩ := P.twoLog
  set s : ℝ := sqrt (P.l 2) with hs
  have hspos : 0 < s := sqrt_pos.mpr (l_pos P 2)
  refine ⟨c0 / (2 * s), by positivity, K, fun i j hij a b hab H hH ha hb => ?_⟩
  have hHpos : 0 < H := lt_of_lt_of_le one_pos hH
  have hsq : ∀ x : ℤ, |(x:ℝ)| ≤ H → |((x ^ 2 : ℤ) : ℝ)| ≤ H ^ 2 := by
    intro x hx
    push_cast
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hab2 : a ^ 2 ≠ 0 ∨ b ^ 2 ≠ 0 :=
    hab.imp (fun h => pow_ne_zero 2 h) (fun h => pow_ne_zero 2 h)
  have h := htwo i j hij _ _ hab2 (H ^ 2) (hsq a ha) (hsq b hb)
  have hfac : ((a ^ 2 : ℤ) : ℝ) * P.l i - ((b ^ 2 : ℤ) : ℝ) * P.l j
      = (a * sqrt (P.l i) - b * sqrt (P.l j)) * (a * sqrt (P.l i) + b * sqrt (P.l j)) := by
    have e1 := sq_sqrt (l_pos P i).le
    have e2 := sq_sqrt (l_pos P j).le
    push_cast
    linear_combination (-(a:ℝ) ^ 2) * e1 + (b:ℝ) ^ 2 * e2
  rw [hfac, abs_mul] at h
  have hsum : |a * sqrt (P.l i) + b * sqrt (P.l j)| ≤ 2 * s * H := by
    have term : ∀ (x : ℤ) (k : Fin 3), |(x:ℝ)| ≤ H → |(x:ℝ) * sqrt (P.l k)| ≤ H * s := by
      intro x k hx
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul hx (sqrt_le_sqrt (two_le_l P k)) (sqrt_nonneg _) hHpos.le
    refine le_trans (abs_add_le _ _) ?_
    have t1 := term a i ha
    have t2 := term b j hb
    linarith
  have h2 : c0 / (H ^ 2) ^ K ≤ |a * sqrt (P.l i) - b * sqrt (P.l j)| * (2 * s * H) :=
    le_trans h (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
  have e : c0 / (2 * s) / H ^ (2 * K + 1) = (c0 / (H ^ 2) ^ K) / (2 * s * H) := by
    rw [pow_succ, pow_mul]
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  exact h2

/-- The determinant of three level vectors in terms of their deviations. -/
lemma det_dev (α1 α2 x0 x1 x2 y0 y1 y2 w0 w1 w2 : ℝ) :
    x0 * (y1 * w2 - w1 * y2) - y0 * (x1 * w2 - w1 * x2) + w0 * (x1 * y2 - y1 * x2)
      = x0 * ((y1 - α1 * y0) * (w2 - α2 * w0) - (w1 - α1 * w0) * (y2 - α2 * y0))
        - y0 * ((x1 - α1 * x0) * (w2 - α2 * w0) - (w1 - α1 * w0) * (x2 - α2 * x0))
        + w0 * ((x1 - α1 * x0) * (y2 - α2 * y0) - (y1 - α1 * y0) * (x2 - α2 * x0)) := by
  ring

/-! ### Proposition 6.15 -/

set_option maxHeartbeats 2000000 in
theorem block_bound (B : ℕ) : ∃ T M : ℕ, ∀ N : ℕ, T ≤ N → ∀ S : Finset (Fin 3 → ℕ),
    (∀ z ∈ S, Late T z ∧ Small P B z ∧ N ≤ z 0 ∧ z 0 < 2 * N) → S.card ≤ M := by
  obtain ⟨T1, C, hC, hbl⟩ := block_levels P B
  obtain ⟨T2, ML, hline⟩ := line_bound P B
  obtain ⟨cs, hcs, K, htwo⟩ := twoLog_sqrt P
  set a2 : ℝ := alpha P 2 with ha2def
  have ha2 : 0 < a2 := alpha_pos P 2
  set s0 : ℝ := sqrt (P.l 0) with hs0
  have hs0pos : 0 < s0 := sqrt_pos.mpr (l_pos P 0)
  set s2 : ℝ := sqrt (P.l 2) with hs2
  have hs2pos : 0 < s2 := sqrt_pos.mpr (l_pos P 2)
  set C1 : ℝ := log (4 * B) / (a2 / 2 * 0.8 * 0.8) with hC1
  set D : ℕ := ⌈12 * |C1|⌉₊ with hD
  set M1 : ℕ := ML + (D + 1) * (2 * D + 1) with hM1
  set e2 : ℝ := cs * s0 / (s2 * (16 * C + 1) ^ (2 * K + 1) * (2 * C ^ 2 + 1)) with he2
  have he2pos : 0 < e2 := by rw [he2]; positivity
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ log (2 * x) ^ 1 ≤ 1 / (16 * C + 16) * x ∧
      log (2 * x) ^ 2 ≤ 1 / (24 * C ^ 2 + 24) * x ∧
      log (2 * x) ^ (2 * K + 3) ≤ e2 / 2 * x ∧ 1 ≤ log (2 * x) ∧
      C * log (2 * x) / x ≤ a2 / 2 ∧ s2 < x := by
    have h1 := log_pow_small 1 (ε := 1 / (16 * C + 16)) (by positivity)
    have h2 := log_pow_small 2 (ε := 1 / (24 * C ^ 2 + 24)) (by positivity)
    have h3 := log_pow_small (2 * K + 3) (ε := e2 / 2) (by positivity)
    have h4 : ∀ᶠ x : ℝ in atTop, 1 ≤ log (2 * x) :=
      (tendsto_log_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
        tendsto_id)).eventually (eventually_ge_atTop 1)
    have h5 := log_pow_small 1 (ε := a2 / 2 / (C + 1)) (by positivity)
    filter_upwards [eventually_ge_atTop (1:ℝ), h1, h2, h3, h4, h5, eventually_gt_atTop s2]
      with x b1 b2 b3 b4 b5 b6 b7
    have hx0 : 0 < x := lt_of_lt_of_le one_pos b1
    refine ⟨b1, b2, b3, b4, b5, ?_, b7⟩
    rw [pow_one] at b6
    rw [div_le_iff₀ hx0]
    have h7 := mul_le_mul_of_nonneg_left b6 (show 0 ≤ C + 1 by linarith)
    have e : (C + 1) * (a2 / 2 / (C + 1) * x) = a2 / 2 * x := by
      have : C + 1 ≠ 0 := by linarith
      field_simp
    rw [e] at h7
    have : 0 ≤ log (2 * x) := le_trans zero_le_one b5
    linarith
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  set T : ℕ := max T1 (max T2 (⌈x0⌉₊ + 1)) with hT
  refine ⟨T, 6 * M1, fun N hN S hS => ?_⟩
  have hNx : x0 ≤ (N:ℝ) := by
    have h1 : x0 ≤ (⌈x0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈x0⌉₊ + 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have h3 : (⌈x0⌉₊ : ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hx0 _ hNx
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le one_pos f1
  set lg : ℝ := log (2 * N) with hlg
  have hlg0 : 0 ≤ lg := le_trans zero_le_one f5
  set δN : ℝ := C * lg / N with hδN
  have hδN0 : 0 ≤ δN := div_nonneg (mul_nonneg hC hlg0) hNpos.le
  have hND : (N:ℝ) * δN = C * lg := by rw [hδN]; field_simp
  have hNT1 : T1 ≤ N := le_trans (le_max_left _ _) hN
  have hNT2 : T2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h16 : 16 * C * lg < N := by
    rw [pow_one] at f2
    have h1 := mul_le_mul_of_nonneg_left f2 (show 0 ≤ 16 * C + 16 by linarith)
    have e : (16 * C + 16) * (1 / (16 * C + 16) * (N:ℝ)) = N := by
      have : 16 * C + 16 ≠ 0 := by linarith
      field_simp
    rw [e] at h1
    linarith
  have hδ1 : δN ≤ 1 := by
    rw [hδN, div_le_one hNpos]
    have : 0 ≤ C * lg := mul_nonneg hC hlg0
    linarith
  have hmem : ∀ z ∈ S, ∀ σ a b c, Res P B z σ a b c →
      (∀ i, |(z i : ℝ) - alpha P i * z 0| ≤ δN) ∧ (N:ℝ) ≤ z 0 ∧ (z 0 : ℝ) ≤ 2 * N ∧
      (∀ i, z i ≤ 2 * N) ∧ XX P z σ ≤ log (4 * B) := by
    intro z hz σ a b c h
    obtain ⟨hlate, -, h1, h2⟩ := hS z hz
    have hl1 : Late T1 z := fun i => le_trans (le_max_left _ _) (hlate i)
    obtain ⟨d1, -, d3, d4⟩ := hbl N hNT1 z σ a b c hl1 h h1 h2
    exact ⟨d1, by exact_mod_cast h1, by exact_mod_cast h2.le, d3, d4⟩
  have hdev : ∀ z ∈ S, (∀ i, |(z i : ℝ) - alpha P i * z 0| ≤ δN) ∧ (N:ℝ) ≤ z 0 ∧
      (z 0 : ℝ) ≤ 2 * N := by
    intro z hz
    obtain ⟨σ, a, b, c, h⟩ := (hS z hz).2.1
    obtain ⟨d1, d2, d3, -, -⟩ := hmem z hz σ a b c h
    exact ⟨d1, d2, d3⟩
  -- any three level vectors of the block are linearly dependent
  have hdet : ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S,
      (x 0 : ℤ) * ((y 1 : ℤ) * w 2 - (w 1 : ℤ) * y 2) - (y 0 : ℤ) * ((x 1 : ℤ) * w 2 - (w 1 : ℤ) * x 2)
        + (w 0 : ℤ) * ((x 1 : ℤ) * y 2 - (y 1 : ℤ) * x 2) = 0 := by
    intro x hx y hy w hw
    obtain ⟨vx, -, ux⟩ := hdev x hx
    obtain ⟨vy, -, uy⟩ := hdev y hy
    obtain ⟨vw, -, uw⟩ := hdev w hw
    set d : ℤ := (x 0 : ℤ) * ((y 1 : ℤ) * w 2 - (w 1 : ℤ) * y 2)
      - (y 0 : ℤ) * ((x 1 : ℤ) * w 2 - (w 1 : ℤ) * x 2)
      + (w 0 : ℤ) * ((x 1 : ℤ) * y 2 - (y 1 : ℤ) * x 2) with hd
    have hsmall : |(d:ℝ)| < 1 := by
      have e : (d:ℝ) = (x 0 : ℝ) * ((y 1 : ℝ) * w 2 - (w 1 : ℝ) * y 2)
          - (y 0 : ℝ) * ((x 1 : ℝ) * w 2 - (w 1 : ℝ) * x 2)
          + (w 0 : ℝ) * ((x 1 : ℝ) * y 2 - (y 1 : ℝ) * x 2) := by
        rw [hd]; push_cast; ring
      rw [e, det_dev (alpha P 1) (alpha P 2)]
      have minor : ∀ u1 u2 v1 v2 : ℝ, |u1| ≤ δN → |u2| ≤ δN → |v1| ≤ δN → |v2| ≤ δN →
          |u1 * v2 - v1 * u2| ≤ 2 * δN ^ 2 := by
        intro u1 u2 v1 v2 a b c d
        have h1 : |u1 * v2| ≤ δN * δN := by rw [abs_mul]; exact mul_le_mul a d (abs_nonneg _) hδN0
        have h2 : |v1 * u2| ≤ δN * δN := by rw [abs_mul]; exact mul_le_mul c b (abs_nonneg _) hδN0
        refine le_trans (abs_sub _ _) ?_
        rw [sq]; linarith
      have term : ∀ n m : ℝ, 0 ≤ n → n ≤ 2 * N → |m| ≤ 2 * δN ^ 2 → |n * m| ≤ 4 * N * δN ^ 2 := by
        intro n m h0 h1 h2
        rw [abs_mul, abs_of_nonneg h0]
        have h3 := mul_le_mul h1 h2 (abs_nonneg _) (show (0:ℝ) ≤ 2 * N by positivity)
        have e : 2 * (N:ℝ) * (2 * δN ^ 2) = 4 * N * δN ^ 2 := by ring
        linarith
      have t1 := term (x 0 : ℝ) _ (Nat.cast_nonneg _) ux
        (minor _ _ _ _ (vy 1) (vy 2) (vw 1) (vw 2))
      have t2 := term (y 0 : ℝ) _ (Nat.cast_nonneg _) uy
        (minor _ _ _ _ (vx 1) (vx 2) (vw 1) (vw 2))
      have t3 := term (w 0 : ℝ) _ (Nat.cast_nonneg _) uw
        (minor _ _ _ _ (vx 1) (vx 2) (vy 1) (vy 2))
      refine lt_of_le_of_lt (le_trans (abs_add_le _ _)
        (add_le_add (le_trans (abs_sub _ _) (add_le_add t1 t2)) t3)) ?_
      have h12 : 12 * C ^ 2 * lg ^ 2 < N := by
        have h1 := mul_le_mul_of_nonneg_left f3 (show 0 ≤ 24 * C ^ 2 + 24 by positivity)
        have e : (24 * C ^ 2 + 24) * (1 / (24 * C ^ 2 + 24) * (N:ℝ)) = N := by
          have : 24 * C ^ 2 + 24 ≠ 0 := by positivity
          field_simp
        rw [e] at h1
        have : 0 ≤ C ^ 2 * lg ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith
      have e2' : 4 * (N:ℝ) * δN ^ 2 + 4 * N * δN ^ 2 + 4 * N * δN ^ 2
          = 12 * C ^ 2 * lg ^ 2 / N := by
        rw [hδN]; field_simp; ring
      rw [e2', div_lt_one hNpos]
      exact h12
    have h1 : |d| < 1 := by exact_mod_cast hsmall
    exact Int.abs_lt_one_iff.mp h1
  -- one order at a time
  have hσ : ∀ σ : Equiv.Perm (Fin 3), ∀ G : Finset (Fin 3 → ℕ), G ⊆ S →
      (∀ z ∈ G, ∃ a b c, Res P B z σ a b c) → G.card ≤ M1 := by
    intro σ G hGS hG
    by_cases hG1 : G.card ≤ 1
    · have : 1 ≤ (D + 1) * (2 * D + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      omega
    obtain ⟨z1, hz1, z2, hz2, h12⟩ := Finset.one_lt_card.mp (not_le.mp hG1)
    set d : (Fin 3 → ℕ) → Fin 3 → ℤ := fun z i => (z i : ℤ) - z1 i with hd
    by_cases hcol : ∀ x ∈ G, ∀ y ∈ G, ∀ i j : Fin 3, d x i * d y j = d x j * d y i
    · -- all on one affine line
      set v : Fin 3 → ℤ := d z2 with hv
      have hv0 : v ≠ 0 := by
        intro h
        apply h12
        funext i
        have := congrFun h i
        simp only [hv, hd, Pi.zero_apply] at this
        omega
      set g : ℤ := Finset.univ.gcd v with hg
      have hg0 : g ≠ 0 := by
        intro h
        rw [hg, Finset.gcd_eq_zero_iff] at h
        exact hv0 (funext fun i => h i (Finset.mem_univ i))
      obtain ⟨w, hw, hw1⟩ := Finset.extract_gcd v (Finset.univ_nonempty (α := Fin 3))
      have hvw : ∀ i, v i = g * w i := fun i => hw i (Finset.mem_univ i)
      -- Bezout for the primitive direction
      obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℤ, ∑ i, c i * w i = 1 := by
        obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset (Fin 3)) w
        refine ⟨c, ?_⟩
        rw [hw1] at hc
        rw [hc]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      set k : (Fin 3 → ℕ) → ℤ := fun x => ∑ i, c i * d x i with hk
      have hline' : ∀ x ∈ G, ∀ i, d x i = k x * w i := by
        intro x hx i
        have hpar : ∀ j, d x i * w j = d x j * w i := by
          intro j
          have h := hcol x hx z2 hz2 i j
          rw [← hv, hvw, hvw] at h
          apply mul_left_cancel₀ hg0
          linear_combination h
        calc d x i = d x i * ∑ j, c j * w j := by rw [hc, mul_one]
          _ = ∑ j, c j * (d x i * w j) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j, c j * (d x j * w i) := Finset.sum_congr rfl fun j _ => by rw [hpar j]
          _ = k x * w i := by
              rw [hk, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      have hw0 : ∃ i, w i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv0 (funext fun i => by rw [hvw, h i, mul_zero, Pi.zero_apply])
      have hinj : Set.InjOn k G := by
        intro x hx y hy hxy
        funext i
        have a := hline' x hx i
        have b := hline' y hy i
        rw [hxy, ← b] at a
        simp only [hd] at a
        omega
      have h := hline N hNT2 σ (fun i => (z1 i : ℤ)) w hw0 (G.image k) (by
        intro m hm
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hlate, -, n1, n2⟩ := hS x (hGS hx)
        refine ⟨x, fun i => ?_, fun i => ?_, n1, n2, hG x hx⟩
        · have := hline' x hx i
          simp only [hd] at this
          linear_combination this
        · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hlate i))
      rw [Finset.card_image_of_injOn hinj] at h
      omega
    · -- not on a line: the vectors span a plane
      push Not at hcol
      obtain ⟨x, hx, y, hy, i0, j0, hxy⟩ := hcol
      -- two independent vectors give the normal
      have hindep : ∃ u ∈ G, ∃ v ∈ G, ¬ (∀ i j : Fin 3, (u i : ℤ) * v j = (u j : ℤ) * v i) := by
        by_contra hcon
        push Not at hcon
        apply hxy
        have hz1pos : (0:ℤ) < (z1 0 : ℤ) := by
          have h1 := (hdev z1 (hGS hz1)).2.1
          have h2 : (0:ℝ) < (z1 0 : ℝ) := lt_of_lt_of_le hNpos h1
          exact_mod_cast h2
        have hprop : ∀ u ∈ G, ∀ i, (z1 0 : ℤ) * u i = (u 0 : ℤ) * z1 i :=
          fun u hu i => by linear_combination hcon z1 hz1 u hu 0 i
        have key : ∀ i j, (z1 0 : ℤ) ^ 2 * (d x i * d y j - d x j * d y i) = 0 := by
          intro i j
          have ex : ∀ m, (z1 0 : ℤ) * d x m = ((x 0 : ℤ) - z1 0) * z1 m := by
            intro m; simp only [hd]; linear_combination hprop x hx m
          have ey : ∀ m, (z1 0 : ℤ) * d y m = ((y 0 : ℤ) - z1 0) * z1 m := by
            intro m; simp only [hd]; linear_combination hprop y hy m
          have e : (z1 0 : ℤ) ^ 2 * (d x i * d y j - d x j * d y i)
              = ((z1 0 : ℤ) * d x i) * ((z1 0 : ℤ) * d y j)
                - ((z1 0 : ℤ) * d x j) * ((z1 0 : ℤ) * d y i) := by ring
          rw [e, ex, ex, ey, ey]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (key i0 j0)).resolve_left
          (pow_ne_zero 2 hz1pos.ne'))
      obtain ⟨u, hu, v, hv, huv⟩ := hindep
      set η0 : ℤ := (u 1 : ℤ) * v 2 - (u 2 : ℤ) * v 1 with hη0
      set η1 : ℤ := (u 2 : ℤ) * v 0 - (u 0 : ℤ) * v 2 with hη1
      set η2 : ℤ := (u 0 : ℤ) * v 1 - (u 1 : ℤ) * v 0 with hη2
      set η : Fin 3 → ℤ := ![η0, η1, η2] with hη
      have hηne : η ≠ 0 := by
        intro h
        have h0 : η0 = 0 := by simpa [hη] using congrFun h 0
        have h1 : η1 = 0 := by simpa [hη] using congrFun h 1
        have h2 : η2 = 0 := by simpa [hη] using congrFun h 2
        apply huv
        intro i j
        fin_cases i <;> fin_cases j <;> simp <;> omega
      have horth : ∀ w ∈ G, ∑ i, η i * (w i : ℤ) = 0 := by
        intro w hw
        have h := hdet u (hGS hu) v (hGS hv) w (hGS hw)
        rw [Fin.sum_univ_three]
        simp only [hη, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        rw [hη0, hη1, hη2]
        linear_combination h
      -- the size of the normal and of its pairing with the direction
      have hcross : (∀ i, |(η i : ℝ)| ≤ 16 * C * lg) ∧
          |(η 0 : ℝ) + alpha P 1 * η 1 + alpha P 2 * η 2| ≤ 2 * δN ^ 2 := by
        obtain ⟨vu, nu, mu⟩ := hdev u (hGS hu)
        obtain ⟨vv, nv, mv⟩ := hdev v (hGS hv)
        have h := cross_bounds (α1 := alpha P 1) (α2 := alpha P 2) (n := (u 0 : ℝ))
          (n' := (v 0 : ℝ)) (u1 := (u 1 : ℝ) - alpha P 1 * u 0) (u2 := (u 2 : ℝ) - alpha P 2 * u 0)
          (u1' := (v 1 : ℝ) - alpha P 1 * v 0) (u2' := (v 2 : ℝ) - alpha P 2 * v 0)
          (δ := δN) (δ' := δN) (alpha_pos P 1).le (alpha_le_one P 1) (alpha_pos P 2).le
          (alpha_le_one P 2) (le_trans f1 nu) (le_trans f1 nv) (vu 1) (vu 2) (vv 1) (vv 2) hδ1
        have r : ∀ (a x y : ℝ), a * x + (y - a * x) = y := fun a x y => by ring
        simp only [r] at h
        have e0 : (η 0 : ℝ) = (u 1 : ℝ) * v 2 - (u 2 : ℝ) * v 1 := by
          simp [hη, hη0]
        have e1 : (η 1 : ℝ) = (u 2 : ℝ) * v 0 - (u 0 : ℝ) * v 2 := by
          simp [hη, hη1]
        have e2' : (η 2 : ℝ) = (u 0 : ℝ) * v 1 - (u 1 : ℝ) * v 0 := by
          simp [hη, hη2]
        obtain ⟨b0, b1, b2, b3⟩ := h
        have hT' : 4 * ((v 0 : ℝ) * δN + (u 0 : ℝ) * δN) ≤ 16 * C * lg := by
          have h1 := mul_le_mul_of_nonneg_right mu hδN0
          have h2 := mul_le_mul_of_nonneg_right mv hδN0
          have e : 2 * (N:ℝ) * δN = 2 * (C * lg) := by rw [mul_assoc, hND]
          linarith
        constructor
        · intro i
          fin_cases i
          · show |(η 0 : ℝ)| ≤ _
            rw [e0]; exact le_trans b0 hT'
          · show |(η 1 : ℝ)| ≤ _
            rw [e1]; exact le_trans b1 hT'
          · show |(η 2 : ℝ)| ≤ _
            rw [e2']; exact le_trans b2 hT'
        · rw [e0, e1, e2', sq]
          exact b3
      obtain ⟨hηb, hηω⟩ := hcross
      -- the coordinate of the normal at the base of the third period is non-zero
      have hσne : ∀ i j : Fin 3, i ≠ j → σ i ≠ σ j := fun i j h hc => h (σ.injective hc)
      have huniv : ({σ 0, σ 1, σ 2} : Finset (Fin 3)) = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro i
        obtain ⟨m, rfl⟩ := σ.surjective i
        fin_cases m <;> simp
      have hsum : ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f (σ 0) + f (σ 1) + f (σ 2) := by
        intro f
        have h := Equiv.sum_comp σ f
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
        exact h.symm
      have hsumZ : ∀ f : Fin 3 → ℤ, ∑ i, f i = f (σ 0) + f (σ 1) + f (σ 2) := by
        intro f
        have h := Equiv.sum_comp σ f
        rw [Fin.sum_univ_three (fun i => f (σ i))] at h
        exact h.symm
      have hηs : η (σ 2) ≠ 0 := by
        intro h0
        have hpq : η (σ 0) ≠ 0 ∨ η (σ 1) ≠ 0 := by
          by_contra hcon
          rw [not_or, not_not, not_not] at hcon
          apply hηne
          funext i
          obtain ⟨m, rfl⟩ := σ.surjective i
          fin_cases m
          · exact hcon.1
          · exact hcon.2
          · exact h0
        set p := σ 0 with hp
        set q := σ 1 with hq
        set H : ℝ := 16 * C * lg + 1 with hH
        have hH1 : 1 ≤ H := by
          have : 0 ≤ C * lg := mul_nonneg hC hlg0
          rw [hH]; linarith
        have hHb : ∀ i, |(η i : ℝ)| ≤ H := fun i => le_trans (hηb i) (by rw [hH]; linarith)
        have h := htwo q p (hσne 1 0 (by decide)) (η p) (-(η q))
          (hpq.imp id (fun h => neg_ne_zero.mpr h)) H hH1 (hHb p)
          (by push_cast; rw [abs_neg]; exact hHb q)
        have hωpair : (η 0 : ℝ) + alpha P 1 * η 1 + alpha P 2 * η 2
            = s0 * ((η p : ℝ) * sqrt (P.l q) - ((-(η q) : ℤ) : ℝ) * sqrt (P.l p))
              / (sqrt (P.l p) * sqrt (P.l q)) := by
          have h1 := hsum (fun i => alpha P i * (η i : ℝ))
          simp only [alpha_zero, one_mul] at h1
          rw [h1, h0]
          push_cast
          rw [mul_zero, add_zero]
          unfold alpha
          rw [← hs0]
          have a1 := (sqrt_pos.mpr (l_pos P p)).ne'
          have a2' := (sqrt_pos.mpr (l_pos P q)).ne'
          field_simp
          ring
        have hden : sqrt (P.l p) * sqrt (P.l q) ≤ s2 * s2 :=
          mul_le_mul (sqrt_le_sqrt (two_le_l P p)) (sqrt_le_sqrt (two_le_l P q)) (sqrt_nonneg _)
            hs2pos.le
        have hdenpos : 0 < sqrt (P.l p) * sqrt (P.l q) :=
          mul_pos (sqrt_pos.mpr (l_pos P p)) (sqrt_pos.mpr (l_pos P q))
        have hlow : s0 * (cs / H ^ (2 * K + 1)) / (s2 * s2)
            ≤ |(η 0 : ℝ) + alpha P 1 * η 1 + alpha P 2 * η 2| := by
          rw [hωpair, abs_div, abs_mul, abs_of_pos hs0pos, abs_of_pos hdenpos]
          exact div_le_div₀ (mul_nonneg hs0pos.le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h hs0pos.le) hdenpos hden
        have hHlg : H ≤ (16 * C + 1) * lg := by
          rw [hH]
          have : (16 * C + 1) * lg = 16 * C * lg + lg := by ring
          linarith
        have h3 : s0 * (cs / ((16 * C + 1) * lg) ^ (2 * K + 1)) / (s2 * s2) ≤ 2 * δN ^ 2 := by
          refine le_trans (le_trans ?_ hlow) hηω
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hs0pos.le)
            (mul_nonneg hs2pos.le hs2pos.le)
          exact div_le_div_of_nonneg_left hcs.le (pow_pos (lt_of_lt_of_le one_pos hH1) _)
            (pow_le_pow_left₀ (le_trans zero_le_one hH1) hHlg _)
        -- contradiction with the size of N
        have hlgpos : 0 < lg := lt_of_lt_of_le one_pos f5
        set A : ℝ := (16 * C + 1) ^ (2 * K + 1) with hA
        have hApos : 0 < A := pow_pos (by linarith) _
        have h4 : s0 * cs * (N:ℝ) ^ 2
            ≤ 2 * C ^ 2 * lg ^ 2 * (A * lg ^ (2 * K + 1)) * (s2 * s2) := by
          have e1 : s0 * (cs / ((16 * C + 1) * lg) ^ (2 * K + 1)) / (s2 * s2)
              = s0 * cs / (A * lg ^ (2 * K + 1) * (s2 * s2)) := by
            rw [mul_pow, ← hA]; field_simp
          have e2'' : 2 * δN ^ 2 = 2 * C ^ 2 * lg ^ 2 / (N:ℝ) ^ 2 := by
            rw [hδN]; field_simp
          rw [e1, e2'', div_le_div_iff₀ (by positivity) (by positivity)] at h3
          linear_combination h3
        have h5 : e2 * (2 * C ^ 2 + 1) * (A * (s2 * s2)) ≤ s0 * cs * s2 := by
          have e : e2 * (2 * C ^ 2 + 1) * (A * (s2 * s2)) = s0 * cs * s2 := by
            rw [he2]
            have : 2 * C ^ 2 + 1 ≠ 0 := by positivity
            field_simp
          exact e.le
        have h6 : lg ^ (2 * K + 3) = lg ^ 2 * lg ^ (2 * K + 1) := by
          rw [← pow_add]; congr 1; omega
        have h7 : 2 * C ^ 2 * lg ^ 2 * (A * lg ^ (2 * K + 1)) * (s2 * s2)
            ≤ (2 * C ^ 2 + 1) * lg ^ (2 * K + 3) * (A * (s2 * s2)) := by
          have e : 2 * C ^ 2 * lg ^ 2 * (A * lg ^ (2 * K + 1)) * (s2 * s2)
              = (2 * C ^ 2) * (lg ^ (2 * K + 3) * (A * (s2 * s2))) := by rw [h6]; ring
          have e' : (2 * C ^ 2 + 1) * lg ^ (2 * K + 3) * (A * (s2 * s2))
              = (2 * C ^ 2 + 1) * (lg ^ (2 * K + 3) * (A * (s2 * s2))) := by ring
          rw [e, e']
          exact mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (pow_nonneg hlg0 _) (mul_nonneg hApos.le (mul_nonneg hs2pos.le hs2pos.le)))
        have h8 : (2 * C ^ 2 + 1) * lg ^ (2 * K + 3) * (A * (s2 * s2))
            ≤ (2 * C ^ 2 + 1) * (e2 / 2 * N) * (A * (s2 * s2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f4 (by positivity))
            (mul_nonneg hApos.le (mul_nonneg hs2pos.le hs2pos.le))
        have h9 : (2 * C ^ 2 + 1) * (e2 / 2 * N) * (A * (s2 * s2)) ≤ s0 * cs * s2 * N / 2 := by
          have h10 := mul_le_mul_of_nonneg_right h5 (show (0:ℝ) ≤ N / 2 by positivity)
          have e : (2 * C ^ 2 + 1) * (e2 / 2 * N) * (A * (s2 * s2))
              = e2 * (2 * C ^ 2 + 1) * (A * (s2 * s2)) * (N / 2) := by ring
          have e' : s0 * cs * s2 * N / 2 = s0 * cs * s2 * (N / 2) := by ring
          rw [e, e']; exact h10
        have h11 : s0 * cs * (N:ℝ) ^ 2 ≤ s0 * cs * s2 * N / 2 :=
          le_trans h4 (le_trans h7 (le_trans h8 h9))
        have h12' : (N:ℝ) ≤ s2 / 2 := by
          have h13 : (s0 * cs * N) * N ≤ (s0 * cs * N) * (s2 / 2) := by
            have e : (s0 * cs * N) * (N:ℝ) = s0 * cs * (N:ℝ) ^ 2 := by ring
            have e' : (s0 * cs * N) * (s2 / 2) = s0 * cs * s2 * N / 2 := by ring
            rw [e, e']; exact h11
          exact le_of_mul_le_mul_left h13 (mul_pos (mul_pos hs0pos hcs) hNpos)
        linarith
      -- project to the first two bases
      set p := σ 0 with hp
      set q := σ 1 with hq
      set s := σ 2 with hs
      set prj : (Fin 3 → ℕ) → ℤ × ℤ := fun w => ((w p : ℤ), (w q : ℤ)) with hprj
      have hplane : ∀ w ∈ G, η p * (w p : ℤ) + η q * (w q : ℤ) + η s * (w s : ℤ) = 0 := by
        intro w hw
        rw [← horth w hw, hsumZ (fun i => η i * (w i : ℤ))]
      have hinj : Set.InjOn prj G := by
        intro w hw w' hw' h
        have h1 : (w p : ℤ) = w' p := congrArg Prod.fst h
        have h2 : (w q : ℤ) = w' q := congrArg Prod.snd h
        have e : η s * ((w s : ℤ) - w' s) = 0 := by
          have a := hplane w hw
          have b := hplane w' hw'
          rw [h1, h2] at a
          linear_combination a - b
        have h3 : (w s : ℤ) = w' s := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hηs)
        funext i
        obtain ⟨m, rfl⟩ := σ.surjective i
        fin_cases m
        · exact_mod_cast h1
        · exact_mod_cast h2
        · exact_mod_cast h3
      -- the images lie in a thin strip
      set α : ℝ := sqrt (P.l p) / sqrt (P.l q) with hα
      have hstrip : ∀ w ∈ G, |(w q : ℝ) - α * (w p : ℝ)| ≤ |C1| / N ∧ (w p : ℝ) ≤ 2 * N := by
        intro w hw
        obtain ⟨a, b, c, h⟩ := hG w hw
        obtain ⟨vw, nw, -, bw, Xw⟩ := hmem w (hGS hw) σ a b c h
        have hX0 : 0 < XX P w σ := by unfold XX; linarith [h.o1]
        have hsp : (0.8:ℝ) ≤ sqrt (P.l p) := sqrt_l_ge P p
        have hsq : (0.8:ℝ) ≤ sqrt (P.l q) := sqrt_l_ge P q
        have hsppos : 0 < sqrt (P.l p) := lt_of_lt_of_le (by norm_num) hsp
        have hsqpos : 0 < sqrt (P.l q) := lt_of_lt_of_le (by norm_num) hsq
        set a' : ℝ := (w p : ℝ) * sqrt (P.l p) with ha'
        set b' : ℝ := (w q : ℝ) * sqrt (P.l q) with hb'
        have hXf : XX P w σ = (b' - a') * (b' + a') := by
          have e1 := sq_sqrt (l_pos P p).le
          have e2' := sq_sqrt (l_pos P q).le
          unfold XX Lam
          rw [← hp, ← hq, ha', hb']
          linear_combination (-(w q : ℝ) ^ 2) * e2' + (w p : ℝ) ^ 2 * e1
        have hwp : a2 / 2 * N ≤ (w p : ℝ) := by
          have h1 := abs_le.mp (vw p)
          have h2 : a2 * (N:ℝ) ≤ alpha P p * w 0 :=
            mul_le_mul (alpha_two_le P p) nw hNpos.le (alpha_pos P p).le
          have h3 : δN ≤ a2 / 2 := f6
          have h4 : a2 / 2 * 1 ≤ a2 / 2 * N := mul_le_mul_of_nonneg_left f1 (by positivity)
          have e : a2 * (N:ℝ) = a2 / 2 * N + a2 / 2 * N := by ring
          linarith [h1.1]
        have hwppos : 0 < (w p : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hNpos) hwp
        have ha'pos : 0 < a' := mul_pos hwppos hsppos
        have hsum' : 0 < b' + a' := by
          have : 0 ≤ b' := mul_nonneg (Nat.cast_nonneg _) hsqpos.le
          linarith
        have hdiff : 0 < b' - a' := by
          rw [hXf] at hX0
          exact (mul_pos_iff_of_pos_right hsum').mp hX0
        have hlow : a2 / 2 * N * 0.8 ≤ a' := mul_le_mul hwp hsp (by norm_num) hwppos.le
        have h5 : (b' - a') * (a2 / 2 * N * 0.8) ≤ log (4 * B) := by
          have h6 : (b' - a') * (a2 / 2 * N * 0.8) ≤ (b' - a') * (b' + a') := by
            refine mul_le_mul_of_nonneg_left (le_trans hlow ?_) hdiff.le
            have : 0 ≤ b' := mul_nonneg (Nat.cast_nonneg _) hsqpos.le
            linarith
          rw [← hXf] at h6
          exact le_trans h6 Xw
        have e : (w q : ℝ) - α * (w p : ℝ) = (b' - a') / sqrt (P.l q) := by
          rw [hα, ha', hb']; field_simp
        refine ⟨?_, ?_⟩
        · rw [e, abs_of_pos (div_pos hdiff hsqpos), div_le_div_iff₀ hsqpos hNpos]
          have h7 : (b' - a') * N * (a2 / 2 * 0.8) ≤ log (4 * B) := by
            have e' : (b' - a') * N * (a2 / 2 * 0.8) = (b' - a') * (a2 / 2 * N * 0.8) := by ring
            rw [e']; exact h5
          have hk : 0 < a2 / 2 * 0.8 := by positivity
          have h8 : (b' - a') * N ≤ C1 * 0.8 := by
            have h9 : (b' - a') * N ≤ log (4 * B) / (a2 / 2 * 0.8) := by
              rw [le_div_iff₀ hk]; exact h7
            have e'' : C1 * 0.8 = log (4 * B) / (a2 / 2 * 0.8) := by
              rw [hC1]; field_simp
            rw [e'']; exact h9
          exact le_trans h8 (mul_le_mul (le_abs_self _) hsq (by norm_num) (abs_nonneg _))
        · exact_mod_cast bw p
      set I : Finset (ℤ × ℤ) := G.image prj with hI
      have hIcard : I.card = G.card := Finset.card_image_of_injOn hinj
      have hdetI : ∀ P1 ∈ I, ∀ Q1 ∈ I, ∀ R1 ∈ I,
          |(Q1.1 - P1.1) * (R1.2 - P1.2) - (Q1.2 - P1.2) * (R1.1 - P1.1)| ≤ D := by
        intro P1 hP1 Q1 hQ1 R1 hR1
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hP1
        obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hQ1
        obtain ⟨x3, hx3, rfl⟩ := Finset.mem_image.mp hR1
        obtain ⟨s1', m1⟩ := hstrip x1 hx1
        obtain ⟨s2', m2⟩ := hstrip x2 hx2
        obtain ⟨s3', m3⟩ := hstrip x3 hx3
        set d := (((x2 p : ℤ) - x1 p) * ((x3 q : ℤ) - x1 q)
          - ((x2 q : ℤ) - x1 q) * ((x3 p : ℤ) - x1 p)) with hd'
        have hreal : |(d:ℝ)| ≤ 12 * |C1| := by
          have e : (d:ℝ) = ((x2 p : ℝ) - x1 p)
                * (((x3 q : ℝ) - α * x3 p) - ((x1 q : ℝ) - α * x1 p))
              - ((x3 p : ℝ) - x1 p) * (((x2 q : ℝ) - α * x2 p) - ((x1 q : ℝ) - α * x1 p)) := by
            rw [hd']; push_cast; ring
          rw [e]
          have run : ∀ a b : ℝ, 0 ≤ a → a ≤ 2 * N → 0 ≤ b → b ≤ 2 * N → |a - b| ≤ 3 * N := by
            intro a b h1 h2 h3 h4
            rw [abs_le]; constructor <;> linarith
          have rise : ∀ a b : ℝ, |a| ≤ |C1| / N → |b| ≤ |C1| / N → |a - b| ≤ 2 * (|C1| / N) := by
            intro a b h1 h2
            exact le_trans (abs_sub _ _) (by linarith)
          have term : ∀ a b : ℝ, |a| ≤ 3 * N → |b| ≤ 2 * (|C1| / N) → |a * b| ≤ 6 * |C1| := by
            intro a b h1 h2
            rw [abs_mul]
            have h3 := mul_le_mul h1 h2 (abs_nonneg _) (show (0:ℝ) ≤ 3 * N by positivity)
            have e' : 3 * (N:ℝ) * (2 * (|C1| / N)) = 6 * |C1| := by field_simp; ring
            linarith
          have t1 := term _ _ (run _ _ (Nat.cast_nonneg _) m2 (Nat.cast_nonneg _) m1)
            (rise _ _ s3' s1')
          have t2 := term _ _ (run _ _ (Nat.cast_nonneg _) m3 (Nat.cast_nonneg _) m1)
            (rise _ _ s2' s1')
          exact le_trans (abs_sub _ _) (by linarith)
        have h2 : |(d:ℝ)| ≤ (D:ℝ) := le_trans hreal (by rw [hD]; exact Nat.le_ceil _)
        exact_mod_cast h2
      have hncI : ∃ P1 ∈ I, ∃ Q1 ∈ I, ∃ R1 ∈ I,
          (Q1.1 - P1.1) * (R1.2 - P1.2) - (Q1.2 - P1.2) * (R1.1 - P1.1) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hxy
        have h2 : ((x p : ℤ) - z1 p) * ((y q : ℤ) - z1 q) - ((x q : ℤ) - z1 q) * ((y p : ℤ) - z1 p) = 0 :=
          hcon (prj z1) (Finset.mem_image_of_mem _ hz1) (prj x) (Finset.mem_image_of_mem _ hx)
            (prj y) (Finset.mem_image_of_mem _ hy)
        have hdplane : ∀ w ∈ G, η p * d w p + η q * d w q + η s * d w s = 0 := by
          intro w hw
          simp only [hd]
          linear_combination hplane w hw - hplane z1 hz1
        have ax := hdplane x hx
        have ay := hdplane y hy
        have h2' : d x p * d y q - d x q * d y p = 0 := h2
        have hsp' : d x s * d y p - d x p * d y s = 0 := by
          have e : η s * (d x s * d y p - d x p * d y s) = 0 := by
            linear_combination (d y p) * ax - (d x p) * ay + (η q) * h2'
          exact (mul_eq_zero.mp e).resolve_left hηs
        have hsq' : d x s * d y q - d x q * d y s = 0 := by
          have e : η s * (d x s * d y q - d x q * d y s) = 0 := by
            linear_combination (d y q) * ax - (d x q) * ay - (η p) * h2'
          exact (mul_eq_zero.mp e).resolve_left hηs
        have all : ∀ m n : Fin 3, d x (σ m) * d y (σ n) = d x (σ n) * d y (σ m) := by
          intro m n
          have c1 : d x p * d y q = d x q * d y p := by linear_combination h2'
          have c2 : d x s * d y p = d x p * d y s := by linear_combination hsp'
          have c3 : d x s * d y q = d x q * d y s := by linear_combination hsq'
          fin_cases m <;> fin_cases n
          · rfl
          · exact c1
          · exact c2.symm
          · exact c1.symm
          · rfl
          · exact c3.symm
          · exact c2
          · exact c3
          · rfl
        obtain ⟨m, hm⟩ := σ.surjective i0
        obtain ⟨n, hn⟩ := σ.surjective j0
        rw [← hm, ← hn]
        exact all m n
      have h := planar_count I D hdetI hncI
      rw [hIcard] at h
      omega
  -- sum over the six orders
  have hsub : ∀ z ∈ S, ∃ σ : Equiv.Perm (Fin 3), ∃ a b c, Res P B z σ a b c :=
    fun z hz => (hS z hz).2.1
  choose! ord hord using hsub
  have h6 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      (S.filter (fun z => ord z = σ)).card ≤ M1 := by
    intro σ _
    refine hσ σ _ (Finset.filter_subset _ _) (fun z hz => ?_)
    rw [Finset.mem_filter] at hz
    rw [← hz.2]
    exact hord z hz.1
  have h := Finset.card_le_mul_card_image_of_maps_to
    (f := ord) (s := S) (t := Finset.univ) (fun z _ => Finset.mem_univ _) M1 h6
  have e : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
  rw [e] at h
  omega

/-- Proposition 6.15: the number of late small triples with `n ≤ N` is `O(log N)`. -/
theorem prefix_bound (B : ℕ) : ∃ T M : ℕ, ∀ N : ℕ, ∀ S : Finset (Fin 3 → ℕ),
    (∀ z ∈ S, Late T z ∧ Small P B z ∧ z 0 ≤ N) → S.card ≤ M * (Nat.log 2 N + 1) := by
  obtain ⟨T, M, hblock⟩ := block_bound P B
  refine ⟨max T 1, M, fun N S hS => ?_⟩
  have hmaps : ∀ z ∈ S, Nat.log 2 (z 0 / max T 1) ∈ Finset.range (Nat.log 2 N + 1) := by
    intro z hz
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.log_mono_right
      (le_trans (Nat.div_le_self _ _) (hS z hz).2.2))
  have hfib : ∀ k ∈ Finset.range (Nat.log 2 N + 1),
      (S.filter (fun z => Nat.log 2 (z 0 / max T 1) = k)).card ≤ M := by
    intro k _
    set T0 := max T 1 with hT0
    have hT0pos : 0 < T0 := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    refine hblock (T0 * 2 ^ k) (le_trans (le_max_left _ _)
      (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))) _ (fun z hz => ?_)
    rw [Finset.mem_filter] at hz
    obtain ⟨hlate, hsmall, -⟩ := hS z hz.1
    have hz0 : T0 ≤ z 0 := hlate 0
    have hq : 1 ≤ z 0 / T0 := (Nat.le_div_iff_mul_le hT0pos).mpr (by rw [one_mul]; exact hz0)
    have h1 : 2 ^ k ≤ z 0 / T0 := by
      rw [← hz.2]
      exact Nat.pow_log_le_self 2 (by omega)
    have h2 : z 0 / T0 < 2 ^ (k + 1) := by
      rw [← hz.2]
      exact Nat.lt_pow_succ_log_self (by norm_num) _
    refine ⟨fun i => le_trans (le_max_left _ _) (hlate i), hsmall, ?_, ?_⟩
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hT0pos).mp h1
    · have h3 := (Nat.div_lt_iff_lt_mul hT0pos).mp h2
      have e : 2 ^ (k + 1) * T0 = 2 * (T0 * 2 ^ k) := by rw [pow_succ]; ring
      omega
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps M hfib
  rwa [Finset.card_range] at h

/-! ### Section 6.6: the independent case -/

/-- `1, α₁, α₂` are linearly independent over the rationals. -/
def Indep : Prop := ∀ a b c : ℤ, (a : ℝ) + b * alpha P 1 + c * alpha P 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- `η · ω`. -/
noncomputable def pairing (η : ℤ × ℤ × ℤ) : ℝ :=
  (η.1 : ℝ) + η.2.1 * alpha P 1 + η.2.2 * alpha P 2

/-- Non-zero integer vectors with entries at most `H`. -/
def box (H : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(H:ℤ)) H ×ˢ (Finset.Icc (-(H:ℤ)) H ×ˢ Finset.Icc (-(H:ℤ)) H)).erase (0, 0, 0)

lemma mem_box {H : ℕ} {η : ℤ × ℤ × ℤ} :
    η ∈ box H ↔ η ≠ (0, 0, 0) ∧ |η.1| ≤ (H:ℤ) ∧ |η.2.1| ≤ (H:ℤ) ∧ |η.2.2| ≤ (H:ℤ) := by
  simp only [box, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, abs_le]

lemma box_nonempty {H : ℕ} (hH : 1 ≤ H) : (box H).Nonempty := by
  refine ⟨(1, 0, 0), mem_box.mpr ⟨by simp, ?_, by simp, by simp⟩⟩
  simpa using (by exact_mod_cast hH : (1:ℤ) ≤ H)

lemma pairing_pos (hI : Indep P) {η : ℤ × ℤ × ℤ} (hη : η ≠ (0, 0, 0)) : 0 < |pairing P η| := by
  rw [abs_pos]
  intro h
  obtain ⟨h1, h2, h3⟩ := hI _ _ _ h
  exact hη (Prod.ext h1 (Prod.ext h2 h3))

lemma alpha_irrational_bound : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ i j : ℤ, j ≠ 0 → ∀ H : ℝ, 1 ≤ H →
    |(i : ℝ)| ≤ H → |(j : ℝ)| ≤ H → c / H ^ (2 * K + 1) ≤ |(j : ℝ) * alpha P 1 - i| := by
  obtain ⟨c, hc, K, h⟩ := twoLog_sqrt P
  have hs1 : 0 < sqrt (P.l 1) := sqrt_pos.mpr (l_pos P 1)
  refine ⟨c / sqrt (P.l 1), div_pos hc hs1, K, fun i j hj H hH hi hjH => ?_⟩
  have h' := h 0 1 (by decide) j i (Or.inl hj) H hH hjH hi
  have e : (j : ℝ) * alpha P 1 - i = ((j:ℝ) * sqrt (P.l 0) - i * sqrt (P.l 1)) / sqrt (P.l 1) := by
    unfold alpha; field_simp
  rw [e, abs_div, abs_of_pos hs1]
  have e2 : c / sqrt (P.l 1) / H ^ (2 * K + 1) = c / H ^ (2 * K + 1) / sqrt (P.l 1) := by ring
  rw [e2]
  exact div_le_div_of_nonneg_right h' hs1.le

set_option maxHeartbeats 1000000 in
/-- Lemma 6.19: there are arbitrarily large `H` at which the best linear form is not too small. -/
theorem cutoffs (hI : Indep P) : ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, 2 ≤ J ∧ ∀ H0 : ℕ, ∃ H : ℕ, H0 ≤ H ∧
    1 ≤ H ∧ ∀ η ∈ box H, c / (H : ℝ) ^ J ≤ |pairing P η| := by
  obtain ⟨c1, hc1, K, hirr⟩ := alpha_irrational_bound P
  -- the minimum over the box
  set k0 : ℕ := 2 * K + 1 with hk0
  set J : ℕ := 2 * k0 + 1 with hJ
  set c : ℝ := min (1 / 2) (c1 / 2 ^ (k0 + 1)) / 2 ^ J with hc
  have hcpos : 0 < c := by
    rw [hc]
    exact div_pos (lt_min (by norm_num) (div_pos hc1 (by positivity))) (by positivity)
  refine ⟨c, hcpos, J, by omega, fun H0 => ?_⟩
  have hmin : ∀ H : ℕ, 1 ≤ H → ∃ η ∈ box H, ∀ η' ∈ box H, |pairing P η| ≤ |pairing P η'| :=
    fun H hH => Finset.exists_min_image (box H) (fun η => |pairing P η|) (box_nonempty hH)
  choose! m hm hmle using hmin
  set μ : ℕ → ℝ := fun H => |pairing P (m H)| with hμ
  have hμpos : ∀ H, 1 ≤ H → 0 < μ H := fun H hH => pairing_pos P hI (mem_box.mp (hm H hH)).1
  have hα0 := alpha_pos P 1
  have hα1 := alpha_le_one P 1
  -- Dirichlet: the minimum tends to zero
  have hdir : ∀ H : ℕ, 1 ≤ H → μ H ≤ 1 / (H + 1) := by
    intro H hH
    obtain ⟨j, k, hk0', hkH, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (alpha P 1) (n := H) hH
    have hH1 : (0:ℝ) < (H:ℝ) + 1 := by positivity
    have h1 : (1:ℝ) / (H + 1) < 1 := by
      rw [div_lt_one hH1]
      have : (1:ℝ) ≤ H := by exact_mod_cast hH
      linarith
    have habs := abs_le.mp hjk
    have hkr : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk0'
    have hkHr : (k:ℝ) ≤ H := by exact_mod_cast hkH
    have hj0 : 0 ≤ j := by
      have h2 : (-1:ℝ) < (j:ℝ) := by
        have : 0 < (k:ℝ) * alpha P 1 := mul_pos hkr hα0
        linarith [habs.2]
      have h3 : (-1:ℤ) < j := by exact_mod_cast h2
      omega
    have hjH : j ≤ H := by
      have h2 : (j:ℝ) < H + 1 := by
        have : (k:ℝ) * alpha P 1 ≤ k := mul_le_of_le_one_right hkr.le hα1
        linarith [habs.1]
      have h3 : j < (H:ℤ) + 1 := by exact_mod_cast h2
      omega
    have hmem : ((-j, k, 0) : ℤ × ℤ × ℤ) ∈ box H := by
      refine mem_box.mpr ⟨?_, ?_, ?_, ?_⟩
      · intro h
        have := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
        simp at this
        omega
      · show |-j| ≤ (H:ℤ)
        rw [abs_neg, abs_of_nonneg hj0]; exact hjH
      · show |k| ≤ (H:ℤ)
        rw [abs_of_pos hk0']; exact hkH
      · simp
    have h2 := hmle H hH _ hmem
    have e : pairing P (-j, k, 0) = (k:ℝ) * alpha P 1 - j := by
      unfold pairing; push_cast; ring
    rw [e] at h2
    exact le_trans h2 hjk
  have hanti : ∀ H H', 1 ≤ H → H ≤ H' → μ H' ≤ μ H := by
    intro H H' hH hHH
    have h1 := mem_box.mp (hm H hH)
    have hc' : (H:ℤ) ≤ H' := by exact_mod_cast hHH
    exact hmle H' (le_trans hH hHH) _ (mem_box.mpr
      ⟨h1.1, le_trans h1.2.1 hc', le_trans h1.2.2.1 hc', le_trans h1.2.2.2 hc'⟩)
  -- the minimum drops strictly at arbitrarily large places
  have hdrop : ∃ T : ℕ, max H0 1 + 1 ≤ T ∧ μ T < μ (T - 1) := by
    by_contra hcon
    push Not at hcon
    set S := max H0 1 with hS
    have hS1 : 1 ≤ S := le_max_right _ _
    have hconst : ∀ n, μ S ≤ μ (S + n) := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have h := hcon (S + (n + 1)) (by omega)
        have e : S + (n + 1) - 1 = S + n := by omega
        rw [e] at h
        exact le_trans ih h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hμpos S hS1)
    have h1 := hconst n
    have h2 := hdir (S + n) (by omega)
    have h3 : (1:ℝ) / (((S + n : ℕ) : ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      have : (0:ℝ) ≤ (S:ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  obtain ⟨T, hT, hTlt⟩ := hdrop
  have hT2 : 2 ≤ T := le_trans (Nat.succ_le_succ (le_max_right H0 1)) hT
  have hT1 : 1 ≤ T := le_trans one_le_two hT2
  have hTm : 1 ≤ T - 1 := by omega
  refine ⟨T - 1, by have := le_max_left H0 1; omega, hTm, fun η0 hη0 => ?_⟩
  refine le_trans ?_ (hmle (T-1) hTm η0 hη0)
  show c / ((T - 1 : ℕ) : ℝ) ^ J ≤ μ (T - 1)
  set η := m (T - 1) with hη
  set η' := m T with hη'
  set δ : ℝ := μ (T - 1) with hδ
  have hηb := mem_box.mp (hm (T-1) hTm)
  have hη'b := mem_box.mp (hm T hT1)
  rw [← hη] at hηb
  rw [← hη'] at hη'b
  have hδpos : 0 < δ := hμpos _ hTm
  have hδη : |pairing P η| = δ := rfl
  have hδ'η : |pairing P η'| = μ T := rfl
  have hTr : (2:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT2
  have hTpos : (0:ℝ) < (T:ℝ) := by linarith
  have hbound : ∀ x : ℤ, |x| ≤ (T:ℤ) → |(x:ℝ)| ≤ T := fun x hx => by exact_mod_cast hx
  have hTc : ((T - 1 : ℕ) : ℤ) ≤ T := by exact_mod_cast Nat.sub_le T 1
  have hδ'lt : |pairing P η'| < δ := by rw [hδ'η]; exact hTlt
  -- the two minimisers are not parallel
  set π1 : ℤ := η.2.1 * η'.2.2 - η.2.2 * η'.2.1 with hπ1
  set π2 : ℤ := η.2.2 * η'.1 - η.1 * η'.2.2 with hπ2
  set π3 : ℤ := η.1 * η'.2.1 - η.2.1 * η'.1 with hπ3
  have hnp : ¬ (π1 = 0 ∧ π2 = 0 ∧ π3 = 0) := by
    rintro ⟨z1, z2, z3⟩
    have c1 : η.2.1 * η'.2.2 = η.2.2 * η'.2.1 := sub_eq_zero.mp z1
    have c2 : η.2.2 * η'.1 = η.1 * η'.2.2 := sub_eq_zero.mp z2
    have c3 : η.1 * η'.2.1 = η.2.1 * η'.1 := sub_eq_zero.mp z3
    -- a nonzero component of the first vector
    have key : ∃ e e' : ℤ, e ≠ 0 ∧ e * η'.1 = e' * η.1 ∧ e * η'.2.1 = e' * η.2.1 ∧
        e * η'.2.2 = e' * η.2.2 ∧ (|e'| < |e| → |η'.1| ≤ |η.1| ∧ |η'.2.1| ≤ |η.2.1| ∧
          |η'.2.2| ≤ |η.2.2|) := by
      have scale : ∀ e e' x y : ℤ, e ≠ 0 → e * y = e' * x → |e'| < |e| → |y| ≤ |x| := by
        intro e e' x y he h hlt
        have h1 : |e| * |y| = |e'| * |x| := by rw [← abs_mul, ← abs_mul, h]
        have h2 : |e'| * |x| ≤ |e| * |x| := mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
        exact le_of_mul_le_mul_left (h1.le.trans h2) (abs_pos.mpr he)
      have pack : ∀ e e' : ℤ, e ≠ 0 → e * η'.1 = e' * η.1 → e * η'.2.1 = e' * η.2.1 →
          e * η'.2.2 = e' * η.2.2 → ∃ e e' : ℤ, e ≠ 0 ∧ e * η'.1 = e' * η.1 ∧
            e * η'.2.1 = e' * η.2.1 ∧ e * η'.2.2 = e' * η.2.2 ∧ (|e'| < |e| →
              |η'.1| ≤ |η.1| ∧ |η'.2.1| ≤ |η.2.1| ∧ |η'.2.2| ≤ |η.2.2|) :=
        fun e e' he h1 h2 h3 => ⟨e, e', he, h1, h2, h3, fun hlt =>
          ⟨scale e e' _ _ he h1 hlt, scale e e' _ _ he h2 hlt, scale e e' _ _ he h3 hlt⟩⟩
      by_cases h1 : η.1 ≠ 0
      · exact pack η.1 η'.1 h1 (by ring) (by linear_combination c3) (by linear_combination -c2)
      by_cases h2 : η.2.1 ≠ 0
      · exact pack η.2.1 η'.2.1 h2 (by linear_combination -c3) (by ring) (by linear_combination c1)
      by_cases h3 : η.2.2 ≠ 0
      · exact pack η.2.2 η'.2.2 h3 (by linear_combination c2) (by linear_combination -c1) (by ring)
      exact absurd (Prod.ext (not_not.mp h1) (Prod.ext (not_not.mp h2) (not_not.mp h3))) hηb.1
    obtain ⟨e, e', he, s1, s2, s3, hsmall⟩ := key
    have her : (e:ℝ) ≠ 0 := by exact_mod_cast he
    have hp : (e:ℝ) * pairing P η' = (e':ℝ) * pairing P η := by
      have r1 : (e:ℝ) * η'.1 = e' * η.1 := by exact_mod_cast s1
      have r2 : (e:ℝ) * η'.2.1 = e' * η.2.1 := by exact_mod_cast s2
      have r3 : (e:ℝ) * η'.2.2 = e' * η.2.2 := by exact_mod_cast s3
      unfold pairing
      linear_combination r1 + alpha P 1 * r2 + alpha P 2 * r3
    have habs : |(e:ℝ)| * |pairing P η'| = |(e':ℝ)| * δ := by
      rw [← hδη, ← abs_mul, ← abs_mul, hp]
    by_cases hlt : |e'| < |e|
    · obtain ⟨a1, a2, a3⟩ := hsmall hlt
      have hmem : η' ∈ box (T - 1) := mem_box.mpr
        ⟨hη'b.1, le_trans a1 hηb.2.1, le_trans a2 hηb.2.2.1, le_trans a3 hηb.2.2.2⟩
      have h := hmle (T-1) hTm _ hmem
      exact absurd hδ'lt (not_lt.mpr h)
    · have h1 : |(e:ℝ)| ≤ |(e':ℝ)| := by exact_mod_cast not_lt.mp hlt
      have h2 : |(e:ℝ)| * δ ≤ |(e':ℝ)| * δ := mul_le_mul_of_nonneg_right h1 hδpos.le
      have h3 : |(e:ℝ)| * |pairing P η'| < |(e:ℝ)| * δ :=
        mul_lt_mul_of_pos_left hδ'lt (abs_pos.mpr her)
      linarith
  -- the cross product is small in two coordinates
  have i2 : (π2:ℝ) - alpha P 1 * π1
      = (η.2.2 : ℝ) * pairing P η' - (η'.2.2 : ℝ) * pairing P η := by
    rw [hπ1, hπ2]; unfold pairing; push_cast; ring
  have i3 : (π3:ℝ) - alpha P 2 * π1
      = (η'.2.1 : ℝ) * pairing P η - (η.2.1 : ℝ) * pairing P η' := by
    rw [hπ1, hπ3]; unfold pairing; push_cast; ring
  have hηT : |η.1| ≤ (T:ℤ) ∧ |η.2.1| ≤ (T:ℤ) ∧ |η.2.2| ≤ (T:ℤ) :=
    ⟨le_trans hηb.2.1 hTc, le_trans hηb.2.2.1 hTc, le_trans hηb.2.2.2 hTc⟩
  have two : ∀ (x y : ℤ) (u v : ℝ), |x| ≤ (T:ℤ) → |y| ≤ (T:ℤ) → |u| ≤ δ → |v| ≤ δ →
      |(x:ℝ) * u - (y:ℝ) * v| ≤ 2 * T * δ := by
    intro x y u v hx hy hu hv
    have h1 : |(x:ℝ) * u| ≤ T * δ := by
      rw [abs_mul]; exact mul_le_mul (hbound x hx) hu (abs_nonneg _) hTpos.le
    have h2 : |(y:ℝ) * v| ≤ T * δ := by
      rw [abs_mul]; exact mul_le_mul (hbound y hy) hv (abs_nonneg _) hTpos.le
    refine le_trans (abs_sub _ _) ?_
    linarith
  have b2 : |(π2:ℝ) - alpha P 1 * π1| ≤ 2 * T * δ := by
    rw [i2]; exact two _ _ _ _ hηT.2.2 hη'b.2.2.2 hδ'lt.le hδη.le
  have b3 : |(π3:ℝ) - alpha P 2 * π1| ≤ 2 * T * δ := by
    rw [i3]; exact two _ _ _ _ hη'b.2.2.1 hηT.2.1 hδη.le hδ'lt.le
  have hprod : ∀ x y z w : ℤ, |x| ≤ (T:ℤ) → |y| ≤ (T:ℤ) → |z| ≤ (T:ℤ) → |w| ≤ (T:ℤ) →
      |((x * y - z * w : ℤ) : ℝ)| ≤ 2 * (T:ℝ) ^ 2 := by
    intro x y z w hx hy hz hw
    push_cast
    have h1 : |(x:ℝ) * y| ≤ T * T := by
      rw [abs_mul]; exact mul_le_mul (hbound x hx) (hbound y hy) (abs_nonneg _) hTpos.le
    have h2 : |(z:ℝ) * w| ≤ T * T := by
      rw [abs_mul]; exact mul_le_mul (hbound z hz) (hbound w hw) (abs_nonneg _) hTpos.le
    refine le_trans (abs_sub _ _) ?_
    rw [sq]; linarith
  set m0 : ℝ := min (1 / 2) (c1 / 2 ^ (k0 + 1)) with hm0
  have hm0pos : 0 < m0 := lt_min (by norm_num) (div_pos hc1 (by positivity))
  have hT1r : (1:ℝ) ≤ (T:ℝ) := le_trans one_le_two hTr
  have hmain : m0 ≤ δ * (T:ℝ) ^ J := by
    by_cases h1 : π1 = 0
    · have h2 : 1 ≤ 2 * (T:ℝ) * δ := by
        have z0 : (π1 : ℝ) = 0 := by exact_mod_cast h1
        have int1 : ∀ x : ℤ, x ≠ 0 → |(x:ℝ) - alpha P 1 * π1| ≤ 2 * T * δ →
            1 ≤ 2 * (T:ℝ) * δ := by
          intro x hx h
          rw [z0, mul_zero, sub_zero] at h
          exact le_trans (by exact_mod_cast Int.one_le_abs hx) h
        by_cases h2 : π2 ≠ 0
        · exact int1 π2 h2 b2
        have h3 : π3 ≠ 0 := fun h3 => hnp ⟨h1, not_not.mp h2, h3⟩
        have h := b3
        rw [z0, mul_zero, sub_zero] at h
        exact le_trans (by exact_mod_cast Int.one_le_abs h3) h
      have h3 : (T:ℝ) ≤ (T:ℝ) ^ J := le_self_pow₀ hT1r (by omega)
      have h4 := mul_le_mul_of_nonneg_left h3 hδpos.le
      have h5 : m0 ≤ 1 / 2 := min_le_left _ _
      linarith
    · have hH : (1:ℝ) ≤ 2 * (T:ℝ) ^ 2 := by
        have : (1:ℝ) ≤ (T:ℝ) ^ 2 := one_le_pow₀ hT1r
        linarith
      have h := hirr π2 π1 h1 (2 * (T:ℝ) ^ 2) hH
        (hprod _ _ _ _ hηT.2.2 hη'b.2.1 hηT.1 hη'b.2.2.2)
        (hprod _ _ _ _ hηT.2.1 hη'b.2.2.2 hηT.2.2 hη'b.2.2.1)
      rw [abs_sub_comm, mul_comm (π1:ℝ)] at h
      have h2 := le_trans h b2
      rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le one_pos hH) _)] at h2
      have e : 2 * (T:ℝ) * δ * (2 * (T:ℝ) ^ 2) ^ k0 = 2 ^ (k0 + 1) * (δ * (T:ℝ) ^ J) := by
        rw [hJ, mul_pow, ← pow_mul, pow_succ (2:ℝ) k0, pow_succ (T:ℝ) (2 * k0)]; ring
      rw [e] at h2
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_iff₀ (by positivity), mul_comm (δ * (T:ℝ) ^ J)]
      exact h2
  have hHr : (1:ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast hTm
  have hTH : (T:ℝ) ≤ 2 * ((T - 1 : ℕ) : ℝ) := by
    have : T ≤ 2 * (T - 1) := by omega
    exact_mod_cast this
  rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le one_pos hHr) _)]
  have h1 : (T:ℝ) ^ J ≤ 2 ^ J * ((T - 1 : ℕ) : ℝ) ^ J := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hTpos.le hTH J
  have h2 : m0 ≤ δ * (2 ^ J * ((T - 1 : ℕ) : ℝ) ^ J) :=
    le_trans hmain (mul_le_mul_of_nonneg_left h1 hδpos.le)
  rw [hc, div_le_iff₀ (by positivity)]
  have e : δ * ((T - 1 : ℕ) : ℝ) ^ J * 2 ^ J = δ * (2 ^ J * ((T - 1 : ℕ) : ℝ) ^ J) := by ring
  rw [e]; exact h2

set_option maxHeartbeats 1000000 in
/-- Proposition 6.20: in the independent case, `C_B(exp (log H)^2) = O(log H)` for arbitrarily
large `H`. -/
theorem indep_count (hI : Indep P) (B : ℕ) : ∃ T M : ℕ, ∀ H0 : ℕ, ∃ H : ℕ, H0 ≤ H ∧
    ∀ S : Finset (Fin 3 → ℕ),
      (∀ z ∈ S, Late T z ∧ Small P B z ∧ (z 0 : ℝ) ≤ exp (log H ^ 2)) →
        (S.card : ℝ) ≤ M * log H := by
  obtain ⟨T1, C, hC, hlev⟩ := levels P B
  obtain ⟨T2, hray⟩ := ray_bound P B
  obtain ⟨T3, M3, hpre⟩ := prefix_bound P B
  obtain ⟨c, hc, J, hJ2, hcut⟩ := cutoffs P hI
  set cB : ℝ := C + 1 with hcB
  have hcBpos : 0 < cB := by linarith
  set MB : ℕ := 4 * B * (2 * B + 1) ^ 2 with hMB
  refine ⟨max T1 (max T2 (max T3 1)), M3 * (2 * J + 1) + 3 * MB, fun H0 => ?_⟩
  have hev1 : ∀ᶠ x : ℝ in atTop, cB * log x ≤ x := by
    have h := log_pow_small 1 (ε := 1 / cB) (by positivity)
    filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hx hx1
    rw [pow_one] at hx
    have h1 : log x ≤ log (2 * x) := log_le_log (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hx) hcBpos.le
    have e : cB * (1 / cB * x) = x := by field_simp
    rwa [e] at h2
  obtain ⟨x1, hx1⟩ := eventually_atTop.mp hev1
  have hev : ∀ᶠ x : ℝ in atTop, x1 ≤ x ∧ 1 ≤ x ∧ 2 ≤ log x ∧ 16 * cB * log x ^ 2 ≤ sqrt x ∧
      2 * cB ^ 2 * log x ^ 4 < c * x := by
    have h2 : ∀ᶠ x : ℝ in atTop, 2 ≤ log x := tendsto_log_atTop.eventually (eventually_ge_atTop _)
    have h3 := (isLittleO_log_rpow_atTop (r := 1/4) (by norm_num)).def
      (c := sqrt (1 / (16 * cB))) (sqrt_pos.mpr (by positivity))
    have h4 := log_pow_small 4 (ε := c / (4 * cB ^ 2)) (div_pos hc (by positivity))
    filter_upwards [eventually_ge_atTop x1, eventually_ge_atTop (1:ℝ), h2, h3, h4]
      with x a1 a2 a3 a4 a5
    have hx0 : 0 < x := lt_of_lt_of_le one_pos a2
    have hlog : 0 ≤ log x := le_trans (by norm_num) a3
    refine ⟨a1, a2, a3, ?_, ?_⟩
    · rw [norm_of_nonneg hlog, norm_of_nonneg (rpow_nonneg hx0.le _)] at a4
      have h5 := pow_le_pow_left₀ hlog a4 2
      rw [mul_pow, sq_sqrt (by positivity), ← rpow_natCast (x ^ ((1:ℝ)/4)), ← rpow_mul hx0.le] at h5
      have e : (1:ℝ)/4 * ((2:ℕ):ℝ) = 1/2 := by norm_num
      rw [e, ← sqrt_eq_rpow] at h5
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 16 * cB by positivity)
      have e2 : 16 * cB * (1 / (16 * cB) * sqrt x) = sqrt x := by field_simp
      rwa [e2] at h6
    · have h5 : log x ^ 4 ≤ log (2 * x) ^ 4 :=
        pow_le_pow_left₀ hlog (log_le_log hx0 (by linarith)) 4
      have h6 := mul_le_mul_of_nonneg_left (le_trans h5 a5) (show 0 ≤ 2 * cB ^ 2 by positivity)
      have e : 2 * cB ^ 2 * (c / (4 * cB ^ 2) * x) = c * x / 2 := by field_simp; ring
      rw [e] at h6
      have : 0 < c * x := mul_pos hc hx0
      linarith
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  obtain ⟨H, hH0, hH1, hHbox⟩ := hcut (max H0 ⌈x0⌉₊)
  refine ⟨H, le_trans (le_max_left _ _) hH0, fun S hS => ?_⟩
  have hHx : x0 ≤ (H:ℝ) := by
    have h1 : x0 ≤ (⌈x0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈x0⌉₊ : ℝ) ≤ (H:ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hH0
    linarith
  obtain ⟨a1, a2, a3, a4, a5⟩ := hx0 _ hHx
  have hHpos : (0:ℝ) < H := lt_of_lt_of_le one_pos a2
  set L : ℝ := log H with hL
  have hL0 : 0 < L := lt_of_lt_of_le two_pos a3
  set n0 : ℕ := H ^ J with hn0
  have hn0r : (n0:ℝ) = (H:ℝ) ^ J := by rw [hn0]; push_cast; rfl
  have hn0H : (H:ℝ) ≤ n0 := by
    rw [hn0r]; exact le_self_pow₀ a2 (by omega)
  have hn0pos : (0:ℝ) < n0 := lt_of_lt_of_le hHpos hn0H
  set Λ : ℝ := (H:ℝ) / (16 * cB * L ^ 2) with hΛ
  have hden : 0 < 16 * cB * L ^ 2 := by positivity
  have hsqrtH : 0 < sqrt H := sqrt_pos.mpr hHpos
  have hΛsq : sqrt H ≤ Λ := by
    rw [hΛ, le_div_iff₀ hden]
    have h1 := mul_le_mul_of_nonneg_left a4 hsqrtH.le
    rwa [mul_self_sqrt hHpos.le] at h1
  have hΛpos : 0 < Λ := lt_of_lt_of_le hsqrtH hΛsq
  have hlogΛ : L / 2 ≤ log Λ := by
    have h1 := log_le_log hsqrtH hΛsq
    rwa [log_sqrt hHpos.le] at h1
  have hlogΛpos : 0 < log Λ := lt_of_lt_of_le (by positivity) hlogΛ
  -- facts about members
  have hlate : ∀ z ∈ S, Late T1 z ∧ Late T2 z ∧ Late T3 z ∧ Late 1 z := by
    intro z hz
    have h := (hS z hz).1
    exact ⟨fun i => le_trans (le_max_left _ _) (h i),
      fun i => le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (h i),
      fun i => le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (h i),
      fun i => le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _)) (h i)⟩
  -- below n0
  set S1 := S.filter (fun z => z 0 < n0) with hS1
  set S2 := S.filter (fun z => ¬ z 0 < n0) with hS2
  have hsplit : S1.card + S2.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun z => z 0 < n0)
  have hb1 : (S1.card : ℝ) ≤ (M3 * (2 * J + 1) : ℕ) * L := by
    have h := hpre n0 S1 (fun z hz => by
      rw [hS1, Finset.mem_filter] at hz
      exact ⟨(hlate z hz.1).2.2.1, (hS z hz.1).2.1, hz.2.le⟩)
    have hlog2 : ((Nat.log 2 n0 : ℕ) : ℝ) ≤ 2 * J * L := by
      have hn00 : n0 ≠ 0 := by
        intro h0; rw [h0] at hn0pos; simp at hn0pos
      have h1 : (2:ℝ) ^ (Nat.log 2 n0) ≤ (n0:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn00
      have h2 := log_le_log (by positivity) h1
      rw [log_pow, hn0r, log_pow, ← hL] at h2
      have h3 := log_two_gt_d9
      have h4 : ((Nat.log 2 n0 : ℕ) : ℝ) * 0.5 ≤ (Nat.log 2 n0 : ℕ) * log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have h5 : (S1.card : ℝ) ≤ M3 * ((Nat.log 2 n0 : ℕ) + 1) := by exact_mod_cast h
    refine le_trans h5 ?_
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : (2 * (J:ℝ) + 1) * L = 2 * J * L + L := by ring
    rw [e]
    linarith
  -- above n0
  have hb2 : (S2.card : ℝ) ≤ (3 * MB : ℕ) * L := by
    have hmem2 : ∀ z ∈ S2, z ∈ S ∧ (n0:ℝ) ≤ z 0 := by
      intro z hz
      rw [hS2, Finset.mem_filter] at hz
      exact ⟨hz.1, by exact_mod_cast not_lt.mp hz.2⟩
    set f : (Fin 3 → ℕ) → ℕ := fun z => ⌊(log (z 0) - log n0) / log Λ⌋₊ with hf
    have hrange : ∀ z ∈ S2, f z ∈ Finset.range (⌊2 * L⌋₊ + 1) := by
      intro z hz
      obtain ⟨hzS, hzn⟩ := hmem2 z hz
      rw [Finset.mem_range]
      refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      rw [div_le_iff₀ hlogΛpos]
      have h1 : log (z 0) ≤ L ^ 2 := by
        have h2 := log_le_log (lt_of_lt_of_le hn0pos hzn) (hS z hzS).2.2
        rwa [log_exp] at h2
      have h2 : 0 ≤ log n0 := log_nonneg (le_trans a2 hn0H)
      have h3 := mul_le_mul_of_nonneg_left hlogΛ (show 0 ≤ 2 * L by positivity)
      have e : 2 * L * (L / 2) = L ^ 2 := by ring
      linarith
    have hfib : ∀ k ∈ Finset.range (⌊2 * L⌋₊ + 1), (S2.filter (fun z => f z = k)).card ≤ MB := by
      intro k _
      set F := S2.filter (fun z => f z = k) with hF
      rcases Finset.eq_empty_or_nonempty F with h0 | ⟨y, hy⟩
      · rw [h0]; simp
      -- all members of F lie on one ray
      have hpar : ∀ x ∈ F, ∀ z ∈ F, (x 1 : ℤ) * z 2 - (x 2 : ℤ) * z 1 = 0 ∧
          (x 2 : ℤ) * z 0 - (x 0 : ℤ) * z 2 = 0 ∧ (x 0 : ℤ) * z 1 - (x 1 : ℤ) * z 0 = 0 := by
        intro x hx z hz
        rw [hF, Finset.mem_filter] at hx hz
        obtain ⟨hxS, hxn⟩ := hmem2 x hx.1
        obtain ⟨hzS, hzn⟩ := hmem2 z hz.1
        have hxpos : (0:ℝ) < x 0 := lt_of_lt_of_le hn0pos hxn
        have hzpos : (0:ℝ) < z 0 := lt_of_lt_of_le hn0pos hzn
        have hfl : ∀ w : Fin 3 → ℕ, (n0:ℝ) ≤ w 0 → f w = k →
            (k:ℝ) * log Λ ≤ log (w 0) - log n0 ∧ log (w 0) - log n0 < ((k:ℝ) + 1) * log Λ := by
          intro w hw hk
          have h0 : 0 ≤ (log (w 0) - log n0) / log Λ :=
            div_nonneg (sub_nonneg.mpr (log_le_log hn0pos hw)) hlogΛpos.le
          have h1 := Nat.floor_le h0
          have h2 := Nat.lt_floor_add_one ((log (w 0) - log n0) / log Λ)
          have e : ⌊(log (w 0) - log n0) / log Λ⌋₊ = k := hk
          rw [e] at h1 h2
          exact ⟨(le_div_iff₀ hlogΛpos).mp h1, (div_lt_iff₀ hlogΛpos).mp h2⟩
        have fx := hfl x hxn hx.2
        have fz := hfl z hzn hz.2
        have eq1 : ((k:ℝ) + 1) * log Λ = k * log Λ + log Λ := by ring
        have ratio : ∀ u v : ℝ, 0 < u → 0 < v → log v - log u ≤ log Λ → v ≤ Λ * u := by
          intro u v hu hv h
          have h1 : log v ≤ log (Λ * u) := by
            rw [log_mul hΛpos.ne' hu.ne']; linarith
          exact (log_le_log_iff hv (mul_pos hΛpos hu)).mp h1
        have r1 : (z 0 : ℝ) ≤ Λ * x 0 := ratio _ _ hxpos hzpos (by linarith [fx.1, fz.2])
        have r2 : (x 0 : ℝ) ≤ Λ * z 0 := ratio _ _ hzpos hxpos (by linarith [fz.1, fx.2])
        -- deviations
        have dev : ∀ w ∈ S, (n0:ℝ) ≤ w 0 → ∃ δ : ℝ, δ = cB * log (w 0) / w 0 ∧ δ ≤ 1 ∧
            δ ≤ cB * L ^ 2 / n0 ∧ (∀ i, |(w i : ℝ) - alpha P i * w 0| ≤ δ) ∧ (1:ℝ) ≤ w 0 := by
          intro w hwS hwn
          obtain ⟨-, ⟨σ, a, b, c'', h⟩, hwN⟩ := hS w hwS
          have hw1 : (1:ℝ) ≤ w 0 := le_trans (le_trans a2 hn0H) hwn
          have hwpos : (0:ℝ) < w 0 := lt_of_lt_of_le one_pos hw1
          have hlogw : 0 ≤ log (w 0) := log_nonneg hw1
          have hlogwL : log (w 0) ≤ L ^ 2 := by
            have h2 := log_le_log hwpos hwN
            rwa [log_exp] at h2
          refine ⟨_, rfl, ?_, ?_, fun i => ?_, hw1⟩
          · rw [div_le_one hwpos]
            exact hx1 _ (le_trans a1 (le_trans hn0H hwn))
          · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogwL hcBpos.le) hn0pos hwn
          · obtain ⟨d, -⟩ := hlev w σ a b c'' (hlate w hwS).1 h
            refine le_trans (d i) (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hlogw) hwpos.le)
        obtain ⟨δ, eδ, δ1, δn, vx, x1'⟩ := dev x hxS hxn
        obtain ⟨δ', eδ', δ'1, δ'n, vz, z1'⟩ := dev z hzS hzn
        have h := cross_bounds (α1 := alpha P 1) (α2 := alpha P 2) (n := (x 0 : ℝ))
          (n' := (z 0 : ℝ)) (u1 := (x 1 : ℝ) - alpha P 1 * x 0) (u2 := (x 2 : ℝ) - alpha P 2 * x 0)
          (u1' := (z 1 : ℝ) - alpha P 1 * z 0) (u2' := (z 2 : ℝ) - alpha P 2 * z 0)
          (δ := δ) (δ' := δ') (alpha_pos P 1).le (alpha_le_one P 1) (alpha_pos P 2).le
          (alpha_le_one P 2) x1' z1' (vx 1) (vx 2) (vz 1) (vz 2) δ1
        have r : ∀ (a x y : ℝ), a * x + (y - a * x) = y := fun a x y => by ring
        simp only [r] at h
        obtain ⟨q0, q1, q2, q3⟩ := h
        have hT' : 4 * ((z 0 : ℝ) * δ + (x 0 : ℝ) * δ') ≤ H := by
          have side : ∀ u v d : ℝ, 0 < u → d = cB * log u / u → v ≤ Λ * u → 0 ≤ log u →
              log u ≤ L ^ 2 → v * d ≤ cB * Λ * L ^ 2 := by
            intro u v d hu hd hv h0 h1
            have h2 : v * d ≤ Λ * u * d := by
              refine mul_le_mul_of_nonneg_right hv ?_
              rw [hd]; exact div_nonneg (mul_nonneg hcBpos.le h0) hu.le
            have e : Λ * u * d = cB * Λ * log u := by rw [hd]; field_simp
            exact le_trans h2 (e.le.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
          have lg : ∀ w ∈ S, (1:ℝ) ≤ w 0 → 0 ≤ log (w 0) ∧ log (w 0) ≤ L ^ 2 := by
            intro w hw h1
            refine ⟨log_nonneg h1, ?_⟩
            have h2 := log_le_log (lt_of_lt_of_le one_pos h1) (hS w hw).2.2
            rwa [log_exp] at h2
          have s1 := side (x 0) (z 0) δ (lt_of_lt_of_le one_pos x1') eδ r1 (lg x hxS x1').1
            (lg x hxS x1').2
          have s2 := side (z 0) (x 0) δ' (lt_of_lt_of_le one_pos z1') eδ' r2 (lg z hzS z1').1
            (lg z hzS z1').2
          have e : cB * Λ * L ^ 2 = H / 16 := by
            rw [hΛ]; field_simp
          linarith
        have hsmallω : 2 * (δ * δ') < c / (H:ℝ) ^ J := by
          have hδ'0 : 0 ≤ δ' := le_trans (abs_nonneg _) (vz 1)
          have h1 : δ * δ' ≤ (cB * L ^ 2 / n0) * (cB * L ^ 2 / n0) :=
            mul_le_mul δn δ'n hδ'0 (by positivity)
          have e : 2 * ((cB * L ^ 2 / n0) * (cB * L ^ 2 / n0))
              = 2 * cB ^ 2 * L ^ 4 / ((H:ℝ) ^ J * (H:ℝ) ^ J) := by
            rw [← hn0r]; field_simp
          have h2 : 2 * cB ^ 2 * L ^ 4 < c * (H:ℝ) ^ J := by
            refine lt_of_lt_of_le a5 (mul_le_mul_of_nonneg_left ?_ hc.le)
            exact le_self_pow₀ a2 (by omega)
          have hHJ : (0:ℝ) < (H:ℝ) ^ J := pow_pos hHpos _
          have h3 : 2 * cB ^ 2 * L ^ 4 / ((H:ℝ) ^ J * (H:ℝ) ^ J) < c / (H:ℝ) ^ J := by
            rw [div_lt_div_iff₀ (mul_pos hHJ hHJ) hHJ]
            have h4 := mul_lt_mul_of_pos_right h2 hHJ
            have e' : c * ((H:ℝ) ^ J * (H:ℝ) ^ J) = c * (H:ℝ) ^ J * (H:ℝ) ^ J := by ring
            rw [e']; exact h4
          linarith
        set PP : ℤ × ℤ × ℤ := ((x 1 : ℤ) * z 2 - (x 2 : ℤ) * z 1, (x 2 : ℤ) * z 0 - (x 0 : ℤ) * z 2,
          (x 0 : ℤ) * z 1 - (x 1 : ℤ) * z 0) with hPP
        by_contra hne
        have hPP0 : PP ≠ (0, 0, 0) := by
          intro h0
          apply hne
          rw [hPP] at h0
          simp only [Prod.mk.injEq] at h0
          exact h0
        have e0 : (PP.1 : ℝ) = (x 1 : ℝ) * z 2 - (x 2 : ℝ) * z 1 := by simp [hPP]
        have e1 : (PP.2.1 : ℝ) = (x 2 : ℝ) * z 0 - (x 0 : ℝ) * z 2 := by simp [hPP]
        have e2 : (PP.2.2 : ℝ) = (x 0 : ℝ) * z 1 - (x 1 : ℝ) * z 0 := by simp [hPP]
        have hbox : PP ∈ box H := by
          have conv : ∀ m : ℤ, |(m:ℝ)| ≤ H → |m| ≤ (H:ℤ) := fun m hm => by exact_mod_cast hm
          refine mem_box.mpr ⟨hPP0, conv _ ?_, conv _ ?_, conv _ ?_⟩
          · rw [e0]; exact le_trans q0 hT'
          · rw [e1]; exact le_trans q1 hT'
          · rw [e2]; exact le_trans q2 hT'
        have hlow := hHbox PP hbox
        have hup : |pairing P PP| ≤ 2 * (δ * δ') := by
          unfold pairing
          rw [e0, e1, e2, mul_comm ((x 2 : ℝ) * z 0 - (x 0 : ℝ) * z 2),
            mul_comm ((x 0 : ℝ) * z 1 - (x 1 : ℝ) * z 0)]
          exact q3
        linarith
      -- the primitive direction
      have hy1 : ∀ i, 1 ≤ y i := by
        have h := hy
        rw [hF, Finset.mem_filter] at h
        exact (hlate y (hmem2 y h.1).1).2.2.2
      set g : ℕ := Finset.univ.gcd y with hg
      have hg0 : g ≠ 0 := by
        intro h
        rw [hg, Finset.gcd_eq_zero_iff] at h
        have h1 := h 0 (Finset.mem_univ _)
        have h2 := hy1 0
        omega
      obtain ⟨w, hw, hw1⟩ := Finset.extract_gcd y (Finset.univ_nonempty (α := Fin 3))
      have hyw : ∀ i, y i = g * w i := fun i => hw i (Finset.mem_univ i)
      have hwpos : ∀ i, 0 < w i := by
        intro i
        refine Nat.pos_of_ne_zero (fun h => ?_)
        have h1 := hy1 i
        rw [hyw i, h, mul_zero] at h1
        omega
      have hmul : ∀ x ∈ F, ∀ i, x i = (x 0 / w 0) * w i := by
        intro x hx
        have hcr : ∀ i, w 0 * x i = x 0 * w i := by
          intro i
          have h := hpar y hy x hx
          have hz : (y 0 : ℤ) * x i = (x 0 : ℤ) * y i := by
            fin_cases i
            · show (y 0 : ℤ) * x 0 = (x 0 : ℤ) * y 0
              ring
            · show (y 0 : ℤ) * x 1 = (x 0 : ℤ) * y 1
              linear_combination h.2.2
            · show (y 0 : ℤ) * x 2 = (x 0 : ℤ) * y 2
              linear_combination -h.2.1
          have hz' : y 0 * x i = x 0 * y i := by exact_mod_cast hz
          rw [hyw 0, hyw i] at hz'
          apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0)
          calc g * (w 0 * x i) = g * w 0 * x i := by ring
            _ = x 0 * (g * w i) := hz'
            _ = g * (x 0 * w i) := by ring
        have hdvd : w 0 ∣ x 0 := by
          have h1 : w 0 ∣ Finset.univ.gcd (fun i => x 0 * w i) :=
            Finset.dvd_gcd (fun i _ => ⟨x i, (hcr i).symm⟩)
          rwa [Finset.gcd_mul_left, hw1, mul_one, normalize_eq] at h1
        intro i
        obtain ⟨k', hk'⟩ := hdvd
        have e : x 0 / w 0 = k' := by rw [hk']; exact Nat.mul_div_cancel_left _ (hwpos 0)
        rw [e]
        apply Nat.eq_of_mul_eq_mul_left (hwpos 0)
        rw [hcr i, hk']; ring
      set d : (Fin 3 → ℕ) → ℕ := fun x => x 0 / w 0 with hd
      have hinj : Set.InjOn d F := by
        intro x hx z hz h
        funext i
        rw [hmul x hx i, hmul z hz i]
        show d x * w i = d z * w i
        rw [h]
      have h := hray w (F.image d) (by
        intro m hm
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
        have e : (fun i => d x * w i) = x := funext fun i => (hmul x hx i).symm
        rw [e]
        have hxS : x ∈ S := by
          rw [hF, Finset.mem_filter] at hx
          exact (hmem2 x hx.1).1
        exact ⟨(hlate x hxS).2.1, (hS x hxS).2.1⟩)
      rwa [Finset.card_image_of_injOn hinj] at h
    have h := Finset.card_le_mul_card_image_of_maps_to hrange MB hfib
    rw [Finset.card_range] at h
    have h1 : (S2.card : ℝ) ≤ MB * ((⌊2 * L⌋₊ : ℕ) + 1) := by exact_mod_cast h
    refine le_trans h1 ?_
    have h2 : ((⌊2 * L⌋₊ : ℕ) : ℝ) ≤ 2 * L := Nat.floor_le (by positivity)
    push_cast
    have e : 3 * (MB:ℝ) * L = MB * (3 * L) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have e : ((M3 * (2 * J + 1) + 3 * MB : ℕ) : ℝ) * L
      = ((M3 * (2 * J + 1) : ℕ) : ℝ) * L + ((3 * MB : ℕ) : ℝ) * L := by
    push_cast; ring
  rw [e, ← hsplit, Nat.cast_add]
  exact add_le_add hb1 hb2

/-! ### Lemma 6.10: the three periods belong to three different chains -/

set_option maxHeartbeats 1000000 in
/-- For three periods `p i1 ^ (m1^2) < p i2 ^ (m2^2) < p i3 ^ (m3^2)` of arbitrary bases with a
near-resonant vector, all levels being large, the three bases are different. -/
theorem three_chains (B : ℕ) : ∃ T : ℕ, ∀ (i1 i2 i3 : Fin 3) (m1 m2 m3 : ℕ) (a b c : ℤ),
    T ≤ m1 → T ≤ m2 → T ≤ m3 →
    (m1 : ℝ) ^ 2 * P.l i1 < (m2 : ℝ) ^ 2 * P.l i2 →
    (m2 : ℝ) ^ 2 * P.l i2 < (m3 : ℝ) ^ 2 * P.l i3 →
    a ≠ 0 → |a| ≤ B → |b| ≤ B → |c| ≤ B →
    |(a : ℝ) + b * exp (-((m2 : ℝ) ^ 2 * P.l i2 - (m1 : ℝ) ^ 2 * P.l i1))
        + c * exp (-((m3 : ℝ) ^ 2 * P.l i3 - (m1 : ℝ) ^ 2 * P.l i1))|
      < exp (-((m1 : ℝ) * sqrt (P.l i1)) / 2) →
    i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · refine ⟨0, fun i1 i2 i3 m1 m2 m3 a b c _ _ _ _ _ ha haB _ _ _ => ?_⟩
    rw [hB0] at haB
    exact absurd (abs_nonpos_iff.mp (by simpa using haB)) ha
  have hBr : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBpos
  obtain ⟨cs, hcs, K, Ts, hsep⟩ := P.sep B
  set c1 : ℝ := cs / (4 * B * 2 ^ K) with hc1
  have hc1pos : 0 < c1 := by rw [hc1]; positivity
  have hev : ∀ᶠ t : ℝ in atTop, exp (-t / 2) < 1 / 2 ∧ t ^ (2 * K) * exp (-t / 2) < c1 / 2 ∧
      1 ≤ t ∧ log (4 * B) < t ∧ log (2 * B / c1) ≤ log t ∧
      ((2 * K + 1 : ℕ) : ℝ) * log t < 1.6 * t := by
    have h1 : ∀ᶠ t : ℝ in atTop, exp (-t / 2) < 1 / 2 := by
      filter_upwards [pow_exp_small 0 (b := 1/2) (ε := 1/2) (by norm_num) (by norm_num)] with t ht
      have e : -(1/2 : ℝ) * t = -t / 2 := by ring
      rw [e] at ht
      simpa using ht
    have h2 : ∀ᶠ t : ℝ in atTop, t ^ (2 * K) * exp (-t / 2) < c1 / 2 := by
      filter_upwards [pow_exp_small (2*K) (b := 1/2) (ε := c1/2) (by norm_num) (by positivity)] with t ht
      have e : -(1/2 : ℝ) * t = -t / 2 := by ring
      rwa [e] at ht
    have h5 : ∀ᶠ t : ℝ in atTop, log (2 * B / c1) ≤ log t :=
      tendsto_log_atTop.eventually (eventually_ge_atTop _)
    have h6 : ∀ᶠ t : ℝ in atTop, ((2 * K + 1 : ℕ) : ℝ) * log t < 1.6 * t := by
      have h := isLittleO_log_id_atTop.def (c := 1 / ((2 * K + 1 : ℕ) : ℝ))
        (one_div_pos.mpr (by positivity))
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
      rw [norm_of_nonneg (log_nonneg ht1), id, norm_of_nonneg (by linarith : (0:ℝ) ≤ t)] at ht
      have hk : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_left ht hk.le
      have e : ((2 * K + 1 : ℕ) : ℝ) * (1 / ((2 * K + 1 : ℕ) : ℝ) * t) = t := by
        field_simp
      rw [e] at h2
      linarith
    filter_upwards [h1, h2, eventually_ge_atTop (1:ℝ), eventually_gt_atTop (log (4 * B)), h5, h6]
      with t a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp hev
  set T : ℕ := max Ts (⌈2 * t0⌉₊ + 1) with hT
  refine ⟨T, fun i1 i2 i3 m1 m2 m3 a b c hm1 hm2 hm3 o1 o2 ha haB hbB hcB hnear => ?_⟩
  set t : ℝ := (m1 : ℝ) * sqrt (P.l i1) with ht
  set X : ℝ := (m2 : ℝ) ^ 2 * P.l i2 - (m1 : ℝ) ^ 2 * P.l i1 with hX
  set Y : ℝ := (m3 : ℝ) ^ 2 * P.l i3 - (m1 : ℝ) ^ 2 * P.l i1 with hY
  have hbig : t0 ≤ t := by
    have h1 : 2 * t0 ≤ (⌈2 * t0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈2 * t0⌉₊ + 1 ≤ m1 := le_trans (le_max_right _ _) hm1
    have h3 : (⌈2 * t0⌉₊ : ℝ) + 1 ≤ (m1 : ℝ) := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left (sqrt_l_ge P i1) (Nat.cast_nonneg (α := ℝ) m1)
    have h5 : (0:ℝ) ≤ (⌈2 * t0⌉₊ : ℝ) := Nat.cast_nonneg _
    rw [← ht] at h4
    linarith
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ht0 t hbig
  have htpos : 0 < t := lt_of_lt_of_le one_pos e3
  have htsq : t ^ 2 = (m1 : ℝ) ^ 2 * P.l i1 := by
    rw [ht, mul_pow, sq_sqrt (l_pos P i1).le]
  have hX0 : 0 < X := by rw [hX]; linarith
  have hXY : X < Y := by rw [hX, hY]; linarith
  have hbR : |(b : ℝ)| ≤ B := by exact_mod_cast hbB
  have hcR : |(c : ℝ)| ≤ B := by exact_mod_cast hcB
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  -- the second period is at most 4B times the first
  have hexpXY : exp (-Y) ≤ exp (-X) := exp_le_exp.mpr (by linarith)
  have hi : (1 : ℝ) / 2 < 2 * B * exp (-X) := by
    have key : |(a : ℝ)| ≤ |(a : ℝ) + b * exp (-X) + c * exp (-Y)|
        + |(b : ℝ)| * exp (-X) + |(c : ℝ)| * exp (-Y) := by
      have h1 : (a : ℝ) = ((a : ℝ) + b * exp (-X) + c * exp (-Y))
          + -(b * exp (-X)) + -(c * exp (-Y)) := by ring
      calc |(a : ℝ)| = |((a : ℝ) + b * exp (-X) + c * exp (-Y))
              + -(b * exp (-X)) + -(c * exp (-Y))| := by rw [← h1]
        _ ≤ |(a : ℝ) + b * exp (-X) + c * exp (-Y)| + |-(b * exp (-X))| + |-(c * exp (-Y))| :=
          abs_add_three _ _ _
        _ = _ := by
          rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos (exp_pos (-X)),
            abs_of_pos (exp_pos (-Y))]
    have hb' : |(b : ℝ)| * exp (-X) ≤ B * exp (-X) := mul_le_mul_of_nonneg_right hbR (exp_pos _).le
    have hc' : |(c : ℝ)| * exp (-Y) ≤ B * exp (-X) :=
      mul_le_mul hcR hexpXY (exp_pos _).le (by positivity)
    linarith
  have hexpX : (1 : ℝ) / (4 * B) < exp (-X) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hXlog : X ≤ log (4 * B) := by
    have h1 := log_lt_log (by positivity) hexpX
    rw [log_exp, one_div, log_inv] at h1
    linarith
  -- two periods of one chain are far apart
  have gap : ∀ (m m' : ℕ) (i : Fin 3), (m : ℝ) ^ 2 * P.l i < (m' : ℝ) ^ 2 * P.l i →
      1.6 * ((m : ℝ) * sqrt (P.l i)) ≤ (m' : ℝ) ^ 2 * P.l i - (m : ℝ) ^ 2 * P.l i := by
    intro m m' i h
    have h1 : (m : ℝ) ^ 2 < (m' : ℝ) ^ 2 := lt_of_mul_lt_mul_right h (l_pos P i).le
    have h2 : m < m' := by
      have h3 : m ^ 2 < m' ^ 2 := by exact_mod_cast h1
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h3
    have h3 : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast h2
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    have h4 : 2 * (m : ℝ) ≤ (m' : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith
    have hs := sqrt_l_ge P i
    have hss := sq_sqrt (l_pos P i).le
    have h5 : 0.8 * sqrt (P.l i) ≤ P.l i := by
      have h6 := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (P.l i))
      rwa [← sq, hss] at h6
    have h7 := mul_le_mul_of_nonneg_right h4 (l_pos P i).le
    have h8 := mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ 2 * m by positivity)
    have e : (2 * (m:ℝ)) * (0.8 * sqrt (P.l i)) = 1.6 * ((m : ℝ) * sqrt (P.l i)) := by ring
    have e' : ((m' : ℝ) ^ 2 - (m : ℝ) ^ 2) * P.l i
        = (m' : ℝ) ^ 2 * P.l i - (m : ℝ) ^ 2 * P.l i := by ring
    linarith
  have hlogt : log t ≤ t := log_le_self htpos.le
  have h12 : i1 ≠ i2 := by
    intro h
    have o1' : (m1 : ℝ) ^ 2 * P.l i1 < (m2 : ℝ) ^ 2 * P.l i1 := by
      have o := o1
      rwa [← h] at o
    have h1 := gap m1 m2 i1 o1'
    have e : (m2 : ℝ) ^ 2 * P.l i1 - (m1 : ℝ) ^ 2 * P.l i1 = X := by rw [hX, ← h]
    rw [e, ← ht] at h1
    linarith
  have hTs1 : Ts ≤ m1 := le_trans (le_max_left _ _) hm1
  have hTs2 : Ts ≤ m2 := le_trans (le_max_left _ _) hm2
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have hab : c1 / t ^ (2 * K) ≤ |(a : ℝ) + b * exp (-X)| := by
    have hs := hsep i1 i2 h12 m1 m2 hTs1 hTs2 o1 a b (Or.inl ha) haB hbB
    rw [← hX] at hs
    have e' : (m2 : ℝ) ^ 2 * P.l i2 = t ^ 2 + X := by rw [htsq, hX]; ring
    rw [e'] at hs
    have hfac : (a : ℝ) + b * exp (-X) = exp (-X) * ((a : ℝ) * exp X + b) := by
      rw [exp_neg]; field_simp
    rw [hfac, abs_mul, abs_of_pos (exp_pos _)]
    have hlog4 : X ≤ t ^ 2 := by linarith
    have hden : (t ^ 2 + X) ^ K ≤ 2 ^ K * t ^ (2 * K) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) K
    have h1 : cs / (2 ^ K * t ^ (2 * K)) ≤ |(a : ℝ) * exp X + b| :=
      le_trans (div_le_div_of_nonneg_left hcs.le (by positivity) hden) hs
    have h2 : 1 / (4 * (B : ℝ)) * (cs / (2 ^ K * t ^ (2 * K))) ≤ exp (-X) * |(a : ℝ) * exp X + b| :=
      mul_le_mul hexpX.le h1 (by positivity) (exp_pos _).le
    have h3 : c1 / t ^ (2 * K) = 1 / (4 * (B : ℝ)) * (cs / (2 ^ K * t ^ (2 * K))) := by
      rw [hc1]; field_simp
    rw [h3]; exact h2
  have hsmall : exp (-t / 2) ≤ c1 / t ^ (2 * K) / 2 := by
    have h1 : exp (-t / 2) ≤ (c1 / 2) / t ^ (2 * K) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 : (c1 / 2) / t ^ (2 * K) = c1 / t ^ (2 * K) / 2 := by ring
    linarith
  have hcY : c1 / t ^ (2 * K) / 2 ≤ |(c : ℝ)| * exp (-Y) := by
    have h1 : |(a : ℝ) + b * exp (-X)| ≤ |(a : ℝ) + b * exp (-X) + c * exp (-Y)|
        + |(c : ℝ)| * exp (-Y) := by
      have e : (a : ℝ) + b * exp (-X) = ((a : ℝ) + b * exp (-X) + c * exp (-Y))
          - c * exp (-Y) := by ring
      calc |(a : ℝ) + b * exp (-X)| = |((a : ℝ) + b * exp (-X) + c * exp (-Y))
              - c * exp (-Y)| := by rw [← e]
        _ ≤ |(a : ℝ) + b * exp (-X) + c * exp (-Y)| + |(c : ℝ) * exp (-Y)| := abs_sub _ _
        _ = _ := by rw [abs_mul (c : ℝ), abs_of_pos (exp_pos (-Y))]
    linarith
  have hYlog : Y ≤ ((2 * K + 1 : ℕ) : ℝ) * log t := by
    have hexpY : c1 / (2 * B * t ^ (2 * K)) ≤ exp (-Y) := by
      have h1 : c1 / t ^ (2 * K) / 2 ≤ B * exp (-Y) :=
        le_trans hcY (mul_le_mul_of_nonneg_right hcR (exp_pos _).le)
      have h2 : c1 / (2 * B * t ^ (2 * K)) = (c1 / t ^ (2 * K) / 2) / B := by field_simp
      rw [h2, div_le_iff₀ (by positivity)]
      linarith
    have h1 := log_le_log (by positivity) hexpY
    rw [log_exp] at h1
    have h2 : log (c1 / (2 * B * t ^ (2 * K)))
        = -(log (2 * B / c1)) - ((2 * K : ℕ) : ℝ) * log t := by
      have e : c1 / (2 * B * t ^ (2 * K)) = (2 * B / c1)⁻¹ * (t ^ (2 * K))⁻¹ := by field_simp
      rw [e, log_mul (by positivity) (by positivity), log_inv, log_inv, log_pow]
      ring
    rw [h2] at h1
    push_cast at h1 ⊢
    linarith
  have h13 : i1 ≠ i3 := by
    intro h
    have o13' : (m1 : ℝ) ^ 2 * P.l i1 < (m3 : ℝ) ^ 2 * P.l i1 := by
      have o := lt_trans o1 o2
      rwa [← h] at o
    have h1 := gap m1 m3 i1 o13'
    have e : (m3 : ℝ) ^ 2 * P.l i1 - (m1 : ℝ) ^ 2 * P.l i1 = Y := by rw [hY, ← h]
    rw [e, ← ht] at h1
    linarith
  have h23 : i2 ≠ i3 := by
    intro h
    have o2' : (m2 : ℝ) ^ 2 * P.l i2 < (m3 : ℝ) ^ 2 * P.l i2 := by
      have o := o2
      rwa [← h] at o
    have h1 := gap m2 m3 i2 o2'
    have e : (m3 : ℝ) ^ 2 * P.l i2 - (m2 : ℝ) ^ 2 * P.l i2 = Y - X := by rw [hY, hX, ← h]; ring
    rw [e] at h1
    have h2 : t ≤ (m2 : ℝ) * sqrt (P.l i2) := by
      have h3 : t ^ 2 ≤ ((m2 : ℝ) * sqrt (P.l i2)) ^ 2 := by
        rw [htsq, mul_pow, sq_sqrt (l_pos P i2).le]; exact o1.le
      exact (sq_le_sq₀ htpos.le (mul_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _))).mp h3
    linarith
  exact ⟨h12, h13, h23⟩

end ThreePrimesIndepM20
