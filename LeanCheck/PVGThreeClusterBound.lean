import Mathlib

/-!
# PVGthree, Section 6.2: the cluster bound for other sequences

Let `s` be a positive sequence with `s (n+1) / s n → ∞`, let `M i → ∞` and `P_i = {M_i h : 1 ≤ h ≤ i}`.
Suppose that for every `C ≥ 1` and all large `i` at most `q` terms of `s` lie in `[M_i / C, C i M_i]`.
Then every member of the ideal meets `P_i` in at most `(#F+1)^q` points (large `i`).

Formal form. A point of a piece `[-m,m] + a_1 S_s + ... + a_k S_s` is written as `t + ∑_{n ∈ E} c_n s_n`
with `|t| ≤ m`, `#E ≤ k` and every coefficient `c_n` in the finite set `F` of the nonzero numbers
`∑ ε_j a_j`, `ε_j ∈ {-1,0,1}`; `GroupedPiece` is that form, for an arbitrary finite set `F` of nonzero
reals, and `piece_subset` shows that the points of the piece are of this form.
As in the article, the sequence is normalized: `s 0 ≥ 1` and `s (n+1) ≥ 4 s n` (changing finitely many terms
does not change the ideal). The window condition is stated with a finite set `W` of at most `q` indices
that contains every index of a term in the window.
-/

namespace PVG
namespace Three
open Filter Finset

/-- The grouped form of a point of a piece. -/
def GroupedPiece (s : ℕ → ℝ) (m : ℝ) (k : ℕ) (F : Finset ℝ) (z : ℝ) : Prop :=
  ∃ (t : ℝ) (E : Finset ℕ) (c : ℕ → ℝ), |t| ≤ m ∧ E.card ≤ k ∧ (∀ n ∈ E, c n ∈ F) ∧
    z = t + ∑ n ∈ E, c n * s n

section Dominant

variable {s : ℕ → ℝ}

lemma s_pos (hs1 : 1 ≤ s 0) (hs4 : ∀ n, 4 * s n ≤ s (n + 1)) : ∀ n, 0 < s n := by
  intro n
  induction n with
  | zero => linarith
  | succ n ih => have := hs4 n; linarith

lemma s_mono (hs1 : 1 ≤ s 0) (hs4 : ∀ n, 4 * s n ≤ s (n + 1)) : Monotone s := by
  apply monotone_nat_of_le_succ
  intro n
  have := hs4 n
  have := s_pos hs1 hs4 n
  linarith

/-- The largest index dominates a sum with at most `k` terms. -/
lemma dominant (hs1 : 1 ≤ s 0) (hs4 : ∀ n, 4 * s n ≤ s (n + 1)) {c0 c1 r : ℝ} {k N1 : ℕ}
    (hc0 : 0 < c0) (hr : ∀ n, N1 ≤ n → r * s n ≤ s (n + 1)) (hkc : 2 * k * c1 ≤ r * c0)
    (E : Finset ℕ) (c : ℕ → ℝ) (hE : E.card ≤ k) (hc : ∀ n ∈ E, c0 ≤ |c n| ∧ |c n| ≤ c1)
    {N : ℕ} (hN : N ∈ E) (hmax : ∀ n ∈ E, n ≤ N) (hN1 : N1 < N) :
    c0 / 2 * s N ≤ |∑ n ∈ E, c n * s n| := by
  have hpos := s_pos hs1 hs4
  have hmono := s_mono hs1 hs4
  have hsplit : ∑ n ∈ E, c n * s n = c N * s N + ∑ n ∈ E.erase N, c n * s n :=
    (Finset.add_sum_erase E (fun n => c n * s n) hN).symm
  have hc1 : 0 ≤ c1 := by
    have := (hc N hN)
    linarith [this.1, this.2]
  have hNm : N - 1 + 1 = N := by omega
  have hrest : |∑ n ∈ E.erase N, c n * s n| ≤ k * (c1 * s (N - 1)) := by
    calc |∑ n ∈ E.erase N, c n * s n|
        ≤ ∑ n ∈ E.erase N, |c n * s n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ E.erase N, c1 * s (N - 1) := by
          apply Finset.sum_le_sum
          intro n hn
          have hnE := Finset.mem_of_mem_erase hn
          have hne := Finset.ne_of_mem_erase hn
          have hle : n ≤ N - 1 := by
            have := hmax n hnE
            omega
          rw [abs_mul, abs_of_pos (hpos n)]
          exact mul_le_mul (hc n hnE).2 (hmono hle) (hpos n).le hc1
      _ = (E.erase N).card * (c1 * s (N - 1)) := by simp
      _ ≤ k * (c1 * s (N - 1)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hc1 (hpos _).le)
          have : (E.erase N).card ≤ E.card := Finset.card_erase_le
          exact_mod_cast le_trans this hE
  have h1 : r * s (N - 1) ≤ s N := by
    have := hr (N - 1) (by omega)
    rwa [hNm] at this
  have hkey : (k : ℝ) * (c1 * s (N - 1)) ≤ c0 / 2 * s N := by
    have h2 : (k : ℝ) * c1 * 2 * s (N - 1) ≤ r * c0 * s (N - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (hpos _).le
    have h3 : c0 * (r * s (N - 1)) ≤ c0 * s N := mul_le_mul_of_nonneg_left h1 hc0.le
    nlinarith
  have hcN : c0 * s N ≤ |c N * s N| := by
    rw [abs_mul, abs_of_pos (hpos N)]
    exact mul_le_mul_of_nonneg_right (hc N hN).1 (hpos N).le
  have habs : |c N * s N| ≤ |∑ n ∈ E, c n * s n| + |∑ n ∈ E.erase N, c n * s n| := by
    have := abs_add_le (∑ n ∈ E, c n * s n) (-(∑ n ∈ E.erase N, c n * s n))
    have e : ∑ n ∈ E, c n * s n + -(∑ n ∈ E.erase N, c n * s n) = c N * s N := by
      rw [hsplit]; ring
    rw [e, abs_neg] at this
    exact this
  nlinarith

end Dominant

set_option maxHeartbeats 1000000 in
open Classical in
/-- The cluster bound for other sequences (Section 6.2 of `PVGthree.tex`). -/
theorem cluster_bound
    (s : ℕ → ℝ) (hs1 : 1 ≤ s 0) (hs4 : ∀ n, 4 * s n ≤ s (n + 1))
    (hs : Tendsto (fun n => s (n + 1) / s n) atTop atTop)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (q : ℕ)
    (hwin : ∀ C : ℝ, 1 ≤ C → ∀ᶠ i : ℕ in atTop, ∃ W : Finset ℕ, W.card ≤ q ∧
        ∀ n, M i / C ≤ s n → s n ≤ C * i * M i → n ∈ W)
    (m : ℝ) (k : ℕ) (F : Finset ℝ) (hF : ∀ f ∈ F, f ≠ 0) :
    ∀ᶠ i : ℕ in atTop,
      ((Finset.Icc 1 i).filter (fun h : ℕ => GroupedPiece s m k F (M i * h))).card ≤
        (F.card + 1) ^ q := by
  classical
  have hpos := s_pos hs1 hs4
  have hmono := s_mono hs1 hs4
  -- constants
  set c1 : ℝ := ∑ f ∈ F, |f| with hc1def
  set c0 : ℝ := 1 / (1 + ∑ f ∈ F, 1 / |f|) with hc0def
  have hsum0 : 0 ≤ ∑ f ∈ F, 1 / |f| := Finset.sum_nonneg (fun f _ => by positivity)
  have hc0 : 0 < c0 := by positivity
  have hcF : ∀ f ∈ F, c0 ≤ |f| ∧ |f| ≤ c1 := by
    intro f hf
    have hfpos : 0 < |f| := abs_pos.mpr (hF f hf)
    constructor
    · have h1 : 1 / |f| ≤ ∑ g ∈ F, 1 / |g| :=
        Finset.single_le_sum (f := fun g => 1 / |g|) (fun g _ => by positivity) hf
      rw [hc0def, div_le_iff₀ (by positivity)]
      have : 1 ≤ |f| * (1 + ∑ g ∈ F, 1 / |g|) := by
        have : |f| * (1 / |f|) = 1 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left h1 hfpos.le]
      linarith
    · exact Finset.single_le_sum (f := fun g => |g|) (fun g _ => abs_nonneg g) hf
  have hc1 : 0 ≤ c1 := Finset.sum_nonneg (fun f _ => abs_nonneg f)
  -- the ratio r and the index N1
  set r : ℝ := 2 * k * c1 / c0 with hrdef
  have hkc : 2 * (k : ℝ) * c1 ≤ r * c0 := by
    rw [hrdef, div_mul_cancel₀ _ hc0.ne']
  have hrev : ∀ᶠ n : ℕ in atTop, r ≤ s (n + 1) / s n := hs.eventually_ge_atTop r
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hrev
  have hr : ∀ n, N1 ≤ n → r * s n ≤ s (n + 1) := by
    intro n hn
    have := hN1 n hn
    rwa [le_div_iff₀ (hpos n)] at this
  -- the constant C and the bound for the first terms
  set C : ℝ := max 1 (max (4 / c0) (4 * k * c1)) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : 4 / c0 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : 4 * k * c1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  set B0 : ℝ := ∑ n ∈ Finset.range (N1 + 1), s n with hB0
  have hB0le : ∀ n, n ≤ N1 → s n ≤ B0 := by
    intro n hn
    exact Finset.single_le_sum (f := s) (fun j _ => (hpos j).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  -- the large `i`
  have e1 := hwin C hC1
  have e2 : ∀ᶠ i : ℕ in atTop, 4 * |m| < M i := hM.eventually_gt_atTop _
  have e3 : ∀ᶠ i : ℕ in atTop, B0 < M i := hM.eventually_gt_atTop _
  have e4 : ∀ᶠ i : ℕ in atTop, 1 ≤ i := eventually_ge_atTop 1
  filter_upwards [e1, e2, e3, e4] with i hW hMm hMB hi1
  obtain ⟨W, hWcard, hWmem⟩ := hW
  have hMpos : 0 < M i := lt_of_le_of_lt (by positivity) hMm
  -- every point of the piece in the cluster is described by a function on `W`
  have key : ∀ h ∈ (Finset.Icc 1 i).filter (fun h : ℕ => GroupedPiece s m k F (M i * h)),
      ∃ d : W → ℝ, d ∈ Fintype.piFinset (fun _ : W => insert (0 : ℝ) F) ∧
        |M i * h - ∑ n : W, d n * s n| < M i / 2 := by
    intro h hh
    obtain ⟨hhI, hgp⟩ := Finset.mem_filter.mp hh
    obtain ⟨t, E, c, ht, hEk, hcF', hz⟩ := hgp
    have hm0 : 0 ≤ m := le_trans (abs_nonneg t) ht
    have hhI' : 1 ≤ h ∧ h ≤ i := Finset.mem_Icc.mp hhI
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hhI'.1
    have hhi : (h : ℝ) ≤ i := by exact_mod_cast hhI'.2
    have hz0 : 0 < M i * h := by positivity
    have hzle : M i * h ≤ M i * i := mul_le_mul_of_nonneg_left hhi hMpos.le
    -- Claim 1: all terms are at most `C i M_i`
    have claim1 : ∀ n ∈ E, s n ≤ C * i * M i := by
      intro n hn
      by_contra hbig
      replace hbig := not_le.mp hbig
      have hne : E.Nonempty := ⟨n, hn⟩
      set N := E.max' hne with hNdef
      have hNE : N ∈ E := Finset.max'_mem E hne
      have hnN : n ≤ N := Finset.le_max' E n hn
      have hsN : C * i * M i < s N := lt_of_lt_of_le hbig (hmono hnN)
      have hiM : (1 : ℝ) * M i ≤ i * M i := by
        have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        nlinarith
      have hCiM : M i ≤ C * i * M i := by
        have : (1 : ℝ) ≤ C * i := by
          have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
          nlinarith
        nlinarith
      have hN1' : N1 < N := by
        by_contra hle
        replace hle := not_lt.mp hle
        have := hB0le N hle
        linarith
      have hdom := dominant (s := s) hs1 hs4 (c0 := c0) (c1 := c1) (r := r) (k := k) (N1 := N1)
        hc0 hr hkc E c hEk (fun n hn => hcF _ (hcF' n hn)) hNE (fun n hn => Finset.le_max' E n hn) hN1'
      have hsum : |∑ n ∈ E, c n * s n| ≤ M i * i + |m| := by
        have : ∑ n ∈ E, c n * s n = M i * h - t := by linarith
        rw [this]
        calc |M i * h - t| ≤ |M i * h| + |t| := abs_sub _ _
          _ ≤ M i * i + |m| := by
            rw [abs_of_pos hz0]
            have : |t| ≤ |m| := le_trans ht (le_abs_self m)
            linarith
      have hCc : (4 / c0) * (c0 / 2) = 2 := by field_simp; ring
      have h2 : 2 * (i * M i) ≤ c0 / 2 * s N := by
        have h3 : (4 / c0) * i * M i ≤ C * i * M i := by
          have : 0 ≤ (i : ℝ) * M i := by positivity
          nlinarith
        have : c0 / 2 * (C * i * M i) ≤ c0 / 2 * s N :=
          mul_le_mul_of_nonneg_left hsN.le (by positivity)
        have h5 : c0 / 2 * ((4 / c0) * i * M i) ≤ c0 / 2 * (C * i * M i) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h6 : c0 / 2 * ((4 / c0) * i * M i) = 2 * (i * M i) := by
          field_simp; ring
        linarith
      have : 2 * (i * M i) ≤ M i * i + |m| := by linarith
      have h7 : (i : ℝ) * M i ≥ M i := by
        have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        nlinarith
      have : |m| = m := abs_of_nonneg hm0
      nlinarith
    -- the function `d`
    refine ⟨fun n => if n.1 ∈ E ∧ M i / C ≤ s n.1 then c n.1 else 0, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro n
      by_cases hn : n.1 ∈ E ∧ M i / C ≤ s n.1
      · simp only [hn, and_self, ite_true]
        exact Finset.mem_insert_of_mem (hcF' _ hn.1)
      · simp [hn]
    · -- the sum over `W` is the sum over the large terms
      have hHi : E.filter (fun n => M i / C ≤ s n) ⊆ W := by
        intro n hn
        rw [Finset.mem_filter] at hn
        exact hWmem n hn.2 (claim1 n hn.1)
      have hW1 : ∑ n : W, (if n.1 ∈ E ∧ M i / C ≤ s n.1 then c n.1 else 0) * s n.1
          = ∑ n ∈ E.filter (fun n => M i / C ≤ s n), c n * s n := by
        rw [Finset.sum_coe_sort W (fun n => (if n ∈ E ∧ M i / C ≤ s n then c n else 0) * s n)]
        have : ∀ n, (if n ∈ E ∧ M i / C ≤ s n then c n else 0) * s n
            = if n ∈ E ∧ M i / C ≤ s n then c n * s n else 0 := by
          intro n; split_ifs <;> simp
        simp only [this]
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨hHi (Finset.mem_filter.mpr ⟨h1, h2⟩), h1, h2⟩
      rw [hW1]
      -- the small terms
      have hLo : |∑ n ∈ E.filter (fun n => ¬ (M i / C ≤ s n)), c n * s n| ≤ M i / 4 := by
        have hCpos : 0 < C := lt_of_lt_of_le one_pos hC1
        calc |∑ n ∈ E.filter (fun n => ¬ (M i / C ≤ s n)), c n * s n|
            ≤ ∑ n ∈ E.filter (fun n => ¬ (M i / C ≤ s n)), |c n * s n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ E.filter (fun n => ¬ (M i / C ≤ s n)), c1 * (M i / C) := by
              apply Finset.sum_le_sum
              intro n hn
              rw [Finset.mem_filter] at hn
              rw [abs_mul, abs_of_pos (hpos n)]
              exact mul_le_mul (hcF _ (hcF' n hn.1)).2 (le_of_lt (not_le.mp hn.2))
                (hpos n).le hc1
          _ = (E.filter (fun n => ¬ (M i / C ≤ s n))).card * (c1 * (M i / C)) := by simp
          _ ≤ k * (c1 * (M i / C)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast le_trans (Finset.card_filter_le _ _) hEk
          _ ≤ M i / 4 := by
              have hkc4 : (k : ℝ) * c1 ≤ C / 4 := by linarith
              calc (k : ℝ) * (c1 * (M i / C)) = ((k : ℝ) * c1) * (M i / C) := by ring
                _ ≤ (C / 4) * (M i / C) := mul_le_mul_of_nonneg_right hkc4 (by positivity)
                _ = M i / 4 := by field_simp
      have hsplit : ∑ n ∈ E, c n * s n =
          ∑ n ∈ E.filter (fun n => M i / C ≤ s n), c n * s n +
          ∑ n ∈ E.filter (fun n => ¬ (M i / C ≤ s n)), c n * s n :=
        (Finset.sum_filter_add_sum_filter_not E _ _).symm
      have heq : M i * h - ∑ n ∈ E.filter (fun n => M i / C ≤ s n), c n * s n
          = t + ∑ n ∈ E.filter (fun n => ¬ (M i / C ≤ s n)), c n * s n := by
        rw [hz, hsplit]; ring
      rw [heq]
      calc |t + ∑ n ∈ E.filter (fun n => ¬ (M i / C ≤ s n)), c n * s n|
          ≤ |t| + |∑ n ∈ E.filter (fun n => ¬ (M i / C ≤ s n)), c n * s n| := abs_add_le _ _
        _ < M i / 2 := by
            have : |t| ≤ |m| := le_trans ht (le_abs_self m)
            linarith
  -- the counting
  choose! d hd using key
  have hinj : Set.InjOn d ((Finset.Icc 1 i).filter (fun h : ℕ => GroupedPiece s m k F (M i * h))) := by
    intro h hh h' hh' hdd
    have a1 := (hd h hh).2
    have a2 := (hd h' hh').2
    rw [hdd] at a1
    have hlt : |M i * h - M i * h'| < M i := by
      have : |M i * h - M i * h'| ≤ |M i * h - ∑ n : W, d h' n * s n| +
          |M i * h' - ∑ n : W, d h' n * s n| := by
        have := abs_sub_le (M i * h) (∑ n : W, d h' n * s n) (M i * h')
        rwa [abs_sub_comm (∑ n : W, d h' n * s n) (M i * h')] at this
      linarith
    have h2 : |((h : ℝ) - h')| < 1 := by
      have heq : |M i * h - M i * h'| = M i * |(h : ℝ) - h'| := by
        rw [← mul_sub, abs_mul, abs_of_pos hMpos]
      rw [heq] at hlt
      by_contra hge
      replace hge := not_lt.mp hge
      nlinarith
    have h3 : (h : ℤ) = h' := by
      have : |((h : ℤ) - h' : ℤ)| < 1 := by exact_mod_cast h2
      have := abs_lt.mp this
      omega
    exact_mod_cast h3
  have hmaps : ∀ h ∈ (Finset.Icc 1 i).filter (fun h : ℕ => GroupedPiece s m k F (M i * h)),
      d h ∈ Fintype.piFinset (fun _ : W => insert (0 : ℝ) F) := fun h hh => (hd h hh).1
  have hcard := Finset.card_le_card_of_injOn d hmaps hinj
  refine le_trans hcard ?_
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  calc (insert (0 : ℝ) F).card ^ W.card ≤ (F.card + 1) ^ W.card :=
        Nat.pow_le_pow_left (Finset.card_insert_le _ _) _
    _ ≤ (F.card + 1) ^ q := Nat.pow_le_pow_right (Nat.succ_pos _) hWcard

/-! ## The pieces of the ideal -/

/-- `S_s = {0} ∪ {± s_n}`. -/
def SS (s : ℕ → ℝ) : Set ℝ := {x | x = 0 ∨ ∃ n, x = s n ∨ x = -s n}

/-- A point of the piece `[-m,m] + a_1 S_s + ... + a_k S_s`. -/
def InPiece (s : ℕ → ℝ) (m : ℝ) (k : ℕ) (a : Fin k → ℝ) (z : ℝ) : Prop :=
  ∃ (t : ℝ) (e : Fin k → ℝ), |t| ≤ m ∧ (∀ j, e j ∈ SS s) ∧ z = t + ∑ j, a j * e j

open Classical in
/-- The nonzero numbers `∑ σ_j a_j` with `σ_j ∈ {-1,0,1}`. -/
noncomputable def coeffSet (k : ℕ) (a : Fin k → ℝ) : Finset ℝ :=
  ((Fintype.piFinset fun _ : Fin k => ({-1, 0, 1} : Finset ℝ)).image
    fun σ => ∑ j, σ j * a j).erase 0

lemma coeffSet_ne_zero (k : ℕ) (a : Fin k → ℝ) : ∀ f ∈ coeffSet k a, f ≠ 0 := by
  classical
  intro f hf
  exact (Finset.mem_erase.mp hf).1

open Classical in
/-- Grouping equal indices: a point of the piece has the grouped form, with the coefficients in
`coeffSet k a`. -/
theorem piece_subset (s : ℕ → ℝ) (m : ℝ) (k : ℕ) (a : Fin k → ℝ) (z : ℝ)
    (h : InPiece s m k a z) : GroupedPiece s m k (coeffSet k a) z := by
  obtain ⟨t, e, ht, he, hz⟩ := h
  have hex : ∀ j, ∃ (σ : ℝ) (n : ℕ), σ ∈ ({-1, 0, 1} : Finset ℝ) ∧ e j = σ * s n := by
    intro j
    rcases he j with h0 | ⟨n, h1 | h2⟩
    · exact ⟨0, 0, by simp, by simp [h0]⟩
    · exact ⟨1, n, by simp, by simp [h1]⟩
    · exact ⟨-1, n, by simp, by simp [h2]⟩
  choose σ n hσ hσe using hex
  set c : ℕ → ℝ := fun x => ∑ j, (if n j = x then σ j else 0) * a j with hc
  set T : Finset ℕ := Finset.univ.image n with hT
  set E : Finset ℕ := T.filter (fun x => c x ≠ 0) with hE
  refine ⟨t, E, c, ht, ?_, ?_, ?_⟩
  · calc E.card ≤ T.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    unfold coeffSet
    rw [Finset.mem_erase]
    refine ⟨hx'.2, ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun j => if n j = x then σ j else 0, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : n j = x
    · simpa [hj] using hσ j
    · simp [hj]
  · have h1 : ∑ j, a j * e j = ∑ j, a j * (σ j * s (n j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hσe j]
    have h2 : ∑ j, a j * (σ j * s (n j)) = ∑ x ∈ T, c x * s x := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k))) (t := T) (g := n)
        (fun j _ => Finset.mem_image_of_mem n (Finset.mem_univ j))]
      apply Finset.sum_congr rfl
      intro x _
      have : ∀ j ∈ (Finset.univ.filter fun j => n j = x), a j * (σ j * s (n j)) = (σ j * a j) * s x := by
        intro j hj
        have := (Finset.mem_filter.mp hj).2
        rw [this]; ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hc]
      simp only
      rw [Finset.sum_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    have h3 : ∑ x ∈ E, c x * s x = ∑ x ∈ T, c x * s x := by
      apply Finset.sum_filter_of_ne
      intro x _ hne hc0
      exact hne (by rw [hc0]; ring)
    rw [hz, h1, h2, h3]

open Classical in
/-- The cluster bound for the points of the piece (Section 6.2 of `PVGthree.tex`). -/
theorem cluster_bound_piece
    (s : ℕ → ℝ) (hs1 : 1 ≤ s 0) (hs4 : ∀ n, 4 * s n ≤ s (n + 1))
    (hs : Tendsto (fun n => s (n + 1) / s n) atTop atTop)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) (q : ℕ)
    (hwin : ∀ C : ℝ, 1 ≤ C → ∀ᶠ i : ℕ in atTop, ∃ W : Finset ℕ, W.card ≤ q ∧
        ∀ n, M i / C ≤ s n → s n ≤ C * i * M i → n ∈ W)
    (m : ℝ) (k : ℕ) (a : Fin k → ℝ) :
    ∀ᶠ i : ℕ in atTop,
      ((Finset.Icc 1 i).filter (fun h : ℕ => InPiece s m k a (M i * h))).card ≤
        ((coeffSet k a).card + 1) ^ q := by
  filter_upwards [cluster_bound s hs1 hs4 hs M hM q hwin m k (coeffSet k a) (coeffSet_ne_zero k a)]
    with i hi
  refine le_trans (Finset.card_le_card ?_) hi
  intro h hh
  rw [Finset.mem_filter] at hh ⊢
  exact ⟨hh.1, piece_subset s m k a _ hh.2⟩

/-! ## The sequence `2^{n^2}`

With `s n = 2^((n+1)^2)` (the numbers `2^{n^2}`, `n ≥ 1`, from the index `0`) and `M i = 2^(4 i^2)`, the
windows hold at most one term, `q = 1`. So the bound is that of Theorem 8.11 of the full article, with the
constant `#F + 1` in place of `3^k`. -/

/-- `s2 n = 2^((n+1)^2)`. -/
noncomputable def s2 (n : ℕ) : ℝ := 2 ^ ((n + 1) ^ 2)

/-- `M2 i = 2^(4 i^2)`. -/
noncomputable def M2 (i : ℕ) : ℝ := 2 ^ (4 * i ^ 2)

lemma s2_ratio (n : ℕ) : s2 (n + 1) / s2 n = 2 ^ (2 * n + 3) := by
  unfold s2
  rw [div_eq_iff (by positivity), ← pow_add]
  congr 1
  ring

/-- The windows of `2^{n^2}` and `M_i = 2^{4i^2}` hold at most one term. -/
lemma window_two_pow_sq (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ i : ℕ in atTop, ∃ W : Finset ℕ, W.card ≤ 1 ∧
      ∀ n, M2 i / C ≤ s2 n → s2 n ≤ C * i * M2 i → n ∈ W := by
  filter_upwards [eventually_ge_atTop (⌈C⌉₊ + 1)] with i hi
  have hCi : C < i := by
    have := Nat.le_ceil C
    have : (⌈C⌉₊ + 1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hCpos : 0 < C := by linarith
  have hi1 : 1 ≤ i := by omega
  have hlt : (i : ℝ) < 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
  have hA : C < 2 ^ (4 * i - 1) := by
    have : (2 : ℝ) ^ i ≤ 2 ^ (4 * i - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hB : C * i < 2 ^ (4 * i + 1) := by
    have h1 : (2 : ℝ) ^ (4 * i + 1) ≥ 2 ^ i * 2 ^ i := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : C * i ≤ i * i := by nlinarith
    have h3 : (i : ℝ) * i < 2 ^ i * 2 ^ i := by
      apply mul_lt_mul'' hlt hlt (by positivity) (by positivity)
    linarith
  refine ⟨{2 * i - 1}, by simp, ?_⟩
  intro n h1 h2
  rw [Finset.mem_singleton]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlo | hhi
  · -- `n + 1 ≤ 2 i - 1`
    have hsq : (n + 1) ^ 2 + (4 * i - 1) ≤ 4 * i ^ 2 := by
      have : n + 1 ≤ 2 * i - 1 := by omega
      have h5 : (n + 1) ^ 2 ≤ (2 * i - 1) ^ 2 := Nat.pow_le_pow_left this 2
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [this] at h5
      have : 4 * (j + 1) - 1 = 4 * j + 3 := by omega
      rw [this]
      nlinarith
    have h6 : s2 n * 2 ^ (4 * i - 1) ≤ M2 i := by
      unfold s2 M2
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hsq
    have h7 : M2 i / C * 2 ^ (4 * i - 1) ≤ M2 i := by
      calc M2 i / C * 2 ^ (4 * i - 1) ≤ s2 n * 2 ^ (4 * i - 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ M2 i := h6
    have hM : 0 < M2 i := by unfold M2; positivity
    have : M2 i * 2 ^ (4 * i - 1) ≤ M2 i * C := by
      have := mul_le_mul_of_nonneg_left h7 hCpos.le
      calc M2 i * 2 ^ (4 * i - 1) = C * (M2 i / C * 2 ^ (4 * i - 1)) := by field_simp
        _ ≤ C * M2 i := this
        _ = M2 i * C := by ring
    nlinarith
  · -- `n + 1 ≥ 2 i + 1`
    have hsq : 4 * i ^ 2 + (4 * i + 1) ≤ (n + 1) ^ 2 := by
      have : 2 * i + 1 ≤ n + 1 := by omega
      have h5 : (2 * i + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left this 2
      nlinarith
    have h6 : M2 i * 2 ^ (4 * i + 1) ≤ s2 n := by
      unfold s2 M2
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hsq
    have hM : 0 < M2 i := by unfold M2; positivity
    have : M2 i * (C * i) < M2 i * 2 ^ (4 * i + 1) := mul_lt_mul_of_pos_left hB hM
    nlinarith

open Classical in
/-- The cluster bound for `2^{n^2}` (Theorem 8.11 of the full article, with another constant). -/
theorem cluster_bound_two_pow_sq (m : ℝ) (k : ℕ) (a : Fin k → ℝ) :
    ∀ᶠ i : ℕ in atTop,
      ((Finset.Icc 1 i).filter (fun h : ℕ => InPiece s2 m k a (M2 i * h))).card ≤
        ((coeffSet k a).card + 1) ^ 1 := by
  apply cluster_bound_piece s2 (by unfold s2; norm_num) _ _ M2 _ 1 window_two_pow_sq m k a
  · intro n
    unfold s2
    have hexp : (n + 1) ^ 2 + 2 ≤ (n + 1 + 1) ^ 2 := by
      have h1 : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
      omega
    have : (2 : ℝ) ^ ((n + 1) ^ 2) * 4 ≤ 2 ^ ((n + 1 + 1) ^ 2) := by
      calc (2 : ℝ) ^ ((n + 1) ^ 2) * 4 = 2 ^ ((n + 1) ^ 2 + 2) := by rw [pow_add]; norm_num
        _ ≤ 2 ^ ((n + 1 + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
    calc 4 * (2 : ℝ) ^ ((n + 1) ^ 2) = 2 ^ ((n + 1) ^ 2) * 4 := by ring
      _ ≤ 2 ^ ((n + 1 + 1) ^ 2) := this
  · have : (fun n => s2 (n + 1) / s2 n) = fun n => (2 : ℝ) ^ (2 * n + 3) := by
      funext n; exact s2_ratio n
    rw [this]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  · unfold M2
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_atTop_mono (fun n => by simp only [id]; nlinarith) tendsto_id)

end Three
end PVG
