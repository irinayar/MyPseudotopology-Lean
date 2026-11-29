import LeanCheck.ThreePrimesWindowsM25
import LeanCheck.ThreePrimesIndepM20

/-!
# The loss: every factor (diagonal density for three bases, Section 6.5)

* periods are pairs (chain, level); `Next` is the next period of the whole list;
* `growth`, `growth3`: later periods grow geometrically;
* `line_lemma` (Lemma 6.16) and the heavy entry of a tight triple;
* the choice of the windows (`phi`) and the one-step bound for `log f_i` (`step_bound`);
* `loss_theorem` (Theorem 6.17), `realised_count` (Corollary 6.18);
* `count_relation`: the counting relation between the two counts.

The new classical input is `SepG`, the two-term separation lemma (Lemma 6.2 of the article) with
coefficients up to `D`; it is a hypothesis.
-/

namespace ThreePrimesLossM26

open Real Filter Finset
open ThreePrimesCountsM18 (Logs)
open ThreePrimesKernelsM22
open ThreePrimesShiftsM23 (qq Buffered qq_ge qq_dvd khat)
open ThreePrimesSupportM24 (MM Qmax V0 KP mkKer V0_eq_Vf)
open ThreePrimesWindowsM25

/-- A period is a chain together with a level. -/
abbrev Per := Fin 3 × ℕ

variable (ps : Fin 3 → ℕ) [∀ i, NeZero (ps i)] (P : Logs)

/-- `log` of the period. -/
noncomputable def lam (e : Per) : ℝ := (e.2 : ℝ) ^ 2 * P.l e.1

/-- `t = sqrt (log Q)`. -/
noncomputable def tp (e : Per) : ℝ := sqrt (lam P e)

noncomputable def xx (e : Per) : ℝ := log (2 + tp P e)

/-- The period itself. -/
def QQ (e : Per) : ℕ := qq (ps e.1) e.2

instance (e : Per) : NeZero (QQ ps e) := by unfold QQ; infer_instance

/-- The two-term separation lemma (Lemma 6.2), for late periods. -/
def SepG : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ, ∀ i j : Fin 3, i ≠ j → ∀ m m' : ℕ, T ≤ m → T ≤ m' →
  (m : ℝ) ^ 2 * P.l i < (m' : ℝ) ^ 2 * P.l j → ∀ D : ℝ, 1 ≤ D → log D < (m : ℝ) ^ 2 * P.l i →
  ∀ a d : ℤ, (a ≠ 0 ∨ d ≠ 0) → |(a : ℝ)| ≤ D → |(d : ℝ)| ≤ D →
    exp (-(C * (1 + log D) * (1 + log ((m' : ℝ) ^ 2 * P.l j))))
      ≤ |(a : ℝ) * exp ((m' : ℝ) ^ 2 * P.l j - (m : ℝ) ^ 2 * P.l i) + d|

/-! ### Periods -/

lemma l_pos' (i : Fin 3) : 0 < P.l i := ThreePrimesCountsM18.l_pos P i

lemma lam_nonneg (e : Per) : 0 ≤ lam P e := mul_nonneg (sq_nonneg _) (l_pos' P _).le

lemma tp_sq (e : Per) : tp P e ^ 2 = lam P e := sq_sqrt (lam_nonneg P e)

lemma tp_nonneg (e : Per) : 0 ≤ tp P e := sqrt_nonneg _

lemma tp_eq (e : Per) : tp P e = (e.2 : ℝ) * sqrt (P.l e.1) := by
  unfold tp lam
  rw [sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _)]

lemma tp_mono {e f : Per} (h : lam P e ≤ lam P f) : tp P e ≤ tp P f := sqrt_le_sqrt h

lemma exp_lam (hps : ∀ i, 2 ≤ ps i) (hl : ∀ i, P.l i = log (ps i)) (e : Per) :
    exp (lam P e) = (QQ ps e : ℝ) := by
  have h0 : (0 : ℝ) < ps e.1 := by
    exact_mod_cast lt_of_lt_of_le two_pos (hps e.1)
  have h : lam P e = ((e.2 ^ 2 : ℕ) : ℝ) * log (ps e.1) := by
    unfold lam; rw [hl]; push_cast; ring
  rw [h, exp_nat_mul, exp_log h0]
  unfold QQ qq
  push_cast
  rfl

lemma lam_inj {e f : Per} (he : 1 ≤ e.2) (h : lam P e = lam P f) : e = f := by
  unfold lam at h
  by_cases hi : e.1 = f.1
  · rw [← hi] at h
    have h1 : (e.2 : ℝ) ^ 2 = (f.2 : ℝ) ^ 2 := mul_right_cancel₀ (l_pos' P _).ne' h
    have h2 : e.2 ^ 2 = f.2 ^ 2 := by exact_mod_cast h1
    exact Prod.ext hi (Nat.pow_left_injective two_ne_zero h2)
  · exfalso
    obtain ⟨c, hc, K, hK⟩ := P.twoLog
    set M : ℝ := (e.2 : ℝ) ^ 2 + (f.2 : ℝ) ^ 2 with hM
    have he' : (1 : ℝ) ≤ e.2 := by exact_mod_cast he
    have hMpos : 0 < M := by
      have : (0 : ℝ) < (e.2 : ℝ) ^ 2 := by positivity
      have := sq_nonneg (f.2 : ℝ)
      linarith
    have h1 := hK e.1 f.1 hi ((e.2 : ℤ) ^ 2) ((f.2 : ℤ) ^ 2)
      (Or.inl (pow_ne_zero 2 (by exact_mod_cast (show e.2 ≠ 0 by omega)))) M
      (by push_cast; rw [abs_of_nonneg (sq_nonneg _)]; have := sq_nonneg (f.2 : ℝ); linarith)
      (by push_cast; rw [abs_of_nonneg (sq_nonneg _)]; have := sq_nonneg (e.2 : ℝ); linarith)
    push_cast at h1
    rw [h, sub_self, abs_zero] at h1
    exact absurd h1 (not_le.2 (div_pos hc (pow_pos hMpos _)))

/-- Gap in one chain. -/
lemma gap {e f : Per} (hi : e.1 = f.1) (h : lam P e < lam P f) :
    e.2 < f.2 ∧ lam P e + 1.6 * tp P e * ((f.2 : ℝ) - e.2) ≤ lam P f := by
  have hl0 := l_pos' P e.1
  have h1 : e.2 < f.2 := by
    by_contra hc
    have h2 : (f.2 : ℝ) ≤ e.2 := by exact_mod_cast not_lt.1 hc
    have h3 : lam P f ≤ lam P e := by
      unfold lam
      rw [← hi]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2) hl0.le
    linarith
  refine ⟨h1, ?_⟩
  have h2 : (e.2 : ℝ) + 1 ≤ f.2 := by exact_mod_cast h1
  have hs := ThreePrimesCountsM18.sqrt_l_ge P e.1
  have hss : sqrt (P.l e.1) ^ 2 = P.l e.1 := sq_sqrt hl0.le
  rw [tp_eq]
  unfold lam
  rw [← hi]
  have hm : (0 : ℝ) ≤ e.2 := Nat.cast_nonneg _
  set s := sqrt (P.l e.1) with hsdef
  rw [← hss]
  have h3 : (0 : ℝ) ≤ (f.2 : ℝ) - e.2 := by linarith
  have h4 : 1.6 * ((e.2 : ℝ) * s) ≤ ((f.2 : ℝ) + e.2) * s ^ 2 := by
    have h5 : 1.6 * (e.2 : ℝ) ≤ 2 * (e.2 : ℝ) * s := by
      have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (e.2 : ℝ) by linarith)
      linarith
    have h6 : 2 * (e.2 : ℝ) * s ≤ ((f.2 : ℝ) + e.2) * s :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h7 := mul_le_mul_of_nonneg_right (le_trans h5 h6) (show (0 : ℝ) ≤ s by linarith)
    have e1 : 1.6 * (e.2 : ℝ) * s = 1.6 * ((e.2 : ℝ) * s) := by ring
    have e2 : ((f.2 : ℝ) + e.2) * s * s = ((f.2 : ℝ) + e.2) * s ^ 2 := by ring
    linarith
  have h8 := mul_le_mul_of_nonneg_right h4 h3
  have e3 : ((f.2 : ℝ) + e.2) * s ^ 2 * ((f.2 : ℝ) - e.2)
      = (f.2 : ℝ) ^ 2 * s ^ 2 - (e.2 : ℝ) ^ 2 * s ^ 2 := by ring
  linarith

lemma gap_one {e f : Per} (hi : e.1 = f.1) (h : lam P e < lam P f) :
    lam P e + 1.6 * tp P e ≤ lam P f := by
  obtain ⟨h1, h2⟩ := gap P hi h
  have h3 : (1 : ℝ) ≤ (f.2 : ℝ) - e.2 := by
    have : (e.2 : ℝ) + 1 ≤ f.2 := by exact_mod_cast h1
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1.6 * tp P e by
    have := tp_nonneg P e; positivity)
  linarith

/-! ### Growth of the later periods -/

/-- The list is increasing. -/
def Sorted (L : List Per) : Prop := L.Pairwise (fun a b => lam P a < lam P b)

lemma sorted_nodup {L : List Per} (h : Sorted P L) : L.Nodup :=
  h.imp fun hab heq => by rw [heq] at hab; exact lt_irrefl _ hab

/-- Among the first `k+1` elements, one chain occurs more than `k/3` times. -/
lemma pigeon {L : List Per} (hs : Sorted P L) (k : ℕ) (hk : k < L.length) :
    ∃ F : Finset Per, ∃ i : Fin 3, k / 3 < F.card ∧
      ∀ f ∈ F, f.1 = i ∧ f ∈ L ∧ lam P f ≤ lam P L[k] := by
  have hnd : (L.take (k + 1)).Nodup := (sorted_nodup P hs).sublist (List.take_sublist _ _)
  set T := (L.take (k + 1)).toFinset with hT
  have hcard : T.card = k + 1 := by
    rw [hT, List.toFinset_card_of_nodup hnd, List.length_take]
    omega
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := T) (t := (univ : Finset (Fin 3))) (f := Prod.fst) (n := k / 3)
    (fun _ _ => mem_univ _) (by rw [card_univ, Fintype.card_fin, hcard]; omega)
  refine ⟨T.filter (fun f => f.1 = i), i, hi, fun f hf => ?_⟩
  rw [mem_filter, hT, List.mem_toFinset] at hf
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf.1
  rw [List.length_take] at hj
  rw [List.getElem_take] at hfj
  refine ⟨hf.2, List.mem_of_mem_take hf.1, ?_⟩
  rw [← hfj]
  rcases lt_or_eq_of_le (show j ≤ k by omega) with h | h
  · exact (List.pairwise_iff_getElem.1 hs j k (by omega) hk h).le
  · subst h; exact le_rfl

lemma growth {e : Per} {L : List Per} (hs : Sorted P L) (habove : ∀ f ∈ L, lam P e < lam P f)
    (k : ℕ) (hk : k < L.length) :
    lam P e + 1.6 * tp P e * ((k / 3 : ℕ) : ℝ) ≤ lam P L[k] := by
  have hk0 := habove _ (List.getElem_mem hk)
  rcases Nat.eq_zero_or_pos (k / 3) with h0 | h0
  · rw [h0, Nat.cast_zero, mul_zero, add_zero]
    exact hk0.le
  obtain ⟨F, i, hF, hmem⟩ := pigeon P hs k hk
  have hne : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha, hamin⟩ := F.exists_min_image Prod.snd hne
  obtain ⟨b, hb, hbmax⟩ := F.exists_max_image Prod.snd hne
  have hinj : Set.InjOn Prod.snd (F : Set Per) := fun x hx y hy hxy =>
    Prod.ext ((hmem x hx).1.trans (hmem y hy).1.symm) hxy
  have hsub : F.image Prod.snd ⊆ Finset.Icc a.2 b.2 := by
    intro m hm
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hm
    exact Finset.mem_Icc.2 ⟨hamin f hf, hbmax f hf⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at hc
  have hab : a.2 + k / 3 ≤ b.2 := by omega
  have hai : a.1 = b.1 := (hmem a ha).1.trans (hmem b hb).1.symm
  have halt : lam P a < lam P b := by
    unfold lam
    rw [← hai]
    refine mul_lt_mul_of_pos_right ?_ (l_pos' P _)
    exact pow_lt_pow_left₀ (by exact_mod_cast (show a.2 < b.2 by omega)) (Nat.cast_nonneg _)
      two_ne_zero
  have hg := (gap P hai halt).2
  have hea := habove a (hmem a ha).2.1
  have ht : tp P e ≤ tp P a := tp_mono P hea.le
  have hd : ((k / 3 : ℕ) : ℝ) ≤ (b.2 : ℝ) - a.2 := by
    have : (a.2 : ℝ) + ((k / 3 : ℕ) : ℝ) ≤ b.2 := by exact_mod_cast hab
    linarith
  have h1 : 1.6 * tp P e * ((k / 3 : ℕ) : ℝ) ≤ 1.6 * tp P a * ((b.2 : ℝ) - a.2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hd (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (tp_nonneg P _))
  have := (hmem b hb).2.2
  linarith

/-- After a period of every chain, the gain is one step more. -/
lemma growth3 {e : Per} {L : List Per} (hs : Sorted P L)
    (hc : ∀ i : Fin 3, ∃ c : Per, c.1 = i ∧ lam P e ≤ lam P c ∧ ∀ f ∈ L, lam P c < lam P f)
    (k : ℕ) (hk : k < L.length) :
    lam P e + 1.6 * tp P e * (((k / 3 : ℕ) : ℝ) + 1) ≤ lam P L[k] := by
  obtain ⟨F, i, hF, hmem⟩ := pigeon P hs k hk
  have hne : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨b, hb, hbmax⟩ := F.exists_max_image Prod.snd hne
  obtain ⟨c, hci, hec, hcL⟩ := hc i
  have hinj : Set.InjOn Prod.snd (F : Set Per) := fun x hx y hy hxy =>
    Prod.ext ((hmem x hx).1.trans (hmem y hy).1.symm) hxy
  have hsub : F.image Prod.snd ⊆ Finset.Ioc c.2 b.2 := by
    intro m hm
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hm
    refine Finset.mem_Ioc.2 ⟨?_, hbmax f hf⟩
    exact (gap P (hci.trans (hmem f hf).1.symm) (hcL f (hmem f hf).2.1)).1
  have hcd := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Ioc] at hcd
  have hcb : c.2 + (k / 3 + 1) ≤ b.2 := by omega
  have hcbi : c.1 = b.1 := hci.trans (hmem b hb).1.symm
  have hg := (gap P hcbi (hcL b (hmem b hb).2.1)).2
  have ht : tp P e ≤ tp P c := tp_mono P hec
  have hd : ((k / 3 : ℕ) : ℝ) + 1 ≤ (b.2 : ℝ) - c.2 := by
    have : (c.2 : ℝ) + (((k / 3 : ℕ) : ℝ) + 1) ≤ b.2 := by exact_mod_cast hcb
    linarith
  have h1 : 1.6 * tp P e * (((k / 3 : ℕ) : ℝ) + 1) ≤ 1.6 * tp P c * ((b.2 : ℝ) - c.2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hd (by positivity)
      (mul_nonneg (by norm_num) (tp_nonneg P _))
  have := (hmem b hb).2.2
  linarith

/-! ### The series of tails -/

lemma exp_neg_le_pow {y : ℝ} (hy : 0 < y) (n : ℕ) : exp (-y) ≤ (n.factorial : ℝ) / y ^ n := by
  have h := pow_div_factorial_le_exp y hy.le n
  have h1 : 0 < y ^ n / (n.factorial : ℝ) := div_pos (pow_pos hy _) (by exact_mod_cast n.factorial_pos)
  have h2 := inv_anti₀ h1 h
  rwa [inv_div, ← exp_neg] at h2

lemma tail_sum {β A c E g : ℝ} (hβ : 1 ≤ β) (hA : 0 ≤ A) (hc : 0 < c) (hg : 0 < g)
    (hE : exp (-E) ≤ 1 / (16 * β)) (a n : ℕ) (v : ℕ → ℝ)
    (hv : ∀ j < n, g * exp (E * (((j - a) / 3 : ℕ) : ℝ)) ≤ v j) :
    ∑ j ∈ range n, β ^ j * (A * exp (-(c * sqrt (v j / 2 ^ (j + 3)))))
      ≤ 2 * A * 720 * 512 * (16 * β) ^ (a + 2) / c ^ 6 / g ^ 3 := by
  set ρ : ℝ := 1 / (16 * β) with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    linarith
  set C0 : ℝ := A * 720 * 512 * (16 * β) ^ (a + 2) / c ^ 6 / g ^ 3 with hC0
  have hC00 : 0 ≤ C0 := by
    have : 0 ≤ β := by linarith
    rw [hC0]; positivity
  have hterm : ∀ j ∈ range n,
      β ^ j * (A * exp (-(c * sqrt (v j / 2 ^ (j + 3))))) ≤ C0 * (1 / 2) ^ j := by
    intro j hj
    rw [mem_range] at hj
    set k' : ℕ := (j - a) / 3 with hk'
    have hvj := hv j hj
    rw [← hk'] at hvj
    have hv0 : 0 < v j := lt_of_lt_of_le (mul_pos hg (exp_pos _)) hvj
    set w : ℝ := v j / 2 ^ (j + 3) with hw
    have hw0 : 0 < w := div_pos hv0 (by positivity)
    have h1 : exp (-(c * sqrt w)) ≤ 720 / (c ^ 6 * w ^ 3) := by
      have h2 := exp_neg_le_pow (mul_pos hc (sqrt_pos.2 hw0)) 6
      have e1 : (c * sqrt w) ^ 6 = c ^ 6 * w ^ 3 := by
        rw [mul_pow, show sqrt w ^ 6 = (sqrt w ^ 2) ^ 3 by ring, sq_sqrt hw0.le]
      rw [e1] at h2
      simpa [Nat.factorial] using h2
    have h3 : g ^ 3 * exp (E * k') ^ 3 ≤ v j ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hg.le (exp_pos _).le) hvj 3
    have h4 : 720 / (c ^ 6 * w ^ 3) ≤ 720 * 512 * 8 ^ j / (c ^ 6 * g ^ 3) * (exp (-E)) ^ (3 * k') := by
      have e2 : w ^ 3 = v j ^ 3 / (512 * 8 ^ j) := by
        rw [hw, div_pow]
        congr 1
        rw [← pow_mul, show (j + 3) * 3 = 3 * j + 9 by ring, pow_add, pow_mul]
        norm_num
        ring
      have e3 : (exp (-E)) ^ (3 * k') = 1 / exp (E * k') ^ 3 := by
        rw [← exp_nat_mul, ← exp_nat_mul, one_div, ← exp_neg]
        congr 1
        push_cast
        ring
      rw [e2, e3]
      have e4 : 720 / (c ^ 6 * (v j ^ 3 / (512 * 8 ^ j))) = 720 * 512 * 8 ^ j / (c ^ 6 * v j ^ 3) := by
        field_simp
      have e5 : 720 * 512 * 8 ^ j / (c ^ 6 * g ^ 3) * (1 / exp (E * k') ^ 3)
          = 720 * 512 * 8 ^ j / (c ^ 6 * (g ^ 3 * exp (E * k') ^ 3)) := by
        field_simp
      rw [e4, e5]
      refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
      · have := exp_pos (E * k'); positivity
      · exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (exp (-E)) ^ (3 * k') ≤ ρ ^ j * (16 * β) ^ (a + 2) := by
      have h6 : (exp (-E)) ^ (3 * k') ≤ ρ ^ (3 * k') := pow_le_pow_left₀ (exp_pos _).le hE _
      have h7 : ρ ^ (3 * k') ≤ ρ ^ (j - (a + 2)) :=
        pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
      have h8 : ρ ^ (j - (a + 2)) * ρ ^ (a + 2) ≤ ρ ^ j := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
      have h9 : ρ ^ (a + 2) * (16 * β) ^ (a + 2) = 1 := by
        rw [← mul_pow, hρ, one_div_mul_cancel (by positivity), one_pow]
      have h10 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ (16 * β) ^ (a + 2) by positivity)
      rw [mul_assoc, h9, mul_one] at h10
      exact le_trans h6 (le_trans h7 h10)
    have h11 : exp (-(c * sqrt w))
        ≤ 720 * 512 * 8 ^ j / (c ^ 6 * g ^ 3) * (ρ ^ j * (16 * β) ^ (a + 2)) :=
      le_trans h1 (le_trans h4 (mul_le_mul_of_nonneg_left h5 (by positivity)))
    have h12 : (β : ℝ) ^ j * 8 ^ j * ρ ^ j = (1 / 2) ^ j := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      rw [hρ]
      field_simp
      ring
    have h13 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h11 hA)
      (show 0 ≤ β ^ j by have : 0 ≤ β := by linarith
                         positivity)
    refine le_trans h13 (le_of_eq ?_)
    rw [hC0, ← h12]
    field_simp
  refine le_trans (sum_le_sum hterm) ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hC00) (le_of_eq ?_)
  rw [hC0]
  ring

/-! ### Consecutive and near-resonant triples -/

/-- `e'` is the period following `e` in the list of all periods. -/
def Next (e e' : Per) : Prop :=
  1 ≤ e'.2 ∧ lam P e < lam P e' ∧ ∀ f : Per, 1 ≤ f.2 → lam P e < lam P f → lam P e' ≤ lam P f

lemma next_unique {e a b : Per} (ha : Next P e a) (hb : Next P e b) : a = b :=
  lam_inj P ha.1 (le_antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1))

def Near (e1 e2 e3 : Per) (a b c : ℤ) : Prop :=
  a ≠ 0 ∧ |(a : ℝ) + b * exp (-(lam P e2 - lam P e1)) + c * exp (-(lam P e3 - lam P e1))|
    < exp (-(tp P e1) / 2)

noncomputable def Mt (e : Per) : ℕ := ⌈tp P e ^ 2⌉₊

def InR (e1 e2 e3 : Per) (a b c : ℤ) : Prop :=
  Near P e1 e2 e3 a b c ∧ |a| ≤ Mt P e1 ∧ |b| ≤ Mt P e1 ∧ |c| ≤ Mt P e1

def SmallT (B : ℕ) (e1 e2 e3 : Per) : Prop :=
  ∃ a b c : ℤ, Near P e1 e2 e3 a b c ∧ |a| ≤ B ∧ |b| ≤ B ∧ |c| ≤ B

/-- `e` is the first period of a `B`-small consecutive triple. -/
def BStart (B : ℕ) (e : Per) : Prop :=
  ∃ e2 e3 : Per, Next P e e2 ∧ Next P e2 e3 ∧ SmallT P B e e2 e3

def Tight (A : ℝ) (e1 e2 e3 : Per) : Prop :=
  Next P e1 e2 ∧ Next P e2 e3 ∧ lam P e3 - lam P e1 ≤ A * xx P e1 ^ 2

/-! ### Late periods -/

/-- What "late" means, in terms of `t`. -/
structure Big (K β s : ℝ) (t : ℝ) : Prop where
  five : 5 ≤ t
  logs : K * log (2 + t) ^ 2 ≤ t
  small : exp (-(1.6 * t)) ≤ 1 / (16 * β)
  win : 4 * s ≤ t

lemma eventually_big (K β s : ℝ) (hβ : 0 < β) : ∀ᶠ t : ℝ in atTop, Big K β s t := by
  have h1 : ∀ᶠ t : ℝ in atTop, K * log (2 + t) ^ 2 ≤ t := by
    set K' : ℝ := |K| + 1 with hK'
    have hK'0 : 0 < K' := by positivity
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto
      (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
    have h' := h.def (c := 1 / (2 * K')) (by positivity)
    filter_upwards [h', eventually_ge_atTop (2 : ℝ)] with t ht ht2
    simp only [Function.comp, id] at ht
    rw [norm_of_nonneg (sq_nonneg _), norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + t)] at ht
    have h3 := mul_le_mul_of_nonneg_left ht hK'0.le
    have e : K' * (1 / (2 * K') * (2 + t)) = (2 + t) / 2 := by field_simp
    rw [e] at h3
    have h4 : K ≤ K' := le_trans (le_abs_self K) (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (log (2 + t)))
    linarith
  have h2 : ∀ᶠ t : ℝ in atTop, exp (-(1.6 * t)) ≤ 1 / (16 * β) := by
    have h : Tendsto (fun t : ℝ => exp (-(1.6 * t))) atTop (nhds 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
    exact h.eventually (ge_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (5 : ℝ), h1, h2, eventually_ge_atTop (4 * s)]
    with t a b c d
  exact ⟨a, b, c, d⟩

variable {K β s : ℝ}

lemma one_le_x {t : ℝ} (ht : 1 ≤ t) : 1 ≤ log (2 + t) := by
  rw [le_log_iff_exp_le (by linarith)]
  have := exp_one_lt_d9
  linarith

/-- The consequences of `Big` for `x = log (2 + t)`. -/
lemma Big.x1 {t : ℝ} (h : Big K β s t) : 1 ≤ log (2 + t) := one_le_x (le_trans (by norm_num) h.five)

lemma Big.mul_le {t : ℝ} (h : Big K β s t) {L : ℝ} (hL : L ≤ K) : L * log (2 + t) ^ 2 ≤ t :=
  le_trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _)) h.logs

lemma Big.log_le {t : ℝ} (h : Big K β s t) : log t ≤ log (2 + t) ^ 2 := by
  have h5 := h.five
  have h1 : log t ≤ log (2 + t) := log_le_log (by linarith) (by linarith)
  have h2 := h.x1
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ log (2 + t) by linarith)
  rw [mul_one] at h3
  rw [sq]
  linarith

lemma Mt_le (e : Per) : (Mt P e : ℝ) ≤ tp P e ^ 2 + 1 :=
  (Nat.ceil_lt_add_one (sq_nonneg _)).le

lemma le_Mt (e : Per) : tp P e ^ 2 ≤ (Mt P e : ℝ) := Nat.le_ceil _

lemma log_Mt {e : Per} (h : Big K β s (tp P e)) :
    1 ≤ (Mt P e : ℝ) ∧ log (2 * (Mt P e : ℝ) ^ 2) ≤ 5 * xx P e
      ∧ log (2 * (Mt P e : ℝ)) ≤ 3 * xx P e := by
  have h5 := h.five
  have hM1 := Mt_le P e
  have hM2 := le_Mt P e
  have ht2 : 1 ≤ tp P e ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_trans (by norm_num) h5) 2
    simpa using this
  have hM : 1 ≤ (Mt P e : ℝ) := le_trans ht2 hM2
  set t := tp P e with ht
  have hM3 : (Mt P e : ℝ) ≤ (2 + t) ^ 2 := by
    have e1 : (2 + t) ^ 2 = t ^ 2 + 4 * t + 4 := by ring
    linarith
  have h2t : 0 < 2 + t := by linarith
  have h2 : 2 ≤ 2 + t := by linarith
  refine ⟨hM, ?_, ?_⟩
  · have h6 : 2 * (Mt P e : ℝ) ^ 2 ≤ (2 + t) ^ 5 := by
      have h7 := pow_le_pow_left₀ (by linarith) hM3 2
      have h8 := mul_le_mul h2 h7 (sq_nonneg _) h2t.le
      have e2 : (2 + t) * ((2 + t) ^ 2) ^ 2 = (2 + t) ^ 5 := by ring
      linarith
    have h9 := log_le_log (by positivity) h6
    rw [log_pow] at h9
    unfold xx
    rw [← ht]
    exact_mod_cast h9
  · have h6 : 2 * (Mt P e : ℝ) ≤ (2 + t) ^ 3 := by
      have h8 := mul_le_mul h2 hM3 (by linarith) h2t.le
      have e2 : (2 + t) * (2 + t) ^ 2 = (2 + t) ^ 3 := by ring
      linarith
    have h9 := log_le_log (by positivity) h6
    rw [log_pow] at h9
    unfold xx
    rw [← ht]
    exact_mod_cast h9

/-- The separation bound in the form used for late periods. -/
lemma sep_late {C : ℝ} (hC : 0 ≤ C) {Ts : ℕ}
    (hsep : ∀ i j : Fin 3, i ≠ j → ∀ m m' : ℕ, Ts ≤ m → Ts ≤ m' →
      (m : ℝ) ^ 2 * P.l i < (m' : ℝ) ^ 2 * P.l j → ∀ D : ℝ, 1 ≤ D → log D < (m : ℝ) ^ 2 * P.l i →
      ∀ a d : ℤ, (a ≠ 0 ∨ d ≠ 0) → |(a : ℝ)| ≤ D → |(d : ℝ)| ≤ D →
        exp (-(C * (1 + log D) * (1 + log ((m' : ℝ) ^ 2 * P.l j))))
          ≤ |(a : ℝ) * exp ((m' : ℝ) ^ 2 * P.l j - (m : ℝ) ^ 2 * P.l i) + d|)
    {A : ℝ} (hK1 : 10 ≤ K) (hKA : A ≤ K) {e f g : Per} (h : Big K β s (tp P e))
    (hfg : f.1 ≠ g.1) (hf : Ts ≤ f.2) (hg : Ts ≤ g.2) (hef : lam P e ≤ lam P f)
    (hlt : lam P f < lam P g) (hge : lam P g ≤ lam P e + A * xx P e ^ 2) (a d : ℤ)
    (had : a ≠ 0 ∨ d ≠ 0) (ha : |(a : ℝ)| ≤ 2 * (Mt P e : ℝ) ^ 2)
    (hd : |(d : ℝ)| ≤ 2 * (Mt P e : ℝ) ^ 2) :
    exp (-(24 * C * xx P e ^ 2)) ≤ |(a : ℝ) * exp (lam P g - lam P f) + d| := by
  have h5 := h.five
  have hx := h.x1
  obtain ⟨hM, hlogD, -⟩ := log_Mt P h
  set D : ℝ := 2 * (Mt P e : ℝ) ^ 2 with hD
  have hD1 : 1 ≤ D := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hM 2
    rw [one_pow] at h1
    linarith
  have hx0 : xx P e = log (2 + tp P e) := rfl
  have h10 : 10 * log (2 + tp P e) ^ 2 ≤ tp P e := h.mul_le hK1
  have hxx : log (2 + tp P e) ≤ log (2 + tp P e) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ log (2 + tp P e) by linarith)
    rw [mul_one] at h1
    rwa [sq]
  have htt : tp P e ≤ tp P e ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ tp P e by linarith) (tp_nonneg P e)
    rw [mul_one] at h1
    rwa [sq]
  have hlogDlt : log D < lam P f := by
    have h1 := tp_sq P e
    rw [hx0] at hlogD
    linarith
  have hA : A * log (2 + tp P e) ^ 2 ≤ tp P e := h.mul_le hKA
  have hlg : lam P g ≤ (2 + tp P e) ^ 3 := by
    have h1 := tp_sq P e
    rw [hx0] at hge
    have h2 : lam P g ≤ 2 * tp P e ^ 2 := by linarith
    have h3 : 2 * tp P e ^ 2 ≤ (2 + tp P e) * (2 + tp P e) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (tp_nonneg P e) (by linarith) 2) (sq_nonneg _)
        (by linarith)
    have e1 : (2 + tp P e) * (2 + tp P e) ^ 2 = (2 + tp P e) ^ 3 := by ring
    linarith
  have hlg1 : 1 ≤ lam P g := by
    have h1 := tp_sq P e
    linarith
  have hloglg : log (lam P g) ≤ 3 * xx P e := by
    have h1 := log_le_log (by linarith) hlg
    rw [log_pow] at h1
    exact_mod_cast h1
  have hs := hsep f.1 g.1 hfg f.2 g.2 hf hg hlt D hD1 hlogDlt a d had ha hd
  refine le_trans (exp_le_exp.2 (neg_le_neg ?_)) hs
  change C * (1 + log D) * (1 + log (lam P g)) ≤ 24 * C * xx P e ^ 2
  have h1 : 1 + log D ≤ 6 * xx P e := by rw [hx0] at hlogD ⊢; linarith
  have h2 : 1 + log (lam P g) ≤ 4 * xx P e := by rw [hx0] at hloglg ⊢; linarith
  have h3 : 0 ≤ 1 + log (lam P g) := by have := log_nonneg hlg1; linarith
  have h4 : 0 ≤ 6 * xx P e := by rw [hx0]; linarith
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h3 h4) hC
  have e1 : C * ((1 + log D) * (1 + log (lam P g))) = C * (1 + log D) * (1 + log (lam P g)) := by
    ring
  have e2 : C * (6 * xx P e * (4 * xx P e)) = 24 * C * xx P e ^ 2 := by ring
  linarith

/-! ### The constants and the late tight triples -/

/-- Everything that "late" provides. `A0 = 24 C + 1`, `A = A0 + 2`. -/
structure Setup (C : ℝ) (Ts : ℕ) (K β s Λ : ℝ) : Prop where
  C0 : 0 ≤ C
  sep : ∀ i j : Fin 3, i ≠ j → ∀ m m' : ℕ, Ts ≤ m → Ts ≤ m' →
    (m : ℝ) ^ 2 * P.l i < (m' : ℝ) ^ 2 * P.l j → ∀ D : ℝ, 1 ≤ D → log D < (m : ℝ) ^ 2 * P.l i →
    ∀ a d : ℤ, (a ≠ 0 ∨ d ≠ 0) → |(a : ℝ)| ≤ D → |(d : ℝ)| ≤ D →
      exp (-(C * (1 + log D) * (1 + log ((m' : ℝ) ^ 2 * P.l j))))
        ≤ |(a : ℝ) * exp ((m' : ℝ) ^ 2 * P.l j - (m : ℝ) ^ 2 * P.l i) + d|
  K_ge : 100 * (C + 1) + 10 * (24 * C + 3) ≤ K
  big : ∀ e : Per, Λ ≤ lam P e → Big K β s (tp P e)
  lev : ∀ e : Per, Λ ≤ lam P e → Ts ≤ e.2 ∧ 1 ≤ e.2

variable {C Λ : ℝ} {Ts : ℕ}

lemma Setup.K10 (S : Setup P C Ts K β s Λ) : 10 ≤ K := by
  have := S.K_ge
  have := S.C0
  linarith

lemma Setup.KA (S : Setup P C Ts K β s Λ) : 24 * C + 3 ≤ K := by
  have := S.K_ge
  have := S.C0
  linarith

/-- A late tight triple has one period in each chain. -/
lemma tight_chains (S : Setup P C Ts K β s Λ) {e1 e2 e3 : Per} (hl : Λ ≤ lam P e1)
    (h : Tight P (24 * C + 3) e1 e2 e3) : e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 := by
  have hb := S.big e1 hl
  have h5 := hb.five
  have hA : (24 * C + 3) * xx P e1 ^ 2 ≤ tp P e1 := hb.mul_le S.KA
  have h12 := h.1.2.1
  have h23 := h.2.1.2.1
  have h3 := h.2.2
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
  · have := gap_one P hi h12
    linarith
  · have := gap_one P hi (lt_trans h12 h23)
    linarith
  · have := gap_one P hi h23
    have := tp_mono P h12.le
    linarith

/-- The size contradiction of Lemma 6.16. -/
lemma size_contra (S : Setup P C Ts K β s Λ) {e : Per} (hl : Λ ≤ lam P e) {val Y : ℝ}
    (h1 : exp (-(24 * C * xx P e ^ 2)) ≤ val) (hY : Y ≤ (24 * C + 3) * xx P e ^ 2)
    (h2 : val < 2 * (Mt P e : ℝ) * exp (-(tp P e) / 2) * exp Y) : False := by
  have hb := S.big e hl
  have hx : 1 ≤ xx P e := hb.x1
  obtain ⟨hM, -, hlogM⟩ := log_Mt P hb
  have h2M : 0 < 2 * (Mt P e : ℝ) := by linarith
  have e1 : 2 * (Mt P e : ℝ) * exp (-(tp P e) / 2) * exp Y
      = exp (log (2 * (Mt P e : ℝ)) + (-(tp P e) / 2) + Y) := by
    rw [exp_add, exp_add, exp_log h2M]
  have h3 := lt_of_le_of_lt h1 h2
  rw [e1, exp_lt_exp] at h3
  have h4 : (6 + 2 * (24 * C + 3) + 48 * C) * xx P e ^ 2 ≤ tp P e := by
    refine hb.mul_le (le_trans ?_ S.K_ge)
    have := S.C0
    linarith
  have h6 : xx P e ≤ xx P e ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_left hx (show 0 ≤ xx P e by linarith)
    rw [mul_one] at h7
    rwa [sq]
  have e2 : (6 + 2 * (24 * C + 3) + 48 * C) * xx P e ^ 2
      = 6 * xx P e ^ 2 + 2 * ((24 * C + 3) * xx P e ^ 2) + 2 * (24 * C * xx P e ^ 2) := by ring
  linarith

/-- **Lemma 6.16.** For a late tight triple the near-resonant vectors with entries up to `M_t`
are proportional and have no zero entry. -/
theorem line_lemma (S : Setup P C Ts K β s Λ) {e1 e2 e3 : Per} (hl : Λ ≤ lam P e1)
    (h : Tight P (24 * C + 3) e1 e2 e3) {a b c a' b' c' : ℤ} (hv : InR P e1 e2 e3 a b c)
    (hv' : InR P e1 e2 e3 a' b' c') :
    (a' * b = a * b' ∧ a' * c = a * c') ∧ b ≠ 0 ∧ c ≠ 0 := by
  have hb := S.big e1 hl
  obtain ⟨hM, -, -⟩ := log_Mt P hb
  have hch := tight_chains P S hl h
  have h12 := h.1.2.1
  have h23 := h.2.1.2.1
  have hl2 : Λ ≤ lam P e2 := le_trans hl h12.le
  have hl3 : Λ ≤ lam P e3 := le_trans hl2 h23.le
  have hT1 := (S.lev e1 hl).1
  have hT2 := (S.lev e2 hl2).1
  have hT3 := (S.lev e3 hl3).1
  have hY : lam P e3 - lam P e1 ≤ (24 * C + 3) * xx P e1 ^ 2 := h.2.2
  have hge3 : lam P e3 ≤ lam P e1 + (24 * C + 3) * xx P e1 ^ 2 := by linarith
  have hge2 : lam P e2 ≤ lam P e1 + (24 * C + 3) * xx P e1 ^ 2 := by linarith
  set M : ℝ := (Mt P e1 : ℝ) with hMdef
  have hM2 : M ≤ 2 * M ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hM (show 0 ≤ M by linarith)
    rw [mul_one, ← sq] at h1
    have := sq_nonneg M
    linarith
  have cast_le : ∀ z : ℤ, |z| ≤ (Mt P e1 : ℤ) → |(z : ℝ)| ≤ M := by
    intro z hz
    have : ((|z| : ℤ) : ℝ) ≤ ((Mt P e1 : ℤ) : ℝ) := by exact_mod_cast hz
    simpa [Int.cast_abs] using this
  have hae := cast_le a hv.2.1
  have hbe := cast_le b hv.2.2.1
  have hce := cast_le c hv.2.2.2
  have hae' := cast_le a' hv'.2.1
  have hbe' := cast_le b' hv'.2.2.1
  have hce' := cast_le c' hv'.2.2.2
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast hv.1.1
  set X := lam P e2 - lam P e1 with hX
  set Y := lam P e3 - lam P e1 with hYdef
  have hnear := hv.1.2
  have hnear' := hv'.1.2
  rw [← hX, ← hYdef] at hnear hnear'
  have hexpX : exp (-X) * exp Y = exp (lam P e3 - lam P e2) := by
    rw [← exp_add]; congr 1; rw [hX, hYdef]; ring
  have hexpY : exp (-Y) * exp Y = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hexpXX : exp (-X) * exp X = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    set d2 : ℤ := a' * b - a * b' with hd2
    set d3 : ℤ := a' * c - a * c' with hd3
    have hne : d2 ≠ 0 ∨ d3 ≠ 0 := by
      by_contra h0
      rw [not_or, not_not, not_not] at h0
      exact hcon ⟨by omega, by omega⟩
    have hbd : ∀ u v u' v' : ℤ, |(u : ℝ)| ≤ M → |(v : ℝ)| ≤ M → |(u' : ℝ)| ≤ M → |(v' : ℝ)| ≤ M →
        |((u * v - u' * v' : ℤ) : ℝ)| ≤ 2 * M ^ 2 := by
      intro u v u' v' h1 h2 h3 h4
      push_cast
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul]
      have h5 := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      have h6 := mul_le_mul h3 h4 (abs_nonneg _) (by linarith)
      have e1 : M * M + M * M = 2 * M ^ 2 := by ring
      linarith
    have hsep := sep_late P S.C0 S.sep S.K10 S.KA hb hch.2.2 hT2 hT3 h12.le h23 hge3 d2 d3 hne
      (hbd a' b a b' hae' hbe hae hbe') (hbd a' c a c' hae' hce hae hce')
    refine size_contra P S hl hsep hY ?_
    have hq1 : (d2 : ℝ) * exp (lam P e3 - lam P e2) + d3
        = ((a' : ℝ) * ((a : ℝ) + b * exp (-X) + c * exp (-Y))
          - (a : ℝ) * ((a' : ℝ) + b' * exp (-X) + c' * exp (-Y))) * exp Y := by
      rw [← hexpX, hd2, hd3]
      push_cast
      linear_combination (-((a' : ℝ) * c - a * c')) * hexpY
    rw [hq1, abs_mul, abs_of_pos (exp_pos Y)]
    refine mul_lt_mul_of_pos_right ?_ (exp_pos _)
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hae' hnear.le (abs_nonneg _) (by linarith)
    have h2 : |(a : ℝ)| * |(a' : ℝ) + b' * exp (-X) + c' * exp (-Y)|
        < M * exp (-(tp P e1) / 2) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hnear' (abs_pos.2 haR))
        (mul_le_mul_of_nonneg_right hae (exp_pos _).le)
    have hq2 : M * exp (-(tp P e1) / 2) + M * exp (-(tp P e1) / 2)
        = 2 * M * exp (-(tp P e1) / 2) := by ring
    linarith
  · intro hb0
    have hsep := sep_late P S.C0 S.sep S.K10 S.KA hb hch.2.1 hT1 hT3 le_rfl (lt_trans h12 h23)
      hge3 a c (Or.inl hv.1.1) (le_trans hae hM2) (le_trans hce hM2)
    refine size_contra P S hl hsep hY ?_
    rw [← hYdef]
    have e1 : (a : ℝ) * exp Y + c = ((a : ℝ) + b * exp (-X) + c * exp (-Y)) * exp Y := by
      rw [hb0, Int.cast_zero]
      linear_combination (-(c : ℝ)) * hexpY
    rw [e1, abs_mul, abs_of_pos (exp_pos Y)]
    refine mul_lt_mul_of_pos_right (lt_of_lt_of_le hnear ?_) (exp_pos _)
    exact le_mul_of_one_le_left (exp_pos _).le (by linarith)
  · intro hc0
    have hsep := sep_late P S.C0 S.sep S.K10 S.KA hb hch.1 hT1 hT2 le_rfl h12
      hge2 a b (Or.inl hv.1.1) (le_trans hae hM2) (le_trans hbe hM2)
    refine size_contra P S hl hsep (show X ≤ _ by linarith [h23]) ?_
    rw [← hX]
    have e1 : (a : ℝ) * exp X + b = ((a : ℝ) + b * exp (-X) + c * exp (-Y)) * exp X := by
      rw [hc0, Int.cast_zero]
      linear_combination (-(b : ℝ)) * hexpXX
    rw [e1, abs_mul, abs_of_pos (exp_pos X)]
    refine mul_lt_mul_of_pos_right (lt_of_lt_of_le hnear ?_) (exp_pos _)
    exact le_mul_of_one_le_left (exp_pos _).le (by linarith)

/-! ### The heavy entry -/

/-- Every near-resonant vector has `i`-th entry a non-zero multiple of `W`. -/
def Heavy (B : ℕ) (e1 e2 e3 : Per) (i : Fin 3) (W : ℕ) : Prop :=
  B + 1 ≤ W ∧ ∀ a b c : ℤ, InR P e1 e2 e3 a b c → (W : ℤ) ∣ ![a, b, c] i ∧ ![a, b, c] i ≠ 0

lemma heavy_exists (S : Setup P C Ts K β s Λ) {e1 e2 e3 : Per} (hl : Λ ≤ lam P e1)
    (h : Tight P (24 * C + 3) e1 e2 e3) {B : ℕ} (hns : ¬ SmallT P B e1 e2 e3)
    {a b c : ℤ} (hv : InR P e1 e2 e3 a b c) : ∃ i W, Heavy P B e1 e2 e3 i W := by
  set g : ℕ := Int.gcd (Int.gcd a b : ℤ) c with hg
  have hg1 : (g : ℤ) ∣ (Int.gcd a b : ℤ) := Int.gcd_dvd_left _ _
  have hgc : (g : ℤ) ∣ c := Int.gcd_dvd_right _ _
  have hga : (g : ℤ) ∣ a := hg1.trans (Int.gcd_dvd_left _ _)
  have hgb : (g : ℤ) ∣ b := hg1.trans (Int.gcd_dvd_right _ _)
  have ha0 := hv.1.1
  have hg0 : (g : ℤ) ≠ 0 := fun h0 => ha0 (by rw [h0] at hga; exact zero_dvd_iff.1 hga)
  have hg1le : (1 : ℤ) ≤ g := by
    have : (0 : ℤ) ≤ g := Int.natCast_nonneg g
    omega
  obtain ⟨x, hx⟩ := hga
  obtain ⟨y, hy⟩ := hgb
  obtain ⟨z, hz⟩ := hgc
  have hbez : ∃ p q r : ℤ, x * p + y * q + z * r = 1 := by
    have h1 := Int.gcd_eq_gcd_ab a b
    have h2 := Int.gcd_eq_gcd_ab (Int.gcd a b : ℤ) c
    rw [← hg] at h2
    set u := Int.gcdA (Int.gcd a b : ℤ) c
    set v := Int.gcdB (Int.gcd a b : ℤ) c
    refine ⟨Int.gcdA a b * u, Int.gcdB a b * u, v, ?_⟩
    refine mul_left_cancel₀ hg0 ?_
    rw [h1] at h2
    rw [mul_one]
    conv_rhs => rw [h2]
    rw [hx, hy, hz]
    ring
  have hx0 : x ≠ 0 := fun h0 => ha0 (by rw [hx, h0, mul_zero])
  have hle : ∀ u u' : ℤ, u = g * u' → |u'| ≤ |u| := by
    intro u u' hu
    rw [hu, abs_mul]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ g)]
    exact hg1le
  have hγ : InR P e1 e2 e3 x y z := by
    refine ⟨⟨hx0, ?_⟩, le_trans (hle a x hx) hv.2.1, le_trans (hle b y hy) hv.2.2.1,
      le_trans (hle c z hz) hv.2.2.2⟩
    have hn := hv.1.2
    have e : (a : ℝ) + b * exp (-(lam P e2 - lam P e1)) + c * exp (-(lam P e3 - lam P e1))
        = (g : ℝ) * ((x : ℝ) + y * exp (-(lam P e2 - lam P e1))
          + z * exp (-(lam P e3 - lam P e1))) := by
      rw [hx, hy, hz]; push_cast; ring
    rw [e, abs_mul] at hn
    refine lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) ?_) hn
    have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1le
    exact le_trans this (le_abs_self _)
  obtain ⟨i, -, hi⟩ := (univ : Finset (Fin 3)).exists_max_image
    (fun i => (![x, y, z] i).natAbs) ⟨0, mem_univ _⟩
  have hbig : B + 1 ≤ (![x, y, z] i).natAbs := by
    by_contra hc'
    have hall : ∀ j : Fin 3, |![x, y, z] j| ≤ (B : ℤ) := by
      intro j
      have h1 := hi j (mem_univ _)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (show (![x, y, z] j).natAbs ≤ B by omega)
    exact hns ⟨x, y, z, hγ.1, by simpa using hall 0, by simpa using hall 1, by simpa using hall 2⟩
  refine ⟨i, (![x, y, z] i).natAbs, hbig, fun a' b' c' hv' => ?_⟩
  obtain ⟨⟨h1, h2⟩, -, -⟩ := line_lemma P S hl h hγ hv'
  obtain ⟨p, q, r, hpqr⟩ := hbez
  set k : ℤ := a' * p + b' * q + c' * r with hk
  have hak : a' = k * x := by
    have e : a' * (x * p + y * q + z * r) = k * x := by
      rw [hk]; linear_combination q * h1 + r * h2
    rwa [hpqr, mul_one] at e
  have hbk : b' = k * y := by
    refine mul_left_cancel₀ hx0 ?_
    linear_combination (-1 : ℤ) * h1 + y * hak
  have hck : c' = k * z := by
    refine mul_left_cancel₀ hx0 ?_
    linear_combination (-1 : ℤ) * h2 + z * hak
  have hk0 : k ≠ 0 := fun h0 => hv'.1.1 (by rw [hak, h0, zero_mul])
  have hvec : ![a', b', c'] i = k * ![x, y, z] i := by
    fin_cases i
    · exact hak
    · exact hbk
    · exact hck
  have hγi : ![x, y, z] i ≠ 0 := by
    intro h0
    rw [h0] at hbig
    simp at hbig
  rw [hvec]
  exact ⟨dvd_mul_of_dvd_right (Int.natAbs_dvd.2 dvd_rfl) _, mul_ne_zero hk0 hγi⟩

/-! ### No two late tight triples share a period -/

/-- The three periods of a triple. -/
def per3 (τ : Per × Per × Per) (i : Fin 3) : Per := ![τ.1, τ.2.1, τ.2.2] i

def TL (A Λ : ℝ) (τ : Per × Per × Per) : Prop := Λ ≤ lam P τ.1 ∧ Tight P A τ.1 τ.2.1 τ.2.2

lemma share_lt (S : Setup P C Ts K β s Λ) {τ τ' : Per × Per × Per}
    (h : TL P (24 * C + 3) Λ τ) (h' : TL P (24 * C + 3) Λ τ') (hlt : lam P τ.1 < lam P τ'.1)
    (hshare : lam P τ'.1 ≤ lam P τ.2.2) : False := by
  obtain ⟨e1, e2, e3⟩ := τ
  obtain ⟨f1, f2, f3⟩ := τ'
  obtain ⟨hl, ht⟩ := h
  obtain ⟨hl', ht'⟩ := h'
  dsimp only at hl hl' ht ht' hlt hshare
  have hf1 : 1 ≤ f1.2 := (S.lev f1 hl').2
  have h2f : lam P e2 ≤ lam P f1 := ht.1.2.2 f1 hf1 hlt
  have key : ∃ e4 : Per, lam P e3 < lam P e4 ∧ lam P e4 - lam P f1 ≤ (24 * C + 3) * xx P f1 ^ 2 := by
    rcases eq_or_lt_of_le h2f with h0 | h0
    · have he : e2 = f1 := lam_inj P ht.1.1 h0
      subst he
      have h23 : f2 = e3 := next_unique P ht'.1 ht.2.1
      subst h23
      exact ⟨f3, ht'.2.1.2.1, ht'.2.2⟩
    · have h3f : lam P e3 ≤ lam P f1 := ht.2.1.2.2 f1 hf1 h0
      have he : e3 = f1 := lam_inj P ht.2.1.1 (le_antisymm h3f hshare)
      subst he
      refine ⟨f2, ht'.1.2.1, ?_⟩
      have h1 := ht'.2.1.2.1
      have h2 := ht'.2.2
      linarith
  obtain ⟨e4, h34, h4⟩ := key
  have hch := tight_chains P S hl ht
  have h12 := ht.1.2.1
  have h23 := ht.2.1.2.1
  have hb := S.big e1 hl
  have h5 := hb.five
  have hfour : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c := by decide
  have hlow : lam P e1 + 1.6 * tp P e1 ≤ lam P e4 := by
    rcases hfour _ _ _ e4.1 hch.1 hch.2.1 hch.2.2 with h0 | h0 | h0
    · exact gap_one P h0.symm (lt_trans h12 (lt_trans h23 h34))
    · have := gap_one P h0.symm (lt_trans h23 h34)
      have := tp_mono P h12.le
      linarith
    · have := gap_one P h0.symm h34
      have := tp_mono P (lt_trans h12 h23).le
      linarith
  have h3 : lam P e3 - lam P e1 ≤ (24 * C + 3) * xx P e1 ^ 2 := ht.2.2
  have hA : (24 * C + 3) * xx P e1 ^ 2 ≤ tp P e1 := hb.mul_le S.KA
  have h5A : 5 * (24 * C + 3) * xx P e1 ^ 2 ≤ tp P e1 := by
    refine hb.mul_le (le_trans ?_ S.K_ge)
    have := S.C0
    linarith
  have htt : tp P e1 ≤ tp P e1 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ tp P e1 by linarith) (tp_nonneg P e1)
    rw [mul_one] at h1
    rwa [sq]
  have htf : tp P f1 ≤ 2 * tp P e1 := by
    have h1 := tp_sq P e1
    have h2 := tp_sq P f1
    refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith [tp_nonneg P e1]) ?_
    have e : (2 * tp P e1) ^ 2 = 4 * tp P e1 ^ 2 := by ring
    linarith [sq_nonneg (tp P e1)]
  have hxf : xx P f1 ≤ 2 * xx P e1 := by
    have hx1 : 1 ≤ xx P e1 := hb.x1
    have h1 : xx P f1 ≤ log (2 * (2 + tp P e1)) := by
      unfold xx
      exact log_le_log (by linarith [tp_nonneg P f1]) (by linarith)
    rw [log_mul two_ne_zero (by linarith [tp_nonneg P e1])] at h1
    have h2 : log 2 ≤ 1 := by
      have := log_two_lt_d9
      linarith
    change xx P f1 ≤ log 2 + xx P e1 at h1
    linarith
  have hxf0 : 0 ≤ xx P f1 := by
    unfold xx
    exact log_nonneg (by linarith [tp_nonneg P f1])
  have h6 : (24 * C + 3) * xx P f1 ^ 2 ≤ 4 * ((24 * C + 3) * xx P e1 ^ 2) := by
    have hC := S.C0
    have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxf0 hxf 2)
      (show 0 ≤ 24 * C + 3 by linarith)
    have e : (24 * C + 3) * (2 * xx P e1) ^ 2 = 4 * ((24 * C + 3) * xx P e1 ^ 2) := by ring
    linarith
  have e5 : 5 * (24 * C + 3) * xx P e1 ^ 2 = 5 * ((24 * C + 3) * xx P e1 ^ 2) := by ring
  linarith

lemma share_eq (S : Setup P C Ts K β s Λ) {τ τ' : Per × Per × Per}
    (h : TL P (24 * C + 3) Λ τ) (h' : TL P (24 * C + 3) Λ τ') {i j : Fin 3}
    (hij : per3 τ i = per3 τ' j) : τ = τ' := by
  have bounds : ∀ σ : Per × Per × Per, TL P (24 * C + 3) Λ σ → ∀ k : Fin 3,
      lam P σ.1 ≤ lam P (per3 σ k) ∧ lam P (per3 σ k) ≤ lam P σ.2.2 := by
    intro σ hσ k
    have h12 := hσ.2.1.2.1
    have h23 := hσ.2.2.1.2.1
    fin_cases k
    · exact ⟨le_rfl, (lt_trans h12 h23).le⟩
    · exact ⟨h12.le, h23.le⟩
    · exact ⟨(lt_trans h12 h23).le, le_rfl⟩
  have b1 := bounds τ h i
  have b2 := bounds τ' h' j
  rw [hij] at b1
  rcases lt_trichotomy (lam P τ.1) (lam P τ'.1) with hlt | heq | hlt
  · exact (share_lt P S h h' hlt (le_trans b2.1 b1.2)).elim
  · have e1 : τ.1 = τ'.1 := lam_inj P (S.lev _ h.1).2 heq
    have e2 : τ.2.1 = τ'.2.1 := next_unique P h.2.1 (e1 ▸ h'.2.1)
    have e3 : τ.2.2 = τ'.2.2 := next_unique P h.2.2.1 (e2 ▸ h'.2.2.1)
    exact Prod.ext e1 (Prod.ext e2 e3)
  · exact (share_lt P S h' h hlt (le_trans b1.1 b2.2)).elim

/-! ### The choice of the windows -/

variable (R : ℝ) (B : ℕ) (A Λ0 : ℝ)

def HasHeavy (τ : Per × Per × Per) : Prop := ∃ i W, Heavy P B τ.1 τ.2.1 τ.2.2 i W

/-- The period `e` is given the window `w_W`. -/
def Mark (e : Per) (W : ℕ) : Prop :=
  ∃ τ : Per × Per × Per, TL P A Λ0 τ ∧ ∃ hh : HasHeavy P B τ,
    per3 τ (Classical.choose hh) = e ∧ Classical.choose (Classical.choose_spec hh) = W

open Classical in
/-- The windows of all periods. -/
noncomputable def phi (e : Per) : ℝ → ℝ :=
  if h : ∃ W, Mark P B A Λ0 e W then wW R (Classical.choose h) else w R

lemma mark_ge {e : Per} {W : ℕ} (h : Mark P B A Λ0 e W) : B + 1 ≤ W := by
  obtain ⟨τ, -, hh, -, hW⟩ := h
  rw [← hW]
  exact (Classical.choose_spec (Classical.choose_spec hh)).1

lemma adm_phi (hR : 0 < R) (hB : 3 / (4 * R) ≤ (B : ℝ) + 1) (e : Per) :
    Adm R (phi P R B A Λ0 e) := by
  unfold phi
  split_ifs with h
  · refine adm_wW hR (le_trans hB ?_)
    exact_mod_cast mark_ge P B A Λ0 (Classical.choose_spec h)
  · exact adm_w hR

/-- A late tight triple with a heavy entry has the corresponding window. -/
lemma phi_heavy (S : Setup P C Ts K β s Λ) {τ : Per × Per × Per} (h : TL P (24 * C + 3) Λ τ)
    (hh : HasHeavy P B τ) :
    ∃ i W, Heavy P B τ.1 τ.2.1 τ.2.2 i W ∧ phi P R B (24 * C + 3) Λ (per3 τ i) = wW R W := by
  set i := Classical.choose hh with hi
  set W := Classical.choose (Classical.choose_spec hh) with hW
  have hheavy : Heavy P B τ.1 τ.2.1 τ.2.2 i W := Classical.choose_spec (Classical.choose_spec hh)
  refine ⟨i, W, hheavy, ?_⟩
  have hm : Mark P B (24 * C + 3) Λ (per3 τ i) W := ⟨τ, h, hh, rfl, rfl⟩
  have hex : ∃ W', Mark P B (24 * C + 3) Λ (per3 τ i) W' := ⟨W, hm⟩
  unfold phi
  rw [dif_pos hex]
  congr 1
  obtain ⟨τ', h', hh', hp, hW'⟩ := Classical.choose_spec hex
  have e : τ' = τ := share_eq P S h' h hp
  subst e
  rw [← hW']

/-! ### The kernels -/

section Kernels

variable (N : ℕ) [NeZero N]

/-- The trivial kernel step. -/
noncomputable def dk (b : ℝ) (hb : 1 ≤ b) : Ker N b where
  w z := if z = 0 then 1 else 0
  k _ := 1
  rep := by
    refine ⟨fun y => ?_, fun h => ?_⟩
    · show (0 : ℝ) ≤ if y = 0 then 1 else 0
      split_ifs <;> norm_num
    · rw [Finset.sum_eq_single (0 : ZMod N)]
      · simp [ee_zero]
      · intro y _ hy; simp [hy]
      · simp
  k_nonneg _ := zero_le_one
  atom := by simp
  total := by simpa using hb

variable (hR : 0 < R) (hR2 : R < 1 / 2) (hB : 3 / (4 * R) ≤ (B : ℝ) + 1)

/-- The window of the period `e`. -/
noncomputable def win (e : Per) : Window R (sstar R) :=
  toWindow (adm_phi P R B A Λ0 hR hB e) hR2

lemma one_le_beta (hR : 0 < R) (hR2 : R < 1 / 2) : 1 ≤ 2 * sstar R := by
  have h1 : 1 / 2 ≤ sstar R := by
    unfold sstar
    rw [le_div_iff₀ (by positivity)]
    have h2 := pi_gt_three
    have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h2.le 2
    linarith
  linarith

open Classical in
/-- The kernel step of the period `e`. -/
noncomputable def Kst (e : Per) : Ker N (2 * sstar R) :=
  if h : QQ ps e ∣ N ∧ 1 / 2 ≤ mean (win P R B A Λ0 hR hR2 hB e) (QQ ps e) then
    mkKer (win P R B A Λ0 hR hR2 hB e) h.1 h.2
  else dk N _ (one_le_beta R hR hR2)

end Kernels

end ThreePrimesLossM26
