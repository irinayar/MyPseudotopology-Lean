import Mathlib.Data.ZMod.QuotientRing
import LeanCheck.ThreePrimesAllModuliM55

/-!
# ThreePrimesSegmentsM56: initial segments, two further filters, every modulus

Continuation of `ThreePrimesAllBlocksM54` and `ThreePrimesAllModuliM55`.

* `segment_step`: with `E n` the distance from uniform of the residues of the ball and `D n` the
  same for the worst initial segment (divided by the size of the whole ball), and `1 < r T`,
  `D (m+1) ≤ (2 r T E m + 4 D m) / (2 r T - 2)`, for every modulus and all targets.
  `segment_step_eight` is the weaker form with `8 D m`.
* `seg_exp`, `seg_exp_zero`, `seg_exp_targets`, `seg_tendsto`: `D N` decays exponentially for
  `q ≤ p^(α N)`, and tends
  to `0` if `log q_N = o(N^(3/2))`.
* `filters_interval`, `filters_period`: the count of the elements of the ball in an interval which
  pass two further tests to the bases `b` and `c` (with `b`, `c` coprime).
* `every_modulus`: the law of the ball modulo `(q₁, q₂)`, with `q₁ ∣ p^(m^2)`, is close to the
  product of its law modulo `q₁` and the uniform law modulo `q₂`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesSegmentsM56

open Finset Real Filter ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55
open scoped Classical Topology

/-! ### Centred counts -/

noncomputable def cv (F : Finset ℕ) (q : ℕ) (a : ZMod q) : ℝ :=
  ((F.filter (fun x : ℕ => (x : ZMod q) = a)).card : ℝ) - F.card / q

noncomputable def dsc (F : Finset ℕ) (q : ℕ) [NeZero q] : ℝ := ∑ a : ZMod q, |cv F q a|

lemma dsc_nonneg (F : Finset ℕ) (q : ℕ) [NeZero q] : 0 ≤ dsc F q :=
  sum_nonneg (fun _ _ => abs_nonneg _)

lemma cv_union {F G : Finset ℕ} (h : Disjoint F G) (q : ℕ) (a : ZMod q) :
    cv (F ∪ G) q a = cv F q a + cv G q a := by
  unfold cv
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h), card_union_of_disjoint h]
  push_cast
  ring

lemma cv_sdiff {F G : Finset ℕ} (h : G ⊆ F) (q : ℕ) (a : ZMod q) :
    cv (F \ G) q a = cv F q a - cv G q a := by
  have h1 := cv_union (F := F \ G) (G := G) sdiff_disjoint q a
  rw [sdiff_union_of_subset h] at h1
  linarith

lemma cv_empty (q : ℕ) (a : ZMod q) : cv ∅ q a = 0 := by simp [cv]

lemma dsc_empty (q : ℕ) [NeZero q] : dsc ∅ q = 0 := by simp [dsc, cv_empty]

lemma cv_image_add (F : Finset ℕ) (c q : ℕ) (a : ZMod q) :
    cv (F.image (fun x => c + x)) q a = cv F q (a - c) := by
  have hinj : Function.Injective (fun x : ℕ => c + x) := add_right_injective c
  unfold cv
  rw [filter_image, card_image_of_injective _ hinj, card_image_of_injective _ hinj]
  congr 3
  refine filter_congr (fun x _ => ?_)
  push_cast
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    rw [h]
    ring

lemma dsc_image_add (F : Finset ℕ) (c q : ℕ) [NeZero q] :
    dsc (F.image (fun x => c + x)) q = dsc F q := by
  unfold dsc
  simp only [cv_image_add]
  exact Equiv.sum_comp (Equiv.subRight (c : ZMod q)) (fun a => |cv F q a|)

lemma sum_card_fibres (F : Finset ℕ) (q : ℕ) [NeZero q] :
    ∑ a : ZMod q, (((F.filter (fun x : ℕ => (x : ZMod q) = a)).card : ℕ) : ℝ) = F.card := by
  exact_mod_cast (card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod q))
    (s := F) (t := univ) (fun _ _ => mem_univ _)).symm

lemma sum_cv (F : Finset ℕ) (q : ℕ) [NeZero q] : ∑ a : ZMod q, cv F q a = 0 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold cv
  rw [sum_sub_distrib, sum_card_fibres, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

lemma dsc_le_two_card (F : Finset ℕ) (q : ℕ) [NeZero q] : dsc F q ≤ 2 * F.card := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h1 : ∀ a : ZMod q, |cv F q a|
      ≤ ((F.filter (fun x : ℕ => (x : ZMod q) = a)).card : ℝ) + F.card / q := by
    intro a
    unfold cv
    have h2 : (0 : ℝ) ≤ ((F.filter (fun x : ℕ => (x : ZMod q) = a)).card : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (F.card : ℝ) / q := by positivity
    rw [abs_le]
    constructor <;> linarith
  refine le_trans (sum_le_sum (fun a _ => h1 a)) (le_of_eq ?_)
  rw [sum_add_distrib, sum_card_fibres, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

lemma E_eq_dsc (F : Finset ℕ) (hF : F.Nonempty) (q : ℕ) [NeZero q] : E F q = dsc F q / F.card := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  unfold E dsc
  rw [sum_div]
  refine sum_congr rfl (fun a _ => ?_)
  have : cv F q a / F.card = prR F q a - 1 / q := by
    unfold cv prR
    field_simp
  rw [← this, abs_div, abs_of_pos hc]

/-- a set of residue classes -/
theorem abs_count_sub_le (F : Finset ℕ) (d : ℕ) [NeZero d] (S : Finset (ZMod d)) :
    |((F.filter (fun x : ℕ => (x : ZMod d) ∈ S)).card : ℝ) - F.card * S.card / d|
      ≤ dsc F d / 2 := by
  have h1 : ((F.filter (fun x : ℕ => (x : ZMod d) ∈ S)).card : ℝ) - F.card * S.card / d
      = ∑ a ∈ S, cv F d a := by
    have h2 : (F.filter (fun x : ℕ => (x : ZMod d) ∈ S)).card
        = ∑ a ∈ S, (F.filter (fun x : ℕ => (x : ZMod d) = a)).card := by
      rw [card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod d))
        (s := F.filter (fun x : ℕ => (x : ZMod d) ∈ S)) (t := S)
        (fun x hx => (mem_filter.mp hx).2)]
      refine sum_congr rfl (fun a ha => ?_)
      congr 1
      rw [filter_filter]
      refine filter_congr (fun x _ => ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩)
    unfold cv
    rw [sum_sub_distrib, h2, sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [h1]
  have h3 := sum_add_sum_compl S (fun a => cv F d a)
  rw [sum_cv] at h3
  have h4 := sum_add_sum_compl S (fun a => |cv F d a|)
  have h5 := abs_sum_le_sum_abs (fun a => cv F d a) S
  have h6 := abs_sum_le_sum_abs (fun a => cv F d a) Sᶜ
  have h7 : ∑ a ∈ Sᶜ, cv F d a = -∑ a ∈ S, cv F d a := by linarith
  rw [h7, abs_neg] at h6
  unfold dsc
  linarith

/-! ### Initial segments -/

noncomputable def Dseg (θ : ℕ → ℝ) (r : ℝ) (p q n : ℕ) [NeZero q] : ℝ :=
  ((range (p ^ (n ^ 2) + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
    (fun L => dsc ((ball θ r p n).filter (fun x => x < L)) q)) / (ball θ r p n).card

lemma ball_lt_pow {θ : ℕ → ℝ} {r : ℝ} {p n x : ℕ} (hp : 0 < p) (hx : x ∈ ball θ r p n) :
    x < p ^ (n ^ 2) := ((mem_ball_iff θ r p hp n x).mp hx).1

lemma dsc_le_Dseg {θ : ℕ → ℝ} {r : ℝ} {p q n : ℕ} [NeZero q] (hp : 0 < p)
    (hne : (ball θ r p n).Nonempty) (L : ℕ) :
    dsc ((ball θ r p n).filter (fun x => x < L)) q ≤ Dseg θ r p q n * (ball θ r p n).card := by
  have hc : (0 : ℝ) < (ball θ r p n).card := by exact_mod_cast hne.card_pos
  unfold Dseg
  rw [div_mul_cancel₀ _ hc.ne']
  have h1 : (ball θ r p n).filter (fun x => x < L)
      = (ball θ r p n).filter (fun x => x < min L (p ^ (n ^ 2))) :=
    filter_congr (fun x hx => by
      have := ball_lt_pow hp hx
      omega)
  rw [h1]
  exact le_sup' (fun L => dsc ((ball θ r p n).filter (fun x => x < L)) q)
    (mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))

lemma Dseg_le {θ : ℕ → ℝ} {r : ℝ} {p q n : ℕ} [NeZero q] (hne : (ball θ r p n).Nonempty) (B : ℝ)
    (h : ∀ L, dsc ((ball θ r p n).filter (fun x => x < L)) q ≤ B * (ball θ r p n).card) :
    Dseg θ r p q n ≤ B := by
  have hc : (0 : ℝ) < (ball θ r p n).card := by exact_mod_cast hne.card_pos
  unfold Dseg
  rw [div_le_iff₀ hc]
  exact sup'_le _ _ (fun L _ => h L)

lemma Dseg_nonneg (θ : ℕ → ℝ) (r : ℝ) (p q n : ℕ) [NeZero q] : 0 ≤ Dseg θ r p q n := by
  unfold Dseg
  refine div_nonneg (le_trans (dsc_nonneg _ q) (le_sup'
    (fun L => dsc ((ball θ r p n).filter (fun x => x < L)) q)
    (mem_range.mpr (Nat.succ_pos _) : 0 ∈ range (p ^ (n ^ 2) + 1)))) (Nat.cast_nonneg _)

lemma Dseg_le_two {θ : ℕ → ℝ} {r : ℝ} {p q n : ℕ} [NeZero q] (hne : (ball θ r p n).Nonempty) :
    Dseg θ r p q n ≤ 2 := by
  refine Dseg_le hne 2 (fun L => le_trans (dsc_le_two_card _ q) ?_)
  have : ((ball θ r p n).filter (fun x => x < L)).card ≤ (ball θ r p n).card :=
    card_le_card (filter_subset _ _)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) zero_le_two

/-- the numbers below `w` whose residue modulo `Qn` lies in `B` -/
def Pset (B : Finset ℕ) (Qn w : ℕ) : Finset ℕ := (range w).filter (fun x => x % Qn ∈ B)

lemma mem_Pset {B : Finset ℕ} {Qn w x : ℕ} : x ∈ Pset B Qn w ↔ x < w ∧ x % Qn ∈ B := by
  simp [Pset]

lemma Pset_zero (B : Finset ℕ) (Qn : ℕ) : Pset B Qn 0 = ∅ := by simp [Pset]

lemma Pset_split (B : Finset ℕ) (Qn t c : ℕ) (hc : c ≤ Qn) :
    Pset B Qn (Qn * t + c)
      = Pset B Qn (Qn * t) ∪ (B.filter (fun y => y < c)).image (fun y => Qn * t + y) := by
  ext x
  rw [mem_union, mem_Pset, mem_Pset, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge x (Qn * t) with h | h
    · exact Or.inl ⟨h, h2⟩
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h
      have hy : y < c := by omega
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hy hc)] at h2
      exact Or.inr ⟨y, mem_filter.mpr ⟨h2, hy⟩, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨by omega, h2⟩
    · rw [mem_filter] at hy
      refine ⟨by omega, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hy.2 hc)]
      exact hy.1

lemma Pset_split_disjoint (B : Finset ℕ) (Qn t c : ℕ) :
    Disjoint (Pset B Qn (Qn * t)) ((B.filter (fun y => y < c)).image (fun y => Qn * t + y)) := by
  rw [disjoint_left]
  intro x hx hx'
  rw [mem_Pset] at hx
  rw [mem_image] at hx'
  obtain ⟨y, _, rfl⟩ := hx'
  omega

lemma cv_Pset (B : Finset ℕ) (Qn w q : ℕ) (hQ : 0 < Qn) (a : ZMod q) :
    cv (Pset B Qn w) q a = cv (Pset B Qn (Qn * (w / Qn))) q a
      + cv ((B.filter (fun y => y < w % Qn)).image (fun y => Qn * (w / Qn) + y)) q a := by
  have h := Pset_split B Qn (w / Qn) (w % Qn) (Nat.mod_lt _ hQ).le
  rw [Nat.div_add_mod] at h
  rw [h, cv_union (Pset_split_disjoint _ _ _ _)]

/-- whole blocks -/
lemma sum_blocks_le (B : Finset ℕ) (Qn q : ℕ) [NeZero q] (hB : ∀ y ∈ B, y < Qn) (t1 t2 : ℕ)
    (h : t1 ≤ t2) :
    ∑ a : ZMod q, |cv (Pset B Qn (Qn * t2)) q a - cv (Pset B Qn (Qn * t1)) q a|
      ≤ ((t2 - t1 : ℕ) : ℝ) * dsc B q := by
  induction t2, h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have hstep : ∀ a : ZMod q, cv (Pset B Qn (Qn * (t + 1))) q a
        = cv (Pset B Qn (Qn * t)) q a + cv (B.image (fun y => Qn * t + y)) q a := by
      intro a
      have h1 := Pset_split B Qn t Qn le_rfl
      rw [filter_true_of_mem hB] at h1
      have h2 := Pset_split_disjoint B Qn t Qn
      rw [filter_true_of_mem hB] at h2
      rw [Nat.mul_succ, h1, cv_union h2]
    have hsum : ∑ a : ZMod q, |cv (B.image (fun y => Qn * t + y)) q a| = dsc B q :=
      dsc_image_add B (Qn * t) q
    have key : ∀ a : ZMod q,
        |cv (Pset B Qn (Qn * (t + 1))) q a - cv (Pset B Qn (Qn * t1)) q a|
          ≤ |cv (Pset B Qn (Qn * t)) q a - cv (Pset B Qn (Qn * t1)) q a|
            + |cv (B.image (fun y => Qn * t + y)) q a| := by
      intro a
      rw [hstep a, show cv (Pset B Qn (Qn * t)) q a + cv (B.image (fun y => Qn * t + y)) q a
        - cv (Pset B Qn (Qn * t1)) q a = (cv (Pset B Qn (Qn * t)) q a
          - cv (Pset B Qn (Qn * t1)) q a) + cv (B.image (fun y => Qn * t + y)) q a by ring]
      exact abs_add_le _ _
    refine le_trans (sum_le_sum (fun a _ => key a)) ?_
    rw [sum_add_distrib, hsum]
    have e1 : ((t + 1 - t1 : ℕ) : ℝ) = ((t - t1 : ℕ) : ℝ) + 1 := by
      have : t + 1 - t1 = (t - t1) + 1 := by omega
      rw [this]
      push_cast
      ring
    rw [e1, add_mul, one_mul]
    exact add_le_add ih le_rfl

/-- an interval of the periodic set -/
lemma sum_interval_le (B : Finset ℕ) (Qn q u w : ℕ) [NeZero q] (hQ : 0 < Qn) (hB : ∀ y ∈ B, y < Qn)
    (h : u ≤ w) :
    ∑ a : ZMod q, |cv (Pset B Qn w) q a - cv (Pset B Qn u) q a|
      ≤ ((w / Qn - u / Qn : ℕ) : ℝ) * dsc B q + dsc (B.filter (fun y => y < w % Qn)) q
        + dsc (B.filter (fun y => y < u % Qn)) q := by
  have key : ∀ a : ZMod q, |cv (Pset B Qn w) q a - cv (Pset B Qn u) q a|
      ≤ |cv (Pset B Qn (Qn * (w / Qn))) q a - cv (Pset B Qn (Qn * (u / Qn))) q a|
        + |cv ((B.filter (fun y => y < w % Qn)).image (fun y => Qn * (w / Qn) + y)) q a|
        + |cv ((B.filter (fun y => y < u % Qn)).image (fun y => Qn * (u / Qn) + y)) q a| := by
    intro a
    rw [cv_Pset B Qn w q hQ, cv_Pset B Qn u q hQ]
    set A := cv (Pset B Qn (Qn * (w / Qn))) q a
    set C := cv (Pset B Qn (Qn * (u / Qn))) q a
    set x := cv ((B.filter (fun y => y < w % Qn)).image (fun y => Qn * (w / Qn) + y)) q a
    set z := cv ((B.filter (fun y => y < u % Qn)).image (fun y => Qn * (u / Qn) + y)) q a
    have h1 : A + x - (C + z) = (A - C) + x + -z := by ring
    rw [h1]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg]
    exact add_le_add (abs_add_le _ _) le_rfl
  refine le_trans (sum_le_sum (fun a _ => key a)) ?_
  rw [sum_add_distrib, sum_add_distrib]
  refine add_le_add (add_le_add (sum_blocks_le B Qn q hB _ _ (Nat.div_le_div_right h))
    (le_of_eq ?_)) (le_of_eq ?_)
  · exact dsc_image_add _ _ q
  · exact dsc_image_add _ _ q

/-- a window of residues is one interval, or two -/
lemma Win_intervals (N : ℕ) (hN : 0 < N) (r θ : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∃ a len : ℕ, a < N ∧ len ≤ N ∧ (len : ℝ) < 2 * r * N + 1 ∧
      ∀ x, x ∈ Win N r θ 0 ↔ x < N ∧ ((a ≤ x ∧ x < a + len) ∨ x + N < a + len) := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set k0 : ℤ := ⌊(N : ℝ) * (θ - r) - 0⌋ + 1 with hk0
  set b : ℤ := ⌈(N : ℝ) * (θ + r) - 0⌉ with hb
  have hIco : Ints N r θ 0 = Ico k0 b := by
    ext k
    rw [Ints, mem_Ioo, mem_Ico, hk0, ← hb]
    omega
  set len := (Ints N r θ 0).card with hlen
  have hlenb : len = (b - k0).toNat := by rw [hlen, hIco, Int.card_Ico]
  have hlenN : len ≤ N := by
    rw [hlen, ← card_Win hN hr]
    have h1 : (Win N r θ 0).card ≤ (range N).card := card_le_card (filter_subset _ _)
    simpa using h1
  have hlt : (len : ℝ) < 2 * r * N + 1 := by
    have hpos : 0 < 2 * r * (N : ℝ) := by positivity
    rcases Nat.eq_zero_or_pos len with h | h
    · rw [h]
      push_cast
      linarith
    · have h1 : (len : ℤ) = b - k0 := by omega
      have h2 : (len : ℝ) = (b : ℝ) - k0 := by exact_mod_cast h1
      have h3 := Int.ceil_lt_add_one ((N : ℝ) * (θ + r) - 0)
      have h4 := Int.lt_floor_add_one ((N : ℝ) * (θ - r) - 0)
      rw [h2, hk0, hb]
      push_cast
      nlinarith
  set a : ℕ := (k0 % (N : ℤ)).toNat with ha
  have haz : (a : ℤ) = k0 % (N : ℤ) := by
    rw [ha]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hNz.ne')
  have haN : a < N := by
    have := Int.emod_lt_of_pos k0 hNz
    omega
  refine ⟨a, len, haN, hlenN, hlt, fun x => ?_⟩
  have hk0a : k0 = (a : ℤ) + (N : ℤ) * (k0 / (N : ℤ)) := by
    rw [haz]
    exact (Int.emod_add_mul_ediv k0 N).symm
  have hmod : ∀ i : ℕ, i < len → ((k0 + (i : ℤ)) % (N : ℤ)).toNat
      = if a + i < N then a + i else a + i - N := by
    intro i hi
    have h1 : (k0 + (i : ℤ)) % (N : ℤ) = ((a : ℤ) + i) % (N : ℤ) := by
      conv_lhs => rw [hk0a]
      rw [show (a : ℤ) + (N : ℤ) * (k0 / (N : ℤ)) + i = (a : ℤ) + i + (N : ℤ) * (k0 / (N : ℤ))
        by ring, Int.add_mul_emod_self_left]
    rw [h1]
    split_ifs with h
    · rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h)]
      omega
    · have h2 : ((a : ℤ) + i) % (N : ℤ) = (a : ℤ) + i - N := by
        rw [← Int.sub_emod_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [h2]
      omega
  rw [Win_eq_image hN, mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [hIco, mem_Ico] at hk
    obtain ⟨i, hi⟩ : ∃ i : ℕ, k = k0 + i := ⟨(k - k0).toNat, by omega⟩
    have hil : i < len := by omega
    rw [hi, hmod i hil]
    split_ifs with h
    · exact ⟨h, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  · rintro ⟨hx, h | h⟩
    · have hil : x - a < len := by omega
      refine ⟨k0 + ((x - a : ℕ) : ℤ), ?_, ?_⟩
      · rw [hIco, mem_Ico]
        omega
      · rw [hmod _ hil, ite_eq_left (by omega : a + (x - a) < N)]
        omega
    · have hil : x + N - a < len := by omega
      refine ⟨k0 + ((x + N - a : ℕ) : ℤ), ?_, ?_⟩
      · rw [hIco, mem_Ico]
        omega
      · rw [hmod _ hil, ite_eq_right (by omega : ¬a + (x + N - a) < N)]
        omega

lemma mem_ball_succ (θ : ℕ → ℝ) (r : ℝ) (p m x : ℕ) (hp : 0 < p) :
    x ∈ ball θ r p (m + 1) ↔
      x ∈ Win (Q p (m + 1) * T p (m + 1)) r (θ (m + 1)) 0 ∧ x % Q p (m + 1) ∈ ball θ r p m := by
  have hQ : Q p (m + 1) = p ^ (m ^ 2) := Q_succ p m
  have hQT : Q p (m + 1) * T p (m + 1) = p ^ ((m + 1) ^ 2) := Q_mul_T p m
  have hlow : ∀ j ∈ Icc 1 m, nd ((x : ℝ) / (p : ℝ) ^ (j ^ 2) - θ j)
      = nd (((x % p ^ (m ^ 2) : ℕ) : ℝ) / (p : ℝ) ^ (j ^ 2) - θ j) := by
    intro j hj
    rw [mem_Icc] at hj
    have hpj : (p : ℝ) ^ (j ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne')
    have hdvd : p ^ (m ^ 2) = p ^ (j ^ 2) * p ^ (m ^ 2 - j ^ 2) := by
      rw [← pow_add]
      congr 1
      have := Nat.pow_le_pow_left hj.2 2
      omega
    set w := x / p ^ (m ^ 2) with hw
    have h1 : (x : ℝ) = ((x % p ^ (m ^ 2) : ℕ) : ℝ) + (p : ℝ) ^ (j ^ 2) * ((p ^ (m ^ 2 - j ^ 2) * w : ℕ) : ℝ) := by
      have h2 : x = x % p ^ (m ^ 2) + p ^ (j ^ 2) * (p ^ (m ^ 2 - j ^ 2) * w) := by
        rw [← mul_assoc, ← hdvd, hw]
        exact (Nat.mod_add_div x _).symm
      exact_mod_cast h2
    have h3 : (x : ℝ) / (p : ℝ) ^ (j ^ 2) - θ j
        = (((x % p ^ (m ^ 2) : ℕ) : ℝ) / (p : ℝ) ^ (j ^ 2) - θ j)
          + (((p ^ (m ^ 2 - j ^ 2) * w : ℕ) : ℤ) : ℝ) := by
      conv_lhs => rw [h1]
      rw [Int.cast_natCast]
      field_simp
      ring
    rw [h3, nd_add_int]
  have htop : x ∈ Win (Q p (m + 1) * T p (m + 1)) r (θ (m + 1)) 0 ↔
      x < p ^ ((m + 1) ^ 2) ∧ nd ((x : ℝ) / (p : ℝ) ^ ((m + 1) ^ 2) - θ (m + 1)) < r := by
    rw [Win, mem_filter, mem_range, hQT, add_zero]
    push_cast
    rfl
  rw [htop, mem_ball_iff θ r p hp, mem_ball_iff θ r p hp, hQ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, h2 _ (mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩, Nat.mod_lt _ (pow_pos hp _), fun j hj => ?_⟩
    rw [← hlow j hj]
    exact h2 j (by
      rw [mem_Icc] at hj ⊢
      omega)
  · rintro ⟨⟨h1, h2⟩, _, h4⟩
    refine ⟨h1, fun j hj => ?_⟩
    rw [mem_Icc] at hj
    rcases eq_or_lt_of_le hj.2 with h | h
    · rw [h]
      exact h2
    · have hj' : j ∈ Icc 1 m := mem_Icc.mpr ⟨hj.1, by omega⟩
      rw [hlow j hj']
      exact h4 j hj'

lemma card_ball_succ_ge (θ : ℕ → ℝ) (r : ℝ) (p m : ℕ) (hp : 0 < p) (hr : r < 1 / 2)
    (hT : 1 < r * (T p (m + 1) : ℝ)) :
    ((ball θ r p m).card : ℝ) * (2 * r * (T p (m + 1) : ℝ) - 1) ≤ (ball θ r p (m + 1)).card := by
  set A := ball θ r p m with hA
  set S := (A ×ˢ range (T p (m + 1))).filter (fun yt => yt.2 ∈ H θ r p (m + 1) yt.1) with hS
  have hAlt : ∀ y ∈ A, y < Q p (m + 1) := ball_lt hp m
  have hball : (ball θ r p (m + 1)).card = S.card := by
    have h1 : ball θ r p (m + 1) = S.image (fun yt => yt.1 + Q p (m + 1) * yt.2) := rfl
    rw [h1]
    exact card_image_of_injOn ((injOn_digit (Q_pos hp) A (range (T p (m + 1))) hAlt).mono
      (coe_subset.mpr (filter_subset _ _)))
  have hfib : ∀ y ∈ A, (S.filter (fun yt => yt.1 = y)) = ({y} ×ˢ H θ r p (m + 1) y) := by
    intro y hy
    ext ⟨a, t⟩
    simp only [hS, mem_filter, mem_product, mem_singleton, mem_range]
    constructor
    · rintro ⟨⟨_, ht⟩, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨⟨⟨hy, mem_H_lt ht⟩, ht⟩, rfl⟩
  have hScard : S.card = ∑ y ∈ A, (H θ r p (m + 1) y).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
      (fun yt hyt => (mem_product.mp (filter_subset _ _ hyt)).1)]
    refine sum_congr rfl (fun y hy => ?_)
    rw [hfib y hy, card_product, card_singleton, one_mul]
  rw [hball, hScard]
  push_cast
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun y _ => (card_Win_bounds (T_pos hp) hr hT).1)

/-- **One step for the worst initial segment.** -/
theorem segment_step (θ : ℕ → ℝ) (r : ℝ) (p q m : ℕ) [NeZero q] (hp : 0 < p) (hr : r < 1 / 2)
    (hT : 1 < r * (T p (m + 1) : ℝ)) (hne : (ball θ r p m).Nonempty) :
    Dseg θ r p q (m + 1)
      ≤ (2 * r * (T p (m + 1) : ℝ) * E (ball θ r p m) q + 4 * Dseg θ r p q m)
        / (2 * r * (T p (m + 1) : ℝ) - 2) := by
  set B := ball θ r p m with hBdef
  set Qn := Q p (m + 1) with hQn
  set Tn := T p (m + 1) with hTn
  have hQ0 : 0 < Qn := Q_pos hp
  have hT0 : 0 < Tn := T_pos hp
  have hBlt : ∀ y ∈ B, y < Qn := ball_lt hp m
  have hTr : (0 : ℝ) < Tn := by exact_mod_cast hT0
  have hr0 : 0 < r := by
    by_contra hc
    push Not at hc
    have : r * (Tn : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hTr.le
    linarith
  have hv : (0 : ℝ) < B.card := by exact_mod_cast hne.card_pos
  set v : ℝ := (B.card : ℝ) with hvdef
  set Em := E B q with hEm
  set Dm := Dseg θ r p q m with hDm
  have hdscB : dsc B q = v * Em := by
    rw [hEm, E_eq_dsc B hne]
    field_simp
    rw [hvdef]
  have hpart : ∀ c, dsc (B.filter (fun y => y < c)) q ≤ Dm * v := fun c => dsc_le_Dseg hp hne c
  have hEmD : v * Em ≤ Dm * v := by
    have h1 : B.filter (fun y => y < Qn) = B := filter_true_of_mem hBlt
    have h2 := hpart Qn
    rwa [h1, hdscB] at h2
  have hEm0 : 0 ≤ Em := E_nonneg _ _
  have hDm0 : 0 ≤ Dm := Dseg_nonneg _ _ _ _ _
  have hcard := card_ball_succ_ge θ r p m hp hr hT
  rw [← hBdef, ← hTn, ← hvdef] at hcard
  have hden : (0 : ℝ) < 2 * r * (Tn : ℝ) - 2 := by nlinarith
  have hne' : (ball θ r p (m + 1)).Nonempty := by
    rw [← card_pos]
    have h1 : (0 : ℝ) < v * (2 * r * (Tn : ℝ) - 1) := mul_pos hv (by linarith)
    have : (0 : ℝ) < ((ball θ r p (m + 1)).card : ℝ) := lt_of_lt_of_le h1 hcard
    exact_mod_cast this
  refine Dseg_le hne' _ (fun L => ?_)
  obtain ⟨a, len, haN, hlenN, hlen, hmem⟩ :=
    Win_intervals (Qn * Tn) (Nat.mul_pos hQ0 hT0) r (θ (m + 1)) hr0 hr
  set N := Qn * Tn with hNdef
  set w1 := min (min (a + len) N) L with hw1
  set u1 := min a w1 with hu1
  set w2 := min (a + len - N) L with hw2
  have hu1w1 : u1 ≤ w1 := min_le_right _ _
  have hset : (ball θ r p (m + 1)).filter (fun x => x < L)
      = (Pset B Qn w1 \ Pset B Qn u1) ∪ Pset B Qn w2 := by
    ext x
    rw [mem_filter, mem_ball_succ θ r p m x hp, ← hQn, ← hTn, ← hNdef, hmem x, mem_union,
      Finset.mem_sdiff, mem_Pset, mem_Pset, mem_Pset, ← hBdef]
    constructor
    · rintro ⟨⟨⟨hxN, hw⟩, hxB⟩, hxL⟩
      rcases hw with h | h
      · left
        exact ⟨⟨by omega, hxB⟩, fun hc => by omega⟩
      · right
        exact ⟨by omega, hxB⟩
    · rintro (⟨⟨h1, hxB⟩, h2⟩ | ⟨h1, hxB⟩)
      · have h3 : ¬x < u1 := fun hc => h2 ⟨hc, hxB⟩
        exact ⟨⟨⟨by omega, Or.inl (by omega)⟩, hxB⟩, by omega⟩
      · exact ⟨⟨⟨by omega, Or.inr (by omega)⟩, hxB⟩, by omega⟩
  have hsub : Pset B Qn u1 ⊆ Pset B Qn w1 := by
    intro x hx
    rw [mem_Pset] at hx ⊢
    exact ⟨lt_of_lt_of_le hx.1 hu1w1, hx.2⟩
  have hdisj : Disjoint (Pset B Qn w1 \ Pset B Qn u1) (Pset B Qn w2) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [Finset.mem_sdiff, mem_Pset, mem_Pset] at hx
    rw [mem_Pset] at hx'
    have h3 : ¬x < u1 := fun hc => hx.2 ⟨hc, hx.1.2⟩
    omega
  set tb := (w1 / Qn - u1 / Qn) + w2 / Qn with htb
  have htotal : dsc ((ball θ r p (m + 1)).filter (fun x => x < L)) q
      ≤ (tb : ℝ) * (v * Em) + 3 * (Dm * v) := by
    have h1 : dsc ((ball θ r p (m + 1)).filter (fun x => x < L)) q
        ≤ (∑ a : ZMod q, |cv (Pset B Qn w1) q a - cv (Pset B Qn u1) q a|)
          + ∑ a : ZMod q, |cv (Pset B Qn w2) q a - cv (Pset B Qn 0) q a| := by
      rw [hset]
      unfold dsc
      rw [← sum_add_distrib]
      refine sum_le_sum (fun a _ => ?_)
      rw [cv_union hdisj, cv_sdiff hsub, Pset_zero, cv_empty, sub_zero]
      exact abs_add_le _ _
    have h2 := sum_interval_le B Qn q u1 w1 hQ0 hBlt hu1w1
    have h3 := sum_interval_le B Qn q 0 w2 hQ0 hBlt (Nat.zero_le _)
    have h4 : B.filter (fun y => y < 0 % Qn) = ∅ := by simp
    rw [h4, dsc_empty, Nat.zero_div, Nat.sub_zero, add_zero] at h3
    rw [hdscB] at h2 h3
    have h5 := hpart (w1 % Qn)
    have h6 := hpart (u1 % Qn)
    have h7 := hpart (w2 % Qn)
    have e1 : (tb : ℝ) * (v * Em) = ((w1 / Qn - u1 / Qn : ℕ) : ℝ) * (v * Em)
        + ((w2 / Qn : ℕ) : ℝ) * (v * Em) := by
      rw [htb, Nat.cast_add, add_mul]
    linarith
  have htbQ : tb * Qn + 1 ≤ len + Qn := by
    have h1 := Nat.div_add_mod w1 Qn
    have h2 := Nat.div_add_mod u1 Qn
    have h3 := Nat.div_add_mod w2 Qn
    have h4 := Nat.mod_lt u1 hQ0
    have h5 : u1 / Qn ≤ w1 / Qn := Nat.div_le_div_right hu1w1
    have h6 : (w1 - u1) + w2 ≤ len := by omega
    have h7 : tb * Qn + Qn * (u1 / Qn) = Qn * (w1 / Qn) + Qn * (w2 / Qn) := by
      rw [htb, Nat.add_mul, Nat.mul_comm (w1 / Qn - u1 / Qn), Nat.mul_comm (w2 / Qn),
        Nat.mul_sub]
      have := Nat.mul_le_mul_left Qn h5
      omega
    omega
  have htbr : (tb : ℝ) < 2 * r * Tn + 1 := by
    have h1 : (tb : ℝ) * Qn + 1 ≤ len + Qn := by exact_mod_cast htbQ
    have h2 : (len : ℝ) < 2 * r * ((Qn : ℝ) * Tn) + 1 := by
      have : ((N : ℕ) : ℝ) = (Qn : ℝ) * Tn := by
        rw [hNdef]
        push_cast
        rfl
      rwa [this] at hlen
    have hQr : (0 : ℝ) < Qn := by exact_mod_cast hQ0
    have h3 : (tb : ℝ) * Qn < (2 * r * Tn + 1) * Qn := by
      have e1 : (2 * r * (Tn : ℝ) + 1) * Qn = 2 * r * ((Qn : ℝ) * Tn) + Qn := by ring
      linarith
    exact lt_of_mul_lt_mul_right h3 hQr.le
  have hfinal : dsc ((ball θ r p (m + 1)).filter (fun x => x < L)) q
      ≤ v * (2 * r * Tn * Em + 4 * Dm) := by
    have h1 : (tb : ℝ) * (v * Em) ≤ (2 * r * Tn + 1) * (v * Em) :=
      mul_le_mul_of_nonneg_right htbr.le (mul_nonneg hv.le hEm0)
    have e1 : (2 * r * (Tn : ℝ) + 1) * (v * Em) = v * (2 * r * Tn * Em) + v * Em := by ring
    have e2 : v * (2 * r * Tn * Em + 4 * Dm) = v * (2 * r * Tn * Em) + 4 * (Dm * v) := by ring
    linarith
  refine le_trans hfinal ?_
  have hnum : 0 ≤ 2 * r * (Tn : ℝ) * Em + 4 * Dm := by
    have : 0 ≤ 2 * r * (Tn : ℝ) * Em :=
      mul_nonneg (mul_nonneg (by linarith) hTr.le) hEm0
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have h1 : v * (2 * r * (Tn : ℝ) - 2) ≤ (ball θ r p (m + 1)).card :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hv.le) hcard
  have h2 := mul_le_mul_of_nonneg_left h1 hnum
  have e3 : v * (2 * r * (Tn : ℝ) * Em + 4 * Dm) * (2 * r * Tn - 2)
      = (2 * r * (Tn : ℝ) * Em + 4 * Dm) * (v * (2 * r * Tn - 2)) := by ring
  rw [e3]
  exact h2

/-- the form with `8 D` -/
theorem segment_step_eight (θ : ℕ → ℝ) (r : ℝ) (p q m : ℕ) [NeZero q] (hp : 0 < p) (hr : r < 1 / 2)
    (hT : 1 < r * (T p (m + 1) : ℝ)) (hne : (ball θ r p m).Nonempty) :
    Dseg θ r p q (m + 1)
      ≤ (2 * r * (T p (m + 1) : ℝ) * E (ball θ r p m) q + 8 * Dseg θ r p q m)
        / (2 * r * (T p (m + 1) : ℝ) - 2) := by
  refine le_trans (segment_step θ r p q m hp hr hT hne) ?_
  have hden : (0 : ℝ) ≤ 2 * r * (T p (m + 1) : ℝ) - 2 := by linarith
  refine div_le_div_of_nonneg_right ?_ hden
  have := Dseg_nonneg θ r p q m
  linarith

/-! ### The ranges of moduli for initial segments -/

section
variable {r ρ : ℝ} {p : ℕ}

lemma seg_large (P : Params r p ρ) {θ : ℕ → ℝ} (B : Block θ r p ρ) (m q : ℕ) [NeZero q]
    (hT : 2 ≤ r * (T p (m + 1) : ℝ)) :
    Dseg θ r p q (m + 1) ≤ 2 * E (ball θ r p m) q + 8 / r * ((p : ℝ)⁻¹) ^ (m + 1) := by
  have h := segment_step θ r p q m P.p_pos P.lt_half (by linarith) (B.nonempty m)
  have hD := Dseg_le_two (q := q) (B.nonempty m)
  have hE := E_nonneg (ball θ r p m) q
  have hTr : (0 : ℝ) < T p (m + 1) := by exact_mod_cast T_pos P.p_pos
  have hrT : 0 < r * (T p (m + 1) : ℝ) := mul_pos P.pos hTr
  have h1 : (2 * r * (T p (m + 1) : ℝ) * E (ball θ r p m) q + 4 * Dseg θ r p q m)
      / (2 * r * (T p (m + 1) : ℝ) - 2)
      ≤ (2 * r * (T p (m + 1) : ℝ) * E (ball θ r p m) q + 8) / (r * (T p (m + 1) : ℝ)) := by
    refine div_le_div₀ ?_ (by linarith) hrT (by linarith)
    have : 0 ≤ 2 * r * (T p (m + 1) : ℝ) * E (ball θ r p m) q := by
      have h2 : 0 ≤ 2 * r * (T p (m + 1) : ℝ) := by linarith
      exact mul_nonneg h2 hE
    linarith
  have h2 : (2 * r * (T p (m + 1) : ℝ) * E (ball θ r p m) q + 8) / (r * (T p (m + 1) : ℝ))
      = 2 * E (ball θ r p m) q + 8 / r * (1 / (T p (m + 1) : ℝ)) := by
    have hr0 : r ≠ 0 := P.pos.ne'
    field_simp
  have h3 : 1 / (T p (m + 1) : ℝ) ≤ ((p : ℝ)⁻¹) ^ (m + 1) := by
    rw [inv_pow, one_div]
    refine inv_anti₀ (pow_pos (lt_trans one_pos P.one_lt_p) _) ?_
    have : p ^ (m + 1) ≤ T p (m + 1) := Nat.pow_le_pow_right P.p_pos (by omega)
    exact_mod_cast this
  have h4 : (0 : ℝ) ≤ 8 / r := div_nonneg (by norm_num) P.pos.le
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  linarith

/-- **Exponential decay for every initial segment**, for all moduli up to `p^(α N)`. -/
theorem seg_exp (P : Params r p ρ) (α : ℝ) (hα : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (θ : ℕ → ℝ), Block θ r p ρ → ∀ (N q : ℕ) [NeZero q],
      Nat.Coprime p q → (q : ℝ) ≤ (p : ℝ) ^ (α * N) → Dseg θ r p q N ≤ C * exp (-c * N) := by
  have hp0 : (0 : ℝ) < p := lt_trans one_pos P.one_lt_p
  have hp1 : (1 : ℝ) ≤ p := P.one_lt_p.le
  have hlogp : 0 < log p := log_pos P.one_lt_p
  obtain ⟨C1, c1, hC1, hc1, h1⟩ := P.exp_decay (2 * α) (by linarith)
  set c := min c1 (log p) with hc
  have hc0 : 0 < c := lt_min hc1 hlogp
  set C2 := 2 * C1 * exp c1 + 8 / r with hC2
  have hC20 : 0 < C2 := by
    have h8 : 0 < 8 / r := div_pos (by norm_num) P.pos
    have : 0 < 2 * C1 * exp c1 := mul_pos (by linarith) (exp_pos _)
    linarith
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp P.eventually_long
  set N0 := max N1 2 with hN0
  refine ⟨max C2 (2 * exp (c * N0)), c, lt_max_of_lt_left hC20, hc0, fun θ B N q _ hcop hq => ?_⟩
  refine Block.all_N (f := fun N' => Dseg θ r p q N) C2 c hC20 hc0 N0 N
    (Dseg_le_two (B.nonempty N)) (N : ℝ) (fun h => by exact_mod_cast h.le) (fun hN => ?_)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hT : 2 ≤ r * (T p (m + 1) : ℝ) :=
    hN1 (m + 1) (le_trans (le_max_left _ _) hN) (m + 1) (by omega)
  have h2 := seg_large P B m q hT
  have h3 := h1 θ B m q hcop (le_trans hq (rpow_le_rpow_of_exponent_le hp1 (by
    have h4 : ((m + 1 : ℕ) : ℝ) ≤ 2 * m := by
      have : m + 1 ≤ 2 * m := by omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_left h4 hα.le
    linarith)))
  have h5 : exp (-c1 * (m : ℝ)) ≤ exp c1 * exp (-c * ((m + 1 : ℕ) : ℝ)) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have h6 : c * ((m + 1 : ℕ) : ℝ) ≤ c1 * ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    push_cast at h6 ⊢
    linarith
  have h7 : ((p : ℝ)⁻¹) ^ (m + 1) ≤ exp (-c * ((m + 1 : ℕ) : ℝ)) := by
    have h8 : ((p : ℝ)⁻¹) ^ (m + 1) = exp (-log p * ((m + 1 : ℕ) : ℝ)) := by
      rw [mul_comm, exp_nat_mul, exp_neg, exp_log hp0]
    rw [h8]
    refine exp_le_exp.mpr ?_
    have h9 : c * ((m + 1 : ℕ) : ℝ) ≤ log p * ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    linarith
  have h10 : 2 * E (ball θ r p m) q ≤ 2 * C1 * exp c1 * exp (-c * ((m + 1 : ℕ) : ℝ)) := by
    have h11 := le_trans h3 (mul_le_mul_of_nonneg_left h5 hC1.le)
    have e : 2 * C1 * exp c1 * exp (-c * ((m + 1 : ℕ) : ℝ))
        = 2 * (C1 * (exp c1 * exp (-c * ((m + 1 : ℕ) : ℝ)))) := by ring
    linarith
  have h12 : (0 : ℝ) ≤ 8 / r := div_nonneg (by norm_num) P.pos.le
  have h13 := mul_le_mul_of_nonneg_left h7 h12
  have e : C2 * exp (-c * ((m + 1 : ℕ) : ℝ))
      = 2 * C1 * exp c1 * exp (-c * ((m + 1 : ℕ) : ℝ))
        + 8 / r * exp (-c * ((m + 1 : ℕ) : ℝ)) := by
    rw [hC2]
    ring
  linarith

/-- targets `0` -/
theorem seg_exp_zero (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (α : ℝ)
    (hα : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      (q : ℝ) ≤ (p : ℝ) ^ (α * N) → Dseg (fun _ => 0) r p q N ≤ C * exp (-c * N) := by
  have B := block_zero r p hp hr0 hr
  obtain ⟨C, c, hC, hc, h⟩ := seg_exp B.toParams α hα
  exact ⟨C, c, hC, hc, h _ B⟩

/-- arbitrary targets, with constants chosen before them -/
theorem seg_exp_targets (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr : r < 1 / 2) (hrp : 1 < 2 * r * p) (α : ℝ)
    (hα : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (θ : ℕ → ℝ) (N q : ℕ) [NeZero q], Nat.Coprime p q →
      (q : ℝ) ≤ (p : ℝ) ^ (α * N) → Dseg θ r p q N ≤ C * exp (-c * N) := by
  obtain ⟨C, c, hC, hc, h⟩ := seg_exp (params_targets r p hp hr hrp) α hα
  exact ⟨C, c, hC, hc, fun θ => h θ (block_targets θ r p hp hr hrp)⟩

/-- **`log q_N = o(N^(3/2))`**: every initial segment is equidistributed. -/
theorem seg_tendsto {θ : ℕ → ℝ} (B : Block θ r p ρ) (q : ℕ → ℕ) [∀ N, NeZero (q N)]
    (hcop : ∀ N, Nat.Coprime p (q N))
    (hq : Tendsto (fun N : ℕ => log (q N) / (N : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => Dseg θ r p (q N) N) atTop (𝓝 0) := by
  have P := B.toParams
  have hr1 : r < 1 := lt_trans P.lt_half (by norm_num)
  have hp0 : (0 : ℝ) < p := lt_trans one_pos P.one_lt_p
  have hlogp : 0 < log p := log_pos P.one_lt_p
  have ha : 0 < log (1 / ρ) := by
    rw [one_div, log_inv]
    exact neg_pos.mpr (log_neg P.rho_pos P.rho_lt)
  have hb : 0 < log (1 / r) := by
    rw [one_div, log_inv]
    exact neg_pos.mpr (log_neg P.pos hr1)
  set R := 2 * log (1 / ρ) / (5 * log (1 / r)) with hR
  have hR0 : 0 < R := div_pos (by linarith) (by linarith)
  set c0 := √(R / 2) with hc0def
  have hc0 : 0 < c0 := Real.sqrt_pos.mpr (by linarith)
  have hcond : c0 ^ 2 < R := by
    rw [hc0def, Real.sq_sqrt (by linarith)]
    linarith
  obtain ⟨C, c, _, hc, h⟩ := P.sqrt_decay c0 hc0 hcond
  have hb' : ∀ᶠ m : ℕ in atTop, Dseg θ r p (q (m + 1)) (m + 1)
      ≤ 2 * (C * exp (-c * √(m : ℝ))) + 8 / r * ((p : ℝ)⁻¹) ^ (m + 1) := by
    have h1 := (tendsto_add_atTop_nat 1).eventually
      (hq.eventually_le_const (div_pos (mul_pos hc0 hlogp) (by norm_num : (0 : ℝ) < 3)))
    have h2 := (tendsto_add_atTop_nat 1).eventually P.eventually_long
    filter_upwards [h1, h2, eventually_ge_atTop 1] with m hm1 hm2 hm
    have hT : 2 ≤ r * (T p (m + 1) : ℝ) := hm2 (m + 1) (by omega)
    refine le_trans (seg_large P B m (q (m + 1)) hT) (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left (h θ B m (q (m + 1)) (hcop _) ?_) zero_le_two
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hM0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpow : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hM0 _
    rw [div_le_iff₀ hpow] at hm1
    have h3 : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * (m : ℝ) ^ (3 / 2 : ℝ) := by
      have h4 : ((m + 1 : ℕ) : ℝ) ≤ 2 * m := by
        push_cast
        linarith
      have h5 : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (m : ℝ)) ^ (3 / 2 : ℝ) :=
        rpow_le_rpow hM0.le h4 (by norm_num)
      rw [mul_rpow zero_le_two hm0.le] at h5
      have h6 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        have h7 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
          rw [← rpow_natCast, ← rpow_mul zero_le_two]
          norm_num
        have h8 : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := rpow_nonneg zero_le_two _
        nlinarith
      exact le_trans h5 (mul_le_mul_of_nonneg_right h6 (rpow_nonneg hm0.le _))
    rw [logb, div_le_iff₀ hlogp]
    have h9 : c0 * log p / 3 * ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
        ≤ c0 * log p / 3 * (3 * (m : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 (div_nonneg (mul_nonneg hc0.le hlogp.le) (by norm_num))
    have e : c0 * log p / 3 * (3 * (m : ℝ) ^ (3 / 2 : ℝ))
        = c0 * (m : ℝ) ^ (3 / 2 : ℝ) * log p := by ring
    linarith
  have hlim : Tendsto (fun m : ℕ => 2 * (C * exp (-c * √(m : ℝ)))
      + 8 / r * ((p : ℝ)⁻¹) ^ (m + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => c * √(m : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
    have h2 : Tendsto (fun m : ℕ => exp (-c * √(m : ℝ))) atTop (𝓝 0) := by
      refine (tendsto_exp_neg_atTop_nhds_zero.comp h1).congr (fun m => ?_)
      simp [Function.comp, neg_mul]
    have h3 : Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le)
        (inv_lt_one_of_one_lt₀ P.one_lt_p)).comp (tendsto_add_atTop_nat 1)
    have h4 := ((h2.const_mul C).const_mul 2).add (h3.const_mul (8 / r))
    simpa using h4
  have hshift : Tendsto (fun m => Dseg θ r p (q (m + 1)) (m + 1)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun m => Dseg_nonneg _ _ _ _ _)) hb' hlim
  exact (tendsto_add_atTop_iff_nat (f := fun N => Dseg θ r p (q N) N) 1).mp hshift

end

/-! ### Two further tests, to the bases `b` and `c` -/

/-- the accepted classes of `x` for the test to the base `b` on `x + δ` -/
noncomputable def acc (r : ℝ) (b J : ℕ) (δ : ℤ) : Finset (ZMod (b ^ (J ^ 2))) :=
  (ball (fun _ => 0) r b J).image (fun y : ℕ => (y : ZMod (b ^ (J ^ 2))) - (δ : ZMod (b ^ (J ^ 2))))

lemma card_acc (r : ℝ) (b J : ℕ) (δ : ℤ) (hb : 0 < b) :
    (acc r b J δ).card = (ball (fun _ => 0) r b J).card := by
  refine card_image_of_injOn (fun y hy y' hy' h => ?_)
  have h1 := ball_lt_pow hb hy
  have h2 := ball_lt_pow hb hy'
  have h3 : (y : ZMod (b ^ (J ^ 2))) = (y' : ZMod (b ^ (J ^ 2))) := sub_left_inj.mp h
  have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h4

lemma test_iff_acc (r : ℝ) (b J x : ℕ) (δ : ℤ) (hb : 0 < b) :
    (∀ j ∈ Icc 1 J, nd (((x : ℝ) + δ) / (b : ℝ) ^ (j ^ 2)) < r)
      ↔ (x : ZMod (b ^ (J ^ 2))) ∈ acc r b J δ := by
  set M := b ^ (J ^ 2) with hM
  have hM0 : 0 < M := pow_pos hb _
  have : NeZero M := ⟨hM0.ne'⟩
  set z : ℕ := ((x : ZMod M) + (δ : ZMod M)).val with hz
  have hzM : z < M := ZMod.val_lt _
  have hzc : ((z : ℕ) : ZMod M) = (x : ZMod M) + (δ : ZMod M) := ZMod.natCast_zmod_val _
  obtain ⟨k, hk⟩ : (M : ℤ) ∣ ((x : ℤ) + δ - z) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hzc]
    ring
  have hnd : ∀ j ∈ Icc 1 J, nd (((x : ℝ) + δ) / (b : ℝ) ^ (j ^ 2))
      = nd ((z : ℝ) / (b : ℝ) ^ (j ^ 2) - 0) := by
    intro j hj
    rw [mem_Icc] at hj
    have hbj : (b : ℝ) ^ (j ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hb.ne')
    have hdvd : M = b ^ (j ^ 2) * b ^ (J ^ 2 - j ^ 2) := by
      rw [hM, ← pow_add]
      congr 1
      have := Nat.pow_le_pow_left hj.2 2
      omega
    have h1 : (x : ℝ) + δ = (z : ℝ) + (b : ℝ) ^ (j ^ 2) * ((((b ^ (J ^ 2 - j ^ 2) : ℕ) : ℤ) * k : ℤ) : ℝ) := by
      have h2 : (x : ℤ) + δ = (z : ℤ) + (b : ℤ) ^ (j ^ 2) * (((b ^ (J ^ 2 - j ^ 2) : ℕ) : ℤ) * k) := by
        have h3 : (M : ℤ) = (b : ℤ) ^ (j ^ 2) * ((b ^ (J ^ 2 - j ^ 2) : ℕ) : ℤ) := by
          exact_mod_cast hdvd
        rw [← mul_assoc, ← h3, ← hk]
        ring
      exact_mod_cast h2
    have h4 : ((x : ℝ) + δ) / (b : ℝ) ^ (j ^ 2) = ((z : ℝ) / (b : ℝ) ^ (j ^ 2) - 0)
        + (((((b ^ (J ^ 2 - j ^ 2) : ℕ) : ℤ) * k : ℤ)) : ℝ) := by
      rw [h1, sub_zero, add_div, mul_div_cancel_left₀ _ hbj]
    rw [h4, nd_add_int]
  have hmem : (x : ZMod M) ∈ acc r b J δ ↔ z ∈ ball (fun _ => 0) r b J := by
    rw [acc, mem_image]
    constructor
    · rintro ⟨y, hy, h⟩
      have h1 : (y : ZMod M) = (z : ZMod M) := by
        rw [hzc, ← h]
        ring
      have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
      rw [Nat.mod_eq_of_lt (ball_lt_pow hb hy), Nat.mod_eq_of_lt hzM] at h2
      rwa [← h2]
    · intro h
      exact ⟨z, h, by rw [hzc]; ring⟩
  rw [hmem, mem_ball_iff _ _ _ hb]
  constructor
  · intro h
    exact ⟨hzM, fun j hj => by rw [← hnd j hj]; exact h j hj⟩
  · intro h j hj
    rw [hnd j hj]
    exact h.2 j hj

section
variable (θ : ℕ → ℝ) (r : ℝ) (p b c N J H : ℕ) (δ1 δ2 : ℤ)

/-- the elements of `[u, w)` which pass all three tests -/
noncomputable def passing (u w : ℕ) : Finset ℕ :=
  (Ico u w).filter (fun x => x ∈ ball θ r p N
    ∧ (∀ j ∈ Icc 1 J, nd (((x : ℝ) + δ1) / (b : ℝ) ^ (j ^ 2)) < r)
    ∧ (∀ j ∈ Icc 1 H, nd (((x : ℝ) + δ2) / (c : ℝ) ^ (j ^ 2)) < r))

lemma passing_bound (hb : 0 < b) (hc : 0 < c) (hbc : Nat.Coprime b c) (u w : ℕ) :
    |((passing θ r p b c N J H δ1 δ2 u w).card : ℝ)
        - ((ball θ r p N).filter (fun x => u ≤ x ∧ x < w)).card
          * (ball (fun _ => 0) r b J).card * (ball (fun _ => 0) r c H).card
          / ((b ^ (J ^ 2) * c ^ (H ^ 2) : ℕ) : ℝ)|
      ≤ (haveI : NeZero (b ^ (J ^ 2) * c ^ (H ^ 2)) :=
          ⟨(Nat.mul_pos (pow_pos hb _) (pow_pos hc _)).ne'⟩
        dsc ((ball θ r p N).filter (fun x => u ≤ x ∧ x < w)) (b ^ (J ^ 2) * c ^ (H ^ 2)) / 2) := by
  set M1 := b ^ (J ^ 2) with hM1
  set M2 := c ^ (H ^ 2) with hM2
  have h1 : NeZero M1 := ⟨(pow_pos hb _).ne'⟩
  have h2 : NeZero M2 := ⟨(pow_pos hc _).ne'⟩
  have hd : NeZero (M1 * M2) := ⟨(Nat.mul_pos (pow_pos hb _) (pow_pos hc _)).ne'⟩
  have hco : Nat.Coprime M1 M2 := Nat.Coprime.pow _ _ hbc
  set cr := ZMod.chineseRemainder hco with hcr
  set S : Finset (ZMod (M1 * M2)) :=
    univ.filter (fun a => (cr a).1 ∈ acc r b J δ1 ∧ (cr a).2 ∈ acc r c H δ2) with hS
  have hScard : S.card = (ball (fun _ => 0) r b J).card * (ball (fun _ => 0) r c H).card := by
    have h3 : S.card = (acc r b J δ1 ×ˢ acc r c H δ2).card := by
      refine card_bij (fun a _ => cr a) (fun a ha => ?_) (fun a _ a' _ h => cr.injective h)
        (fun y hy => ?_)
      · rw [hS, mem_filter] at ha
        exact mem_product.mpr ha.2
      · refine ⟨cr.symm y, ?_, cr.apply_symm_apply y⟩
        rw [hS, mem_filter, cr.apply_symm_apply]
        exact ⟨mem_univ _, mem_product.mp hy⟩
    rw [h3, card_product, card_acc r b J δ1 hb, card_acc r c H δ2 hc]
  set F := (ball θ r p N).filter (fun x => u ≤ x ∧ x < w) with hF
  have hpass : passing θ r p b c N J H δ1 δ2 u w
      = F.filter (fun x : ℕ => (x : ZMod (M1 * M2)) ∈ S) := by
    ext x
    have hcrx : cr (x : ZMod (M1 * M2)) = ((x : ZMod M1), (x : ZMod M2)) := by
      rw [map_natCast]
      rfl
    simp only [passing, Finset.mem_filter]
    rw [hF, Finset.mem_filter, mem_Ico, hS, Finset.mem_filter, hcrx,
      test_iff_acc r b J x δ1 hb, test_iff_acc r c H x δ2 hc]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨h4, h5, h6, h7⟩
      exact ⟨⟨h5, h4⟩, h6, h7⟩
    · rintro ⟨⟨h5, h4⟩, h6, h7⟩
      exact ⟨h4, h5, h6, h7⟩
  have h4 := abs_count_sub_le F (M1 * M2) S
  rw [hpass]
  have e : (F.card : ℝ) * (ball (fun _ => 0) r b J).card * (ball (fun _ => 0) r c H).card
      / ((M1 * M2 : ℕ) : ℝ) = (F.card : ℝ) * S.card / ((M1 * M2 : ℕ) : ℝ) := by
    rw [hScard]
    push_cast
    ring
  rw [e]
  exact h4

/-- **Two filters, on any interval.** -/
theorem filters_interval (hp : 0 < p) (hb : 0 < b) (hc : 0 < c) (hbc : Nat.Coprime b c)
    [NeZero (b ^ (J ^ 2) * c ^ (H ^ 2))] (hne : (ball θ r p N).Nonempty) (u w : ℕ) (huw : u ≤ w) :
    |((passing θ r p b c N J H δ1 δ2 u w).card : ℝ)
        - ((ball θ r p N).filter (fun x => u ≤ x ∧ x < w)).card
          * (ball (fun _ => 0) r b J).card * (ball (fun _ => 0) r c H).card
          / ((b ^ (J ^ 2) * c ^ (H ^ 2) : ℕ) : ℝ)|
      ≤ (ball θ r p N).card * Dseg θ r p (b ^ (J ^ 2) * c ^ (H ^ 2)) N := by
  refine le_trans (passing_bound θ r p b c N J H δ1 δ2 hb hc hbc u w) ?_
  set d := b ^ (J ^ 2) * c ^ (H ^ 2) with hd
  set A := ball θ r p N with hA
  have hsplit : A.filter (fun x => u ≤ x ∧ x < w)
      = A.filter (fun x => x < w) \ A.filter (fun x => x < u) := by
    ext x
    rw [Finset.mem_sdiff, mem_filter, mem_filter, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, fun h => by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, Nat.le_of_not_lt (fun h => h3 ⟨h1, h⟩), h2⟩
  have hsub : A.filter (fun x => x < u) ⊆ A.filter (fun x => x < w) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 huw⟩
  have h1 : dsc (A.filter (fun x => u ≤ x ∧ x < w)) d
      ≤ dsc (A.filter (fun x => x < w)) d + dsc (A.filter (fun x => x < u)) d := by
    rw [hsplit]
    unfold dsc
    rw [← sum_add_distrib]
    refine sum_le_sum (fun a _ => ?_)
    rw [cv_sdiff hsub]
    exact abs_sub _ _
  have h2 := dsc_le_Dseg (q := d) (θ := θ) (r := r) (p := p) (n := N) hp hne w
  have h3 := dsc_le_Dseg (q := d) (θ := θ) (r := r) (p := p) (n := N) hp hne u
  rw [← hA] at h2 h3
  have e : (A.card : ℝ) * Dseg θ r p d N = Dseg θ r p d N * A.card := mul_comm _ _
  linarith

/-- **Two filters, on a whole period.** -/
theorem filters_period (hp : 0 < p) (hb : 0 < b) (hc : 0 < c) (hbc : Nat.Coprime b c)
    [NeZero (b ^ (J ^ 2) * c ^ (H ^ 2))] (hne : (ball θ r p N).Nonempty) :
    |((passing θ r p b c N J H δ1 δ2 0 (p ^ (N ^ 2))).card : ℝ)
        - (ball θ r p N).card * (ball (fun _ => 0) r b J).card * (ball (fun _ => 0) r c H).card
          / ((b ^ (J ^ 2) * c ^ (H ^ 2) : ℕ) : ℝ)|
      ≤ (ball θ r p N).card * E (ball θ r p N) (b ^ (J ^ 2) * c ^ (H ^ 2)) / 2 := by
  have h := passing_bound θ r p b c N J H δ1 δ2 hb hc hbc 0 (p ^ (N ^ 2))
  have hall : (ball θ r p N).filter (fun x => 0 ≤ x ∧ x < p ^ (N ^ 2)) = ball θ r p N :=
    filter_true_of_mem (fun x hx => ⟨Nat.zero_le _, ball_lt_pow hp hx⟩)
  rw [hall] at h
  refine le_trans h (le_of_eq ?_)
  have hA : (0 : ℝ) < (ball θ r p N).card := by exact_mod_cast hne.card_pos
  rw [E_eq_dsc _ hne]
  congr 1
  field_simp

end

/-! ### Every modulus -/

noncomputable def pr2 (F : Finset ℕ) (q1 q2 : ℕ) (a : ZMod q1) (b : ZMod q2) : ℝ :=
  ((F.filter (fun x : ℕ => (x : ZMod q1) = a ∧ (x : ZMod q2) = b)).card : ℝ) / F.card

lemma ext_eq_sums (θ : ℕ → ℝ) (r : ℝ) (p m : ℕ) (base : Finset ℕ) (i : ℕ) :
    ThreePrimesAllBlocksM54.ext θ r p base m i
      = (base ×ˢ ThreePrimesAllBlocksM54.ext θ r p {0} m i).image (fun ys => ys.1 + ys.2) := by
  induction i with
  | zero =>
    ext x
    simp [ThreePrimesAllBlocksM54.ext]
  | succ i ih =>
    ext x
    simp only [ThreePrimesAllBlocksM54.ext, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨y, t, ⟨hy, ht⟩, rfl⟩
      rw [ih, mem_image] at hy
      obtain ⟨⟨y0, s⟩, hys, rfl⟩ := hy
      rw [mem_product] at hys
      exact ⟨y0, s + Q p (m + i + 1) * t, ⟨hys.1, s, t, ⟨hys.2, ht⟩, rfl⟩, by ring⟩
    · rintro ⟨y0, z, ⟨hy0, s, t, ⟨hs, ht⟩, rfl⟩, rfl⟩
      refine ⟨y0 + s, t, ⟨?_, ht⟩, by ring⟩
      rw [ih, mem_image]
      exact ⟨(y0, s), mem_product.mpr ⟨hy0, hs⟩, rfl⟩

lemma card_pairs_filter (Y S : Finset ℕ) (Qn : ℕ) (_hQ : 0 < Qn) (hY : ∀ y ∈ Y, y < Qn)
    (hS : ∀ s ∈ S, Qn ∣ s) (P : ℕ → Prop) [DecidablePred P] :
    (((Y ×ˢ S).image (fun ys => ys.1 + ys.2)).filter P).card
        = ∑ y ∈ Y, (S.filter (fun s => P (y + s))).card
      ∧ ((Y ×ˢ S).image (fun ys => ys.1 + ys.2)).card = Y.card * S.card := by
  have hinj : Set.InjOn (fun ys : ℕ × ℕ => ys.1 + ys.2) (Y ×ˢ S : Finset (ℕ × ℕ)) := by
    rintro ⟨y, s⟩ h ⟨y', s'⟩ h' heq
    rw [mem_coe, mem_product] at h h'
    simp only at heq
    obtain ⟨w, hw⟩ := hS s h.2
    obtain ⟨w', hw'⟩ := hS s' h'.2
    have h1 : y = y' := by
      have := congrArg (fun n => n % Qn) heq
      simp only [hw, hw', Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt (hY y h.1), Nat.mod_eq_of_lt (hY y' h'.1)] at this
    have h2 : s = s' := by omega
    rw [h1, h2]
  refine ⟨?_, by rw [card_image_of_injOn hinj, card_product]⟩
  rw [filter_image, card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _))),
    card_filter, sum_product]
  exact sum_congr rfl (fun y _ => (card_filter _ _).symm)

lemma pr2_sum_le (F G : Finset ℕ) (q1 q2 : ℕ) [NeZero q1] [NeZero q2] :
    ∑ a : ZMod q1, ∑ b : ZMod q2, |pr2 F q1 q2 a b - pr2 G q1 q2 a b| ≤ dist F G := by
  set U := F ∪ G with hU
  have hrep : ∀ (K : Finset ℕ), K ⊆ U → ∀ (a : ZMod q1) (b : ZMod q2), pr2 K q1 q2 a b
      = ∑ x ∈ U.filter (fun x : ℕ => ((x : ZMod q1), (x : ZMod q2)) = (a, b)), prob K x := by
    intro K hK a b
    unfold pr2 prob
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one_div]
    congr 3
    ext x
    simp only [mem_filter, mem_inter, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨⟨hK hx, h⟩, hx⟩
    · rintro ⟨⟨_, h⟩, hx⟩
      exact ⟨hx, h⟩
  have key : ∀ (a : ZMod q1) (b : ZMod q2), |pr2 F q1 q2 a b - pr2 G q1 q2 a b|
      ≤ ∑ x ∈ U.filter (fun x : ℕ => ((x : ZMod q1), (x : ZMod q2)) = (a, b)),
          |prob F x - prob G x| := by
    intro a b
    rw [hrep F subset_union_left, hrep G subset_union_right, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  refine le_trans (sum_le_sum (fun a _ => sum_le_sum (fun b _ => key a b))) (le_of_eq ?_)
  rw [← Fintype.sum_prod_type']
  exact sum_fiberwise U (fun x : ℕ => ((x : ZMod q1), (x : ZMod q2))) (fun x => |prob F x - prob G x|)

lemma prR_sum_le (F G : Finset ℕ) (q : ℕ) [NeZero q] :
    ∑ a : ZMod q, |prR F q a - prR G q a| ≤ dist F G := by
  set U := F ∪ G with hU
  have key : ∀ a : ZMod q, |prR F q a - prR G q a|
      ≤ ∑ x ∈ U.filter (fun x : ℕ => (x : ZMod q) = a), |prob F x - prob G x| := by
    intro a
    rw [prR_eq_sum F U subset_union_left, prR_eq_sum G U subset_union_right, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  refine le_trans (sum_le_sum (fun a _ => key a)) (le_of_eq ?_)
  exact sum_fiberwise U (fun x : ℕ => (x : ZMod q)) (fun x => |prob F x - prob G x|)

/-- **Every modulus.** -/
theorem every_modulus (θ : ℕ → ℝ) (r : ℝ) (p m N q1 q2 : ℕ) [NeZero q1] [NeZero q2] (hp : 0 < p)
    (hr : r < 1 / 2) (hmN : m ≤ N) (hbase : (ball θ r p m).Nonempty)
    (hT : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ)) (hq1 : q1 ∣ p ^ (m ^ 2)) :
    ∑ a : ZMod q1, ∑ b : ZMod q2,
        |pr2 (ball θ r p N) q1 q2 a b - prR (ball θ r p N) q1 a / q2|
      ≤ 2 * (∑ j ∈ Ioc m N, 4 / (2 * r * (T p j : ℝ) - 2))
        + E (ThreePrimesAllBlocksM54.ext θ r p {0} m (N - m)) q2 := by
  have hmi : m + (N - m) = N := by omega
  obtain ⟨hd, _, hJ⟩ := dist_ball_ext θ r p m hp hr hbase (N - m) (by rwa [hmi])
  rw [hmi] at hd hJ
  set β := ∑ j ∈ Ioc m N, 4 / (2 * r * (T p j : ℝ) - 2) with hβ
  set X := ball θ r p N with hX
  set X' := ThreePrimesAllBlocksM54.ext θ r p (ball θ r p m) m (N - m) with hX'
  set Y := ball θ r p m with hY
  set S := ThreePrimesAllBlocksM54.ext θ r p {0} m (N - m) with hSdef
  have hSne : S.Nonempty := ext_nonempty (singleton_nonempty 0) _ (by rwa [hmi])
  have hYlt : ∀ y ∈ Y, y < Q p (m + 1) := ball_lt hp m
  have hSdvd : ∀ s ∈ S, Q p (m + 1) ∣ s := ext_zero_multiple θ r p m hp (N - m)
  have hX'eq : X' = (Y ×ˢ S).image (fun ys => ys.1 + ys.2) := ext_eq_sums θ r p m Y (N - m)
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hbase.card_pos
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hq2 : (0 : ℝ) < q2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q2)
  have hs1 : ∀ s ∈ S, (s : ZMod q1) = 0 := by
    intro s hs
    rw [ZMod.natCast_eq_zero_iff]
    exact dvd_trans (by rwa [Q_succ]) (hSdvd s hs)
  have hmodel : ∀ (a : ZMod q1) (b : ZMod q2), pr2 X' q1 q2 a b - prR X' q1 a / q2
      = (∑ y ∈ Y.filter (fun y : ℕ => (y : ZMod q1) = a),
          (prR S q2 (b - y) - 1 / q2)) / Y.card := by
    intro a b
    have h1 := card_pairs_filter Y S _ (Q_pos hp) hYlt hSdvd
      (fun x : ℕ => (x : ZMod q1) = a ∧ (x : ZMod q2) = b)
    have h2 := card_pairs_filter Y S _ (Q_pos hp) hYlt hSdvd (fun x : ℕ => (x : ZMod q1) = a)
    have e1 : ∑ y ∈ Y, (S.filter (fun s => ((y + s : ℕ) : ZMod q1) = a
          ∧ ((y + s : ℕ) : ZMod q2) = b)).card
        = ∑ y ∈ Y.filter (fun y : ℕ => (y : ZMod q1) = a),
            (S.filter (fun s : ℕ => (s : ZMod q2) = b - y)).card := by
      rw [sum_filter]
      refine sum_congr rfl (fun y _ => ?_)
      split_ifs with h
      · congr 1
        refine filter_congr (fun s hs => ?_)
        rw [Nat.cast_add, Nat.cast_add, hs1 s hs, add_zero]
        constructor
        · rintro ⟨_, h3⟩
          rw [← h3]
          ring
        · intro h3
          exact ⟨h, by rw [h3]; ring⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro s hs hc
        rw [Nat.cast_add, hs1 s hs, add_zero] at hc
        exact h hc.1
    have e2 : ∑ y ∈ Y, (S.filter (fun s => ((y + s : ℕ) : ZMod q1) = a)).card
        = (Y.filter (fun y : ℕ => (y : ZMod q1) = a)).card * S.card := by
      rw [card_filter, sum_mul]
      refine sum_congr rfl (fun y _ => ?_)
      split_ifs with h
      · rw [one_mul]
        congr 1
        exact filter_true_of_mem (fun s hs => by rw [Nat.cast_add, hs1 s hs, add_zero]; exact h)
      · rw [zero_mul, card_eq_zero, filter_eq_empty_iff]
        intro s hs hc
        rw [Nat.cast_add, hs1 s hs, add_zero] at hc
        exact h hc
    unfold pr2 prR
    rw [hX'eq, h1.1, h2.1, h2.2, e1, e2, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div]
    push_cast
    field_simp
  have hmodel_sum : ∑ a : ZMod q1, ∑ b : ZMod q2, |pr2 X' q1 q2 a b - prR X' q1 a / q2|
      ≤ E S q2 := by
    have h1 : ∀ a : ZMod q1, ∑ b : ZMod q2, |pr2 X' q1 q2 a b - prR X' q1 a / q2|
        ≤ (∑ _y ∈ Y.filter (fun y : ℕ => (y : ZMod q1) = a), E S q2) / Y.card := by
      intro a
      have h2 : ∀ b : ZMod q2, |pr2 X' q1 q2 a b - prR X' q1 a / q2|
          ≤ (∑ y ∈ Y.filter (fun y : ℕ => (y : ZMod q1) = a),
              |prR S q2 (b - y) - 1 / q2|) / Y.card := by
        intro b
        rw [hmodel a b, abs_div, abs_of_pos hYc]
        exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hYc.le
      refine le_trans (sum_le_sum (fun b _ => h2 b)) (le_of_eq ?_)
      rw [← sum_div, sum_comm]
      congr 1
      refine sum_congr rfl (fun y _ => ?_)
      exact Equiv.sum_comp (Equiv.subRight (y : ZMod q2)) (fun b => |prR S q2 b - 1 / q2|)
    refine le_trans (sum_le_sum (fun a _ => h1 a)) (le_of_eq ?_)
    rw [← sum_div, sum_fiberwise Y (fun y : ℕ => (y : ZMod q1)) (fun _ => E S q2), sum_const,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hYc.ne']
  have hA : ∑ a : ZMod q1, ∑ b : ZMod q2, |pr2 X q1 q2 a b - pr2 X' q1 q2 a b| ≤ β :=
    le_trans (pr2_sum_le X X' q1 q2) hd
  have hB : ∑ a : ZMod q1, ∑ _b : ZMod q2, |prR X' q1 a / q2 - prR X q1 a / q2| ≤ β := by
    have h1 : ∀ a : ZMod q1, ∑ _b : ZMod q2, |prR X' q1 a / q2 - prR X q1 a / q2|
        = |prR X q1 a - prR X' q1 a| := by
      intro a
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← sub_div, abs_div, abs_of_pos hq2,
        abs_sub_comm]
      field_simp
    rw [sum_congr rfl (fun a _ => h1 a)]
    exact le_trans (prR_sum_le X X' q1) hd
  have key : ∀ (a : ZMod q1) (b : ZMod q2), |pr2 X q1 q2 a b - prR X q1 a / q2|
      ≤ |pr2 X q1 q2 a b - pr2 X' q1 q2 a b| + |pr2 X' q1 q2 a b - prR X' q1 a / q2|
        + |prR X' q1 a / q2 - prR X q1 a / q2| := by
    intro a b
    have h1 := abs_sub_le (pr2 X q1 q2 a b) (pr2 X' q1 q2 a b) (prR X q1 a / q2)
    have h2 := abs_sub_le (pr2 X' q1 q2 a b) (prR X' q1 a / q2) (prR X q1 a / q2)
    linarith
  refine le_trans (sum_le_sum (fun a _ => sum_le_sum (fun b _ => key a b))) ?_
  simp only [sum_add_distrib]
  linarith

end ThreePrimesSegmentsM56
