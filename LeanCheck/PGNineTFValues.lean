import Mathlib
import LeanCheck.PGEightIterFail

/-!
# PGnine, Proposition `prop:tfvalues`: every translation-finiteness index occurs

For `W ⊆ ℕ` with `0 ∉ W`, `Phi W` consists of the two-point pieces `{4^m, 4^m + w}` with
`m = Nat.pair w k`, `w ∈ W`, `k ∈ ℕ`. Then the recurring gaps of `Phi W` (and of its symmetric
hull) are exactly `±W`, and no three-element set is recurrent in the symmetric hull, so it is
translation-finite. Iterating from `W₀ = {n | 0 < n}` gives, for every `J ≥ 1`, a set `B ⊆ ℤ` such
that `gaps^[j] B` is translation-finite for `j < J` and `gaps^[J] B = ℤ ∖ {0}` is not.
-/

namespace PG
namespace NineTFValues
open PG.EightIterFail

/-- translation-finiteness -/
def TF (S : Set ℤ) : Prop :=
  ∀ X : Set ℤ, X.Infinite → ∃ F : Finset ℤ, ↑F ⊆ X ∧ {t : ℤ | ∀ x ∈ F, x + t ∈ S}.Finite

def Phi (W : Set ℕ) : Set ℕ :=
  {u | ∃ w ∈ W, ∃ k : ℕ, u = 4 ^ (Nat.pair w k) ∨ u = 4 ^ (Nat.pair w k) + w}

def symZ (V : Set ℕ) : Set ℤ := {z | ∃ v ∈ V, z = (v : ℤ) ∨ z = -(v : ℤ)}

def P4 : Set ℕ := Set.range (fun j : ℕ => 4 ^ j)

theorem lt_four_pow (m : ℕ) : m < 4 ^ m := Nat.lt_pow_self (by norm_num)

theorem not_P4 (m w : ℕ) (hw0 : 0 < w) (hwm : w ≤ m) : 4 ^ m + w ∉ P4 := by
  rintro ⟨j, hj⟩
  simp only at hj
  have h1 : 4 ^ m < 4 ^ j := by omega
  have h2 : 4 ^ j < 4 ^ (m + 1) := by
    have := lt_four_pow m
    rw [pow_succ]; omega
  have a1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).1 h1
  have a2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).1 h2
  omega

/-- separation of the pieces -/
theorem sep (W : Set ℕ) (hW : 0 ∉ W) (u v : ℕ) (hu : u ∈ Phi W) (hv : v ∈ Phi W)
    (huv : u < v) :
    (u ∈ P4 ∧ v ∉ P4 ∧ v - u ∈ W) ∨ v ≤ 4 * (v - u) := by
  obtain ⟨w, hwW, k, hu'⟩ := hu
  obtain ⟨w', hwW', k', hv'⟩ := hv
  have hw0 : 0 < w := Nat.pos_of_ne_zero (fun h => hW (h ▸ hwW))
  have hw0' : 0 < w' := Nat.pos_of_ne_zero (fun h => hW (h ▸ hwW'))
  set m := Nat.pair w k with hm
  set m' := Nat.pair w' k' with hm'
  have hwm : w ≤ m := Nat.left_le_pair w k
  have hwm' : w' ≤ m' := Nat.left_le_pair w' k'
  have hlm := lt_four_pow m
  have hlm' := lt_four_pow m'
  rcases lt_trichotomy m m' with h | h | h
  · right
    have hp : 4 * 4 ^ m ≤ 4 ^ m' := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 4) (Nat.succ_le_of_lt h)
      rw [pow_succ] at this; omega
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> omega
  · have hww : w = w' := by
      have := congrArg Nat.unpair h
      simp only [hm, hm', Nat.unpair_pair] at this
      exact (Prod.mk.inj this).1
    subst hww
    rw [← h] at hv'
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · omega
    · left
      refine ⟨⟨m, rfl⟩, not_P4 m w hw0 hwm, ?_⟩
      simpa using hwW
    · omega
    · omega
  · exfalso
    have hp : 4 * 4 ^ m' ≤ 4 ^ m := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 4) (Nat.succ_le_of_lt h)
      rw [pow_succ] at this; omega
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> omega

theorem zero_not_mem_phi (W : Set ℕ) : 0 ∉ Phi W := by
  rintro ⟨w, -, k, h | h⟩ <;> have := Nat.one_le_pow (Nat.pair w k) 4 (by norm_num) <;> omega

/-- integer form of the separation -/
theorem sepZ (W : Set ℕ) (hW : 0 ∉ W) (z z' : ℤ) (hz : z ∈ symZ (Phi W))
    (hz' : z' ∈ symZ (Phi W)) (hzz : z < z') :
    (0 < z ∧ z.toNat ∈ P4 ∧ z'.toNat ∉ P4 ∧ (z' - z).toNat ∈ W) ∨
    (z' < 0 ∧ (-z').toNat ∈ P4 ∧ (-z).toNat ∉ P4 ∧ (z' - z).toNat ∈ W) ∨
    |z| ≤ 5 * (z' - z) := by
  obtain ⟨u, hu, hzu⟩ := hz
  obtain ⟨v, hv, hzv⟩ := hz'
  have hu0 : u ≠ 0 := fun h => zero_not_mem_phi W (h ▸ hu)
  have hv0 : v ≠ 0 := fun h => zero_not_mem_phi W (h ▸ hv)
  rcases hzu with rfl | rfl <;> rcases hzv with rfl | rfl
  · -- both positive
    have huv : u < v := by exact_mod_cast hzz
    rcases sep W hW u v hu hv huv with ⟨h1, h2, h3⟩ | h
    · left
      refine ⟨by omega, by simpa using h1, by simpa using h2, ?_⟩
      have : ((v : ℤ) - u).toNat = v - u := by omega
      rw [this]; exact h3
    · right; right
      rw [abs_of_nonneg (by positivity)]
      have : (v : ℤ) ≤ 4 * ((v : ℤ) - u) := by
        omega
      linarith
  · -- z positive, z' negative: impossible
    omega
  · -- z negative, z' positive
    right; right
    rw [abs_of_nonpos (by omega)]
    omega
  · -- both negative
    have huv : v < u := by omega
    rcases sep W hW v u hv hu huv with ⟨h1, h2, h3⟩ | h
    · right; left
      refine ⟨by omega, by simpa using h1, by simpa using h2, ?_⟩
      have : (-(v : ℤ) - -(u : ℤ)).toNat = u - v := by omega
      rw [this]; exact h3
    · right; right
      rw [abs_of_nonpos (by omega)]
      have : (u : ℤ) ≤ 4 * ((u : ℤ) - v) := by
        omega
      linarith

theorem gaps_mono {S S' : Set ℤ} (h : S ⊆ S') : gaps S ⊆ gaps S' := by
  rintro d ⟨hd, hinf⟩
  exact ⟨hd, hinf.mono (fun t ht => ⟨h ht.1, h ht.2⟩)⟩

/-- an infinite set of integers has elements of arbitrarily large absolute value -/
theorem exists_abs_gt (A : Set ℤ) (hA : A.Infinite) (N : ℤ) : ∃ t ∈ A, N < |t| := by
  by_contra h
  push Not at h
  apply hA
  refine (Set.finite_Icc (-N) N).subset ?_
  intro t ht
  have := h t ht
  rw [abs_le] at this
  exact ⟨this.1, this.2⟩

theorem gaps_symZ_phi_subset (W : Set ℕ) (hW : 0 ∉ W) : gaps (symZ (Phi W)) ⊆ symZ W := by
  rintro d ⟨hd, hinf⟩
  obtain ⟨t, ⟨ht, htd⟩, hbig⟩ := exists_abs_gt _ hinf (6 * |d|)
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · -- d < 0 : apply sepZ to (t + d, t)
    rcases sepZ W hW (t + d) t htd ht (by linarith) with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | h
    · refine ⟨(-d).toNat, by simpa using h, Or.inr ?_⟩; omega
    · refine ⟨(-d).toNat, by simpa using h, Or.inr ?_⟩; omega
    · exfalso
      have := abs_nonneg d
      have h1 : |t| ≤ |t + d| + |d| := by
        have := abs_sub (t + d) d; simpa using this
      rw [abs_of_neg hneg] at hbig h1
      have : t - (t + d) = -d := by ring
      rw [this] at h
      linarith
  · rcases sepZ W hW t (t + d) ht htd (by linarith) with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | h
    · refine ⟨d.toNat, by simpa using h, Or.inl ?_⟩; omega
    · refine ⟨d.toNat, by simpa using h, Or.inl ?_⟩; omega
    · exfalso
      have := abs_nonneg d
      have : t + d - t = d := by ring
      rw [this, ← abs_of_pos hpos] at h
      linarith

def PhiZ (W : Set ℕ) : Set ℤ := (fun n : ℕ => (n : ℤ)) '' Phi W

theorem phiZ_subset (W : Set ℕ) : PhiZ W ⊆ symZ (Phi W) := by
  rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, Or.inl rfl⟩

theorem symZ_subset_gaps_phiZ (W : Set ℕ) (hW : 0 ∉ W) : symZ W ⊆ gaps (PhiZ W) := by
  rintro d ⟨w, hw, hd⟩
  have hw0 : 0 < w := Nat.pos_of_ne_zero (fun h => hW (h ▸ hw))
  have hinj : Function.Injective (fun k : ℕ => ((4 ^ (Nat.pair w k) : ℕ) : ℤ)) := by
    intro k k' h
    simp only [Nat.cast_inj] at h
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 4) h
    have h2 := congrArg Nat.unpair this
    simp only [Nat.unpair_pair] at h2
    exact (Prod.mk.inj h2).2
  rcases hd with rfl | rfl
  · refine ⟨by exact_mod_cast hw0.ne', ?_⟩
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨_, ⟨w, hw, k, Or.inl rfl⟩, rfl⟩, ⟨_, ⟨w, hw, k, Or.inr rfl⟩, by push_cast; ring⟩⟩
  · refine ⟨by simp; omega, ?_⟩
    have hinj' : Function.Injective
        (fun k : ℕ => ((4 ^ (Nat.pair w k) : ℕ) : ℤ) + w) := by
      intro k k' h; exact hinj (by simpa using h)
    refine (Set.infinite_range_of_injective hinj').mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨_, ⟨w, hw, k, Or.inr rfl⟩, by push_cast; ring⟩, ⟨_, ⟨w, hw, k, Or.inl rfl⟩, by ring⟩⟩

theorem gaps_phiZ (W : Set ℕ) (hW : 0 ∉ W) : gaps (PhiZ W) = symZ W :=
  Set.Subset.antisymm ((gaps_mono (phiZ_subset W)).trans (gaps_symZ_phi_subset W hW))
    (symZ_subset_gaps_phiZ W hW)

theorem gaps_symZ_phi (W : Set ℕ) (hW : 0 ∉ W) : gaps (symZ (Phi W)) = symZ W :=
  Set.Subset.antisymm (gaps_symZ_phi_subset W hW)
    ((symZ_subset_gaps_phiZ W hW).trans (gaps_mono (phiZ_subset W)))

/-- no three-element set is recurrent in the symmetric hull -/
theorem three_not_recurrent (W : Set ℕ) (hW : 0 ∉ W) (a b c : ℤ) (hab : a < b) (hbc : b < c) :
    {t : ℤ | a + t ∈ symZ (Phi W) ∧ b + t ∈ symZ (Phi W) ∧ c + t ∈ symZ (Phi W)}.Finite := by
  by_contra hinf
  obtain ⟨t, ⟨ha, hb, hc⟩, hbig⟩ :=
    exists_abs_gt _ hinf (6 * (c - a) + |a| + |b| + |c|)
  have e1 : b + t - (a + t) = b - a := by ring
  have e2 : c + t - (b + t) = c - b := by ring
  have hat : |t| ≤ |a + t| + |a| := by
    have := abs_sub (a + t) a; simpa using this
  have hbt : |t| ≤ |b + t| + |b| := by
    have := abs_sub (b + t) b; simpa using this
  have := abs_nonneg a
  have := abs_nonneg b
  have := abs_nonneg c
  rcases sepZ W hW (a + t) (b + t) ha hb (by linarith) with
    ⟨p1, y1, n1, -⟩ | ⟨p1, y1, n1, -⟩ | h1 <;>
  rcases sepZ W hW (b + t) (c + t) hb hc (by linarith) with
    ⟨p2, y2, n2, -⟩ | ⟨p2, y2, n2, -⟩ | h2
  · exact n1 y2
  · omega
  · rw [e2] at h2; linarith
  · omega
  · exact n2 y1
  · rw [e2] at h2; linarith
  · rw [e1] at h1; linarith
  · rw [e1] at h1; linarith
  · rw [e1] at h1; linarith

theorem tf_symZ_phi (W : Set ℕ) (hW : 0 ∉ W) : TF (symZ (Phi W)) := by
  intro X hX
  obtain ⟨F, hFX, hF3⟩ := hX.exists_subset_card_eq 3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hF3
  refine ⟨{x, y, z}, hFX, ?_⟩
  -- sort the three points
  have key : ∀ a b c : ℤ, a < b → b < c →
      {t : ℤ | ∀ s ∈ ({x, y, z} : Finset ℤ), s + t ∈ symZ (Phi W)} ⊆
        {t : ℤ | a + t ∈ symZ (Phi W) ∧ b + t ∈ symZ (Phi W) ∧ c + t ∈ symZ (Phi W)} →
      {t : ℤ | ∀ s ∈ ({x, y, z} : Finset ℤ), s + t ∈ symZ (Phi W)}.Finite :=
    fun a b c hab hbc hsub => (three_not_recurrent W hW a b c hab hbc).subset hsub
  have mem : ∀ t, (∀ s ∈ ({x, y, z} : Finset ℤ), s + t ∈ symZ (Phi W)) →
      x + t ∈ symZ (Phi W) ∧ y + t ∈ symZ (Phi W) ∧ z + t ∈ symZ (Phi W) :=
    fun t h => ⟨h x (by simp), h y (by simp), h z (by simp)⟩
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact key x y z h1 h3 (fun t ht => let m := mem t ht; ⟨m.1, m.2.1, m.2.2⟩)
  · exact key x z y h2 h3 (fun t ht => let m := mem t ht; ⟨m.1, m.2.2, m.2.1⟩)
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact key z x y h2 h1 (fun t ht => let m := mem t ht; ⟨m.2.2, m.1, m.2.1⟩)
  · exact key y x z h1 h2 (fun t ht => let m := mem t ht; ⟨m.2.1, m.1, m.2.2⟩)
  · exact absurd (h3.trans h1) (not_lt.2 h2.le)
  · exact key y z x h3 h2 (fun t ht => let m := mem t ht; ⟨m.2.1, m.2.2, m.1⟩)
  · exact key z y x h3 h1 (fun t ht => let m := mem t ht; ⟨m.2.2, m.2.1, m.1⟩)

theorem tf_mono {S S' : Set ℤ} (h : S ⊆ S') (hS' : TF S') : TF S := by
  intro X hX
  obtain ⟨F, hF, hfin⟩ := hS' X hX
  exact ⟨F, hF, hfin.subset (fun t ht x hx => h (ht x hx))⟩

def W0 : Set ℕ := {n | 0 < n}

theorem symZ_W0 : symZ W0 = {z : ℤ | z ≠ 0} := by
  ext z
  simp only [symZ, W0, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl | rfl⟩ <;> omega
  · intro hz
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨(-z).toNat, by omega, Or.inr (by omega)⟩
    · exact ⟨z.toNat, by omega, Or.inl (by omega)⟩

theorem not_tf_ne_zero : ¬ TF {z : ℤ | z ≠ 0} := by
  intro h
  obtain ⟨F, -, hfin⟩ := h Set.univ Set.infinite_univ
  apply Set.Ioi_infinite (∑ x ∈ F, |x|)
  refine hfin.subset ?_
  intro t ht x hx
  have h1 := Finset.single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) hx
  have h2 := neg_abs_le x
  simp only [Set.mem_Ioi] at ht
  simp only [Set.mem_ofPred_eq]
  linarith

def W (n : ℕ) : Set ℕ := Nat.rec W0 (fun _ V => Phi V) n

theorem W_zero_not_mem (n : ℕ) : 0 ∉ W n := by
  cases n with
  | zero => simp [W, W0]
  | succ n => exact zero_not_mem_phi _

/-- the iterates of the level-`J` set -/
theorem gaps_iter (J : ℕ) (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) :
    gaps^[j] (PhiZ (W (J - 1))) = symZ (W (J - j)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp only [Function.iterate_one]
    rw [gaps_phiZ _ (W_zero_not_mem _)]
  | succ j hj ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have : J - j = (J - (j + 1)) + 1 := by omega
    rw [this]
    exact gaps_symZ_phi _ (W_zero_not_mem _)

/-- every finite value `J ≥ 1` of the translation-finiteness index occurs -/
theorem tf_index_values (J : ℕ) (hJ : 1 ≤ J) :
    ∃ B : Set ℤ, (∀ j < J, TF (gaps^[j] B)) ∧ ¬ TF (gaps^[J] B) := by
  refine ⟨PhiZ (W (J - 1)), ?_, ?_⟩
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact tf_mono (phiZ_subset _) (tf_symZ_phi _ (W_zero_not_mem _))
    · rw [gaps_iter J j hj0 hj.le]
      have : J - j = (J - j - 1) + 1 := by omega
      rw [this]
      exact tf_symZ_phi _ (W_zero_not_mem _)
  · rw [gaps_iter J J hJ le_rfl, Nat.sub_self]
    show ¬ TF (symZ W0)
    rw [symZ_W0]; exact not_tf_ne_zero

/-- the value `0`: `ℤ` itself is not translation-finite -/
theorem tf_index_zero : ¬ TF (Set.univ : Set ℤ) :=
  fun h => not_tf_ne_zero (tf_mono (Set.subset_univ _) h)

/-- the value `∞`: every iterate of the empty set is empty, hence translation-finite -/
theorem tf_index_infty (j : ℕ) : TF (gaps^[j] (∅ : Set ℤ)) := by
  have he : ∀ j, gaps^[j] (∅ : Set ℤ) = ∅ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      ext d
      simp [gaps]
  rw [he j]
  intro X hX
  obtain ⟨x, hx⟩ := hX.nonempty
  exact ⟨{x}, by simpa using hx, by simp⟩

end NineTFValues
end PG
