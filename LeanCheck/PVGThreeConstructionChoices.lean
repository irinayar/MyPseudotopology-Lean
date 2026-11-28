import LeanCheck.PVGThreeConstruction

/-!
# PVGthree Theorem 4.19: existence of admissible construction choices

The arbitrary-choice theorem is nonvacuous. Every admissible modulus system has
a canonical enumeration of all retained pairs and suitable square heights.
-/

open Filter Topology Set

namespace PVG
namespace Three
open Two Q95 Lac
namespace Construction
namespace Canonical

variable [S0 : Md]

def PairOK (t : ℕ × ℕ) : Prop :=
  1 ≤ t.1 ∧ r t.1 < t.2 ∧ t.2 % Md.nu t.1 ≠ t.1 % Md.nu t.1

def rawD (i n : ℕ) : ℕ := n ^ 2 - Mx i

def code (t : ℕ × ℕ) : ℕ := rawD t.1 t.2 ^ 2 + t.1

omit S0 in
lemma rawD_add {i n : ℕ} (hn : r i < n) :
    rawD i n + Mx i = n ^ 2 := by
  have h := D_ge hn
  unfold rawD
  omega

omit S0 in
lemma rawD_ge_root {i n : ℕ} (hn : r i < n) : n ≤ rawD i n := by
  have hmul : Mx i ≤ (n - 1) * n := by
    unfold Mx
    exact Nat.mul_le_mul (by omega) (by omega)
  have he : (n - 1) * n + n = n ^ 2 := by
    rw [sq, ← Nat.succ_mul]
    congr 1
    omega
  have h := rawD_add hn
  omega

lemma code_sqrt {t : ℕ × ℕ} (ht : PairOK t) : Nat.sqrt (code t) = rawD t.1 t.2 := by
  have hd := rawD_ge_root ht.2.1
  have hr := r_gt t.1
  have hn := ht.2.1
  unfold code
  exact Nat.sqrt_add_eq' _ (by omega)

lemma root_sqrt {t : ℕ × ℕ} (ht : PairOK t) :
    Nat.sqrt (rawD t.1 t.2 + Mx t.1) = t.2 := by
  rw [rawD_add ht.2.1]
  exact Nat.sqrt_eq' _

lemma code_injective {a b : ℕ × ℕ} (ha : PairOK a) (hb : PairOK b)
    (he : code a = code b) : a = b := by
  have hD : rawD a.1 a.2 = rawD b.1 b.2 := by
    simpa only [code_sqrt ha, code_sqrt hb] using congrArg Nat.sqrt he
  have hi : a.1 = b.1 := by
    unfold code at he
    rw [hD] at he
    omega
  have hn : a.2 = b.2 := by
    calc a.2 = Nat.sqrt (rawD a.1 a.2 + Mx a.1) := (root_sqrt ha).symm
      _ = Nat.sqrt (rawD b.1 b.2 + Mx b.1) := by rw [hD, hi]
      _ = b.2 := root_sqrt hb
  exact Prod.ext hi hn

def codes : Set ℕ := {c | ∃ t : ℕ × ℕ, PairOK t ∧ c = code t}

lemma codes_infinite : codes.Infinite := by
  classical
  refine Set.infinite_of_forall_exists_gt fun c => ?_
  let z : ℕ := 0
  have hzlt : z < Md.nu 1 := by have := Md.two 1; dsimp [z]; omega
  have hzne : z ≠ 1 % Md.nu 1 := by
    have hnu := Md.two 1
    rw [Nat.mod_eq_of_lt (by omega : 1 < Md.nu 1)]
    exact Nat.zero_ne_one
  let n := Md.nu 1 * (r 1 + Mx 1 + c + 2) + z
  have hbig : r 1 + Mx 1 + c + 2 ≤ n := by
    have hnu := Md.two 1
    have hh : r 1 + Mx 1 + c + 2 ≤ Md.nu 1 * (r 1 + Mx 1 + c + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp [n]
    omega
  have hn : r 1 < n := by omega
  have hnmod : n % Md.nu 1 = z := by
    dsimp [n]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hzlt]
  have ht : PairOK (1, n) := ⟨by norm_num, hn, by simpa only [hnmod] using hzne⟩
  refine ⟨code (1, n), ⟨(1, n), ht, rfl⟩, ?_⟩
  have hD := rawD_ge_root hn
  have hpow : rawD 1 n ≤ rawD 1 n ^ 2 := Nat.le_self_pow two_ne_zero _
  unfold code
  dsimp
  omega

noncomputable def enumeration (k : ℕ) : ℕ := Nat.nth (· ∈ codes) k

lemma enumeration_mono : StrictMono enumeration := Nat.nth_strictMono codes_infinite

lemma enumeration_mem (k : ℕ) : enumeration k ∈ codes := Nat.nth_mem_of_infinite codes_infinite k

lemma enumeration_surj {c : ℕ} (hc : c ∈ codes) : ∃ k, enumeration k = c := by
  classical
  exact ⟨Nat.count (· ∈ codes) c, Nat.nth_count hc⟩

noncomputable def selected (k : ℕ) : ℕ × ℕ := Classical.choose (enumeration_mem k)

lemma selected_spec (k : ℕ) : PairOK (selected k) ∧ enumeration k = code (selected k) :=
  Classical.choose_spec (enumeration_mem k)

lemma selected_injective : Function.Injective selected := by
  intro a b he
  apply enumeration_mono.injective
  rw [(selected_spec a).2, (selected_spec b).2, he]

lemma selected_surj (t : ℕ × ℕ) (ht : PairOK t) : ∃ k, selected k = t := by
  obtain ⟨k, hk⟩ := enumeration_surj (show code t ∈ codes from ⟨t, ht, rfl⟩)
  exact ⟨k, code_injective (selected_spec k).1 ht ((selected_spec k).2.symm.trans hk)⟩

lemma D_mono : Monotone (fun k => rawD (selected k).1 (selected k).2) := by
  intro a b hab
  change rawD (selected a).1 (selected a).2 ≤ rawD (selected b).1 (selected b).2
  have hd : ∀ k, Nat.sqrt (enumeration k) = rawD (selected k).1 (selected k).2 := by
    intro k
    rw [(selected_spec k).2]
    exact code_sqrt (selected_spec k).1
  rw [← hd a, ← hd b]
  exact Nat.sqrt_le_sqrt (enumeration_mono.monotone hab)

noncomputable def height : ℕ → ℕ
  | 0 => 8 * rawD (selected 0).1 (selected 0).2 + 17
  | k + 1 => 2 * height k + 8 * rawD (selected (k + 1)).1 (selected (k + 1)).2 + 2 ^ (k + 2) + 16

lemma height_large (k : ℕ) :
    8 * rawD (selected k).1 (selected k).2 + 2 ^ (k + 1) + 15 ≤ height k := by
  cases k with
  | zero => simp only [height]; omega
  | succ k =>
    change 8 * rawD (selected (k + 1)).1 (selected (k + 1)).2 + 2 ^ (k + 2) + 15 ≤
      2 * height k + 8 * rawD (selected (k + 1)).1 (selected (k + 1)).2 + 2 ^ (k + 2) + 16
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.le_add_left _ _) _) (by decide)

lemma height_step (k : ℕ) : 2 * height k + 16 ≤ height (k + 1) := by
  rw [height]
  exact Nat.add_le_add_right
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) 16

end Canonical

variable [S0 : Md]

/-- Admissible choices exist for every modulus system in the literal one-based construction. -/
@[instance_reducible] noncomputable def canonicalChoices : Choices where
  ix k := (Canonical.selected k).1
  root k := (Canonical.selected k).2
  height := Canonical.height
  positive k := (Canonical.selected_spec k).1.1
  above k := (Canonical.selected_spec k).1.2.1
  kept k := (Canonical.selected_spec k).1.2.2
  injective := Canonical.selected_injective
  surjective i n hi hn hk := by
    obtain ⟨k, he⟩ := Canonical.selected_surj (i, n) ⟨hi, hn, hk⟩
    exact ⟨k, congrArg Prod.fst he, congrArg Prod.snd he⟩
  ordered := Canonical.D_mono
  large := Canonical.height_large
  step := Canonical.height_step

/-- The arbitrary-choice hypotheses are inhabited for every permitted modulus sequence. -/
theorem choices_nonempty : Nonempty Choices := ⟨canonicalChoices⟩

/-- A concrete admissible construction exists for every modulus sequence. -/
theorem exists_arbitrary_choice_construction :
    ∃ L' : ℕ → ℕ, StrictMono L' ∧ dimH {a | InA (dyseq L') sT a} = 1 ∧
      (∀ N : ℕ, (∀ i, Md.nu i = N) → Rig (dyseq L')) ∧
      ((∀ i, 2 ≤ i → Md.nu i = 2 ^ Nat.log 2 i) → ¬ Rig (dyseq L')) := by
  letI := canonicalChoices
  exact ⟨L, threshold_for_arbitrary_choices⟩

end Construction
end Three
end PVG
