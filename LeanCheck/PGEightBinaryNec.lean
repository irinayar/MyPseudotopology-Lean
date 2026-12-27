import LeanCheck.PGEightBinarySuff

/-!
# PGeight, Theorem `thm:binarysupport`: the necessity part

For `S ⊆ {1,2,3,...}` nonempty and `E_S = {x ∈ ⊕ ℤ/2 : |supp x| ∈ S}`: if test (II) holds,
then `S` contains every positive even integer and `S ∩ {1,3,5,...}` is one of `∅`,
`{3,5,7,...}`, `{1,3,5,...}` (`binary_necessity`). With `testII_binary_suff` this gives
`testII_binary_iff`, the test (II) part of Theorem `thm:binarysupport` in full.

`binary_construction` is the construction of the proof: for `k ≤ a`, `k ≤ b`, the vectors
`x i = A₀ ∪ {α i}`, `y j = B₀ ∪ {β j}` with `|A₀| = a`, `|B₀| = b`, `|A₀ ∩ B₀| = k` have weights
`a + 1`, `b + 1`, and every `x i + y j` has weight `a + b + 2 - 2k`.
-/

set_option autoImplicit false

namespace PG
namespace EightBinary

open PG.EightHoles PG.EightGraph

/-- The vector with support `s`. -/
noncomputable def vec (s : Finset ℕ) : V := ∑ c ∈ s, e c

theorem vec_apply (s : Finset ℕ) (c : ℕ) : vec s c = if c ∈ s then 1 else 0 := by
  classical
  simp [vec, Finsupp.finset_sum_apply, e_apply]

theorem support_vec (s : Finset ℕ) : (vec s).support = s := by
  classical
  ext c
  rw [Finsupp.mem_support_iff, vec_apply]
  by_cases h : c ∈ s <;> simp [h]

/-- The construction in the necessity proof of Theorem `thm:binarysupport`. -/
theorem binary_construction (S : Set ℕ) (a b k : ℕ) (hka : k ≤ a) (hkb : k ≤ b)
    (ha : a + 1 ∈ S) (hb : b + 1 ∈ S) (hd : a + b + 2 - 2 * k ∉ S) :
    ¬ TestII {x : V | x.support.card ∈ S} := by
  classical
  intro hII
  apply hII
  set N := a + b + 1 with hN
  let A0 : Finset ℕ := Finset.range a
  let B0 : Finset ℕ := Finset.Ico (a - k) (a - k + b)
  have hA : ∀ i, N + 2 * i ∉ A0 := fun i h => by
    simp only [A0, Finset.mem_range] at h; omega
  have hB : ∀ j, N + 2 * j + 1 ∉ B0 := fun j h => by
    simp only [B0, Finset.mem_Ico] at h; omega
  have hcardA : ∀ i, (insert (N + 2 * i) A0).card = a + 1 := fun i => by
    rw [Finset.card_insert_of_notMem (hA i), Finset.card_range]
  have hcardB : ∀ j, (insert (N + 2 * j + 1) B0).card = b + 1 := fun j => by
    rw [Finset.card_insert_of_notMem (hB j), Nat.card_Ico]; omega
  have hinter : ∀ i j, (insert (N + 2 * i) A0 ∩ insert (N + 2 * j + 1) B0).card = k := by
    intro i j
    have : insert (N + 2 * i) A0 ∩ insert (N + 2 * j + 1) B0 = Finset.Ico (a - k) a := by
      ext c
      simp only [A0, B0, Finset.mem_inter, Finset.mem_insert, Finset.mem_range,
        Finset.mem_Ico]
      omega
    rw [this, Nat.card_Ico]; omega
  refine ⟨fun i => vec (insert (N + 2 * i) A0), fun j => vec (insert (N + 2 * j + 1) B0),
    ?_, ?_, fun i => ?_, fun j => ?_, fun i j _ hin => ?_⟩
  · intro i i' h
    have h1 := congrArg Finsupp.support h
    simp only [support_vec] at h1
    have h2 : N + 2 * i ∈ insert (N + 2 * i') A0 := h1 ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp h2 with h3 | h3
    · omega
    · exact absurd h3 (hA i)
  · intro j j' h
    have h1 := congrArg Finsupp.support h
    simp only [support_vec] at h1
    have h2 : N + 2 * j + 1 ∈ insert (N + 2 * j' + 1) B0 := h1 ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp h2 with h3 | h3
    · omega
    · exact absurd h3 (hB j)
  · show (vec _).support.card ∈ S
    rw [support_vec, hcardA]; exact ha
  · show (vec _).support.card ∈ S
    rw [support_vec, hcardB]; exact hb
  · have hc := card_support_add (vec (insert (N + 2 * i) A0)) (vec (insert (N + 2 * j + 1) B0))
    rw [support_vec, support_vec, hinter, hcardA, hcardB] at hc
    rcases Set.mem_insert_iff.mp hin with h0 | hE
    · rw [h0, Finsupp.support_zero, Finset.card_empty] at hc
      omega
    · have hE' : (vec (insert (N + 2 * i) A0) + vec (insert (N + 2 * j + 1) B0)).support.card
          ∈ S := hE
      apply hd
      have : a + b + 2 - 2 * k =
          (vec (insert (N + 2 * i) A0) + vec (insert (N + 2 * j + 1) B0)).support.card := by
        omega
      rw [this]; exact hE'

/-- Theorem `thm:binarysupport`, necessity part. -/
theorem binary_necessity (S : Set ℕ) (hS0 : 0 ∉ S) (hne : S.Nonempty)
    (hII : TestII {x : V | x.support.card ∈ S}) :
    (∀ n, 0 < n → Even n → n ∈ S) ∧
      ((∀ n, Odd n → n ∉ S) ∨ (∀ n, Odd n → (n ∈ S ↔ 3 ≤ n)) ∨ (∀ n, Odd n → n ∈ S)) := by
  have C := fun a b k hka hkb ha hb => not_not.mp (mt (binary_construction S a b k hka hkb ha hb)
    (not_not.mpr hII))
  -- (i) every positive even number lies in `S`
  have hev2 : ∀ m, 1 ≤ m → 2 * m ∈ S := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        obtain ⟨s, hs⟩ := hne
        have hs1 : 1 ≤ s := by
          rcases Nat.eq_zero_or_pos s with h | h
          · exact absurd (h ▸ hs) hS0
          · exact h
        have := C (s - 1) (s - 1) (s - 1) le_rfl le_rfl (by rwa [Nat.sub_add_cancel hs1])
          (by rwa [Nat.sub_add_cancel hs1])
        convert this using 1
        omega
      · have ih' := ih hpos
        have := C (2 * m - 1) (2 * m - 1) (m - 1) (by omega) (by omega)
          (by rwa [show 2 * m - 1 + 1 = 2 * m by omega]) (by rwa [show 2 * m - 1 + 1 = 2 * m by omega])
        convert this using 1
        omega
  have hev : ∀ n, 0 < n → Even n → n ∈ S := by
    rintro n hn ⟨r, hr⟩
    have := hev2 r (by omega)
    rwa [show 2 * r = n by omega] at this
  refine ⟨hev, ?_⟩
  -- (ii) one odd element forces all odd `w ≥ 3`
  have hodd : ∀ o w, Odd o → o ∈ S → Odd w → 3 ≤ w → w ∈ S := by
    rintro o w ⟨p, hp⟩ ho ⟨q, hq⟩ hw
    by_contra hwS
    rcases Nat.lt_trichotomy o 1 with h | h | h
    · omega
    · -- `t = w - 1`, `a = 0`, `b = w - 2`, `k = 0`
      have := C 0 (w - 2) 0 le_rfl (Nat.zero_le _) (by rw [zero_add, ← h]; exact ho)
        (hev _ (by omega) ⟨q, by omega⟩)
      exact hwS (by convert this using 1; omega)
    · rcases Nat.lt_or_ge o w with how | how
      · -- `t = w - o`, `a = o - 1`, `b = w - o - 1`, `k = 0`
        have := C (o - 1) (w - o - 1) 0 (Nat.zero_le _) (Nat.zero_le _)
          (by rwa [Nat.sub_add_cancel (by omega)]) (hev _ (by omega) ⟨q - p, by omega⟩)
        exact hwS (by convert this using 1; omega)
      · -- `t = o - w + 2`, `a = o - 1`, `b = o - w + 1`, `k = o - w + 1`
        have hne' : o ≠ w := fun h' => hwS (h' ▸ ho)
        have := C (o - 1) (o - w + 1) (o - w + 1) (by omega) le_rfl
          (by rwa [Nat.sub_add_cancel (by omega)]) (hev _ (by omega) ⟨p - q + 1, by omega⟩)
        exact hwS (by convert this using 1; omega)
  by_cases hex : ∃ o, Odd o ∧ o ∈ S
  · obtain ⟨o, hoo, hoS⟩ := hex
    right
    by_cases h1 : 1 ∈ S
    · right
      intro n hn
      rcases Nat.lt_or_ge n 3 with h | h
      · obtain ⟨r, hr⟩ := hn
        rwa [show n = 1 by omega]
      · exact hodd o n hoo hoS hn h
    · left
      intro n hn
      constructor
      · intro hnS
        obtain ⟨r, hr⟩ := hn
        rcases Nat.lt_or_ge n 3 with h | h
        · exact absurd (show n = 1 by omega ▸ hnS) h1
        · exact h
      · exact hodd o n hoo hoS hn
  · left
    intro n hn hnS
    exact hex ⟨n, hn, hnS⟩

/-- Theorem `thm:binarysupport`, test (II) part. -/
theorem testII_binary_iff (S : Set ℕ) (hS0 : 0 ∉ S) (hne : S.Nonempty) :
    TestII {x : V | x.support.card ∈ S} ↔
      (∀ n, 0 < n → Even n → n ∈ S) ∧
        ((∀ n, Odd n → n ∉ S) ∨ (∀ n, Odd n → (n ∈ S ↔ 3 ≤ n)) ∨ (∀ n, Odd n → n ∈ S)) :=
  ⟨binary_necessity S hS0 hne, fun h => testII_binary_suff S hS0 h.1 h.2⟩

end EightBinary
end PG
