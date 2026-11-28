import LeanCheck.PVGThreeLevelExample

/-!
# PVGthree Theorem 4.22: no fixed number of classes

The analytic construction is independent of the chosen block layout. The exact
combinatorial property needed here is `HasFarBlocks`, supplied by every layout
described in the article.
-/

open Filter Topology Set

namespace PVG
namespace Three
open Two Q95 Lac
namespace LevelExample

variable [S0 : Md]

/-- Arbitrarily distant blocks of each size, with every omitted residue represented. -/
def HasFarBlocks : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ i0 : ℕ, ∃ f : Fin N → ℕ,
    ∀ j, i0 ≤ f j ∧ Md.nu (f j) = N ∧ Md.omitted (f j) = j.val

/-- The exact finite-class hypothesis used in the earlier rigidity criterion. -/
def ClassesCondition (L : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ p1 : ℕ, ∃ col : ℕ → Fin c, ∀ P : Finset ℕ,
    (∀ p ∈ P, p1 ≤ p) → (∀ p ∈ P, Out L h p) →
    (∀ p ∈ P, ∀ q ∈ P, col p = col q) → Fine L h P

variable [C0 : Choices]

/-- The entire strip immediately below `M_i` lies between the constructed windows. -/
lemma out_Mx_sub (i N : ℕ) (hN : N ≤ r i) : Out L N (Mx i - N) := by
  intro k hlo hhi
  have hr1 : 1 ≤ r i := by have := r_gt i; omega
  have hMx : r i ≤ Mx i := by
    unfold Mx
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hsub : Mx i - N + N = Mx i := Nat.sub_add_cancel (hN.trans hMx)
  have hL : L k ≤ Mx i := by omega
  have hla := L_add k
  have hD := D_lt_m k
  have hmr : m k ≤ r i := by
    by_contra hc
    have hgt : r i < m k := by omega
    have hmul : Mx i ≤ (m k - 1) * m k := by
      unfold Mx
      exact Nat.mul_le_mul (by omega) (by omega)
    have he : (m k - 1) * m k + m k = m k ^ 2 := by
      rw [sq, ← Nat.succ_mul]
      congr 1
      omega
    omega
  have hsq : m k ^ 2 ≤ r i ^ 2 := Nat.pow_le_pow_left hmr 2
  have hMx' : Mx i = r i ^ 2 + r i := by unfold Mx; ring
  omega

/-- A retained pair prevents its block position from being served at the block width. -/
lemma shifted_window_of_kept (i n N : ℕ) (hi : 1 ≤ i) (hN : N ≤ r i)
    (hnu : Md.nu i = N) (hn : r i < n + 1)
    (hk : (n + 1) % Md.nu i ≠ Md.omitted i) :
    ∃ k m' q : ℕ, n < m' ∧
      q + (n + 1) ^ 2 = (m' + 1) ^ 2 + (Mx i - N) ∧ L k ≤ q + N ∧ q < L k := by
  obtain ⟨k, hI, hn'⟩ := Choices.surjective i (n + 1) hi hn hk
  change I k = i at hI
  change nn k = n + 1 at hn'
  have hla := L_add k
  have hsp := spec k
  have hmg := m_ge k
  have hd := D_gt k
  have hnn := nn_le k
  have hMx := Mx_big i
  have hr1 : 1 ≤ r i := by have := r_gt i; omega
  have hrMx : r i ≤ Mx i := by
    unfold Mx
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hN0 : 2 ≤ N := hnu ▸ Md.two i
  have hrho : rho k < N := by
    unfold rho
    rw [hI, hnu]
    exact Nat.mod_lt _ (by omega)
  have hdN : N ≤ D k := by
    rw [hI] at hd
    omega
  have hDL : D k ≤ L k := by
    have hsq : 2 * m k ≤ m k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hm1 : 1 ≤ m k := by omega
  set d := N - rho k with hddef
  have hdpos : 1 ≤ d := by omega
  have hdle : d ≤ N := Nat.sub_le _ _
  have hq : L k - d + d = L k := Nat.sub_add_cancel (hdle.trans (hdN.trans hDL))
  have hsub : Mx i - N + N = Mx i := Nat.sub_add_cancel (hN.trans hrMx)
  rw [hI, hn'] at hsp
  rw [hn'] at hnn
  refine ⟨k, m k - 1, L k - d, by omega, ?_, by omega, by omega⟩
  rw [Nat.sub_add_cancel hm1]
  omega

/-- Every fixed finite class count fails for a layout with arbitrarily distant blocks. -/
theorem no_fixed_classes (hblocks : HasFarBlocks) (c : ℕ) : ¬ ClassesCondition L c := by
  classical
  intro hclasses
  set N := c + 2 with hNdef
  have hN : 2 ≤ N := by omega
  obtain ⟨p1, col, hcol⟩ := hclasses N (by omega)
  obtain ⟨f, hf⟩ := hblocks N hN (p1 + N + 2)
  have hfi : ∀ j : Fin N, 1 ≤ f j := fun j => by have := (hf j).1; omega
  have hfr : ∀ j : Fin N, N ≤ r (f j) := fun j => by
    have := (hf j).1
    have := r_gt (f j)
    omega
  have hfp : ∀ j : Fin N, p1 ≤ Mx (f j) - N := fun j => by
    have := (hf j).1
    have := Mx_big (f j)
    omega
  obtain ⟨j, j', hjne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin N => col (Mx (f j) - N)) (by simp only [Fintype.card_fin]; omega)
  let P : Finset ℕ := {Mx (f j) - N, Mx (f j') - N}
  have hPmin : ∀ p ∈ P, p1 ≤ p := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [hfp j, hfp j']
  have hPout : ∀ p ∈ P, Out L N p := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [out_Mx_sub (f j) N (hfr j), out_Mx_sub (f j') N (hfr j')]
  have hPcol : ∀ p ∈ P, ∀ q ∈ P, col p = col q := by
    intro p hp q hq
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [rfl, hsame, hsame.symm, rfl]
  have hFine := hcol P hPmin hPout hPcol
  obtain ⟨n, hn, hserve⟩ := hFine (max (r (f j)) (r (f j')))
  have hres : ∀ z : Fin N, z = j ∨ z = j' → (n + 1) % N = z.val := by
    intro z hz
    have hnz : r (f z) < n + 1 := by
      rcases hz with hz | hz
      · rw [hz]
        exact Nat.lt_succ_of_le ((le_max_left _ _).trans hn)
      · rw [hz]
        exact Nat.lt_succ_of_le ((le_max_right _ _).trans hn)
    by_contra hbad
    have hkeep : (n + 1) % Md.nu (f z) ≠ Md.omitted (f z) := by
      rw [(hf z).2.1, (hf z).2.2]
      exact hbad
    obtain ⟨k, m', q, hnm, hbal, hlo, hhi⟩ :=
      shifted_window_of_kept (f z) n N (hfi z) (hfr z) (hf z).2.1 hnz hkeep
    have hp : Mx (f z) - N ∈ P := by
      rcases hz with rfl | rfl <;> simp [P]
    exact hserve _ hp k m' q hnm hbal hlo hhi
  exact hjne (Fin.ext ((hres j (Or.inl rfl)).symm.trans (hres j' (Or.inr rfl))))

end LevelExample
end Three
end PVG
