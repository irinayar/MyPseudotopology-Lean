import LeanCheck.PVGThreeLevelExample
import LeanCheck.PVGThreeSqueeze

/-!
# PVGthree Theorem 4.22: rigidity of the shifted construction

The counting argument is in `PVGThreeLevelExample`; this module supplies the
two low-width classes and the finitely many higher-width classes.
-/

open Filter Topology Set

namespace PVG
namespace Three
open Two Q95 Lac
namespace LevelExample

variable [S0 : Md] [C0 : Choices]

/-- A residue class avoiding all primary coincidences supplies arbitrarily large serving shifts. -/
lemma fine_of_residue (N j h : ℕ) (hN : 2 ≤ N) (hj : j < N) (P : Finset ℕ)
    (havoid : ∀ a : ℕ, a % N = j → ∀ p ∈ P, ∀ i : ℕ, 1 ≤ i →
      a % Md.nu i ≠ Md.omitted i → ∀ e : ℕ, 1 ≤ e → e ≤ h →
      p + e + a % Md.nu i ≠ Mx i) : Fine L h P := by
  intro N0
  obtain ⟨n, hn, hmod, hprimary⟩ := primary_in_residue N j hN hj P h N0
  refine ⟨n, hn, fun p hp k m' q hnm hbal hlo hhi => ?_⟩
  obtain ⟨hm, hnk⟩ := hprimary p hp k m' q hnm hbal hlo hhi
  obtain ⟨e, he⟩ : ∃ e, L k = q + e := ⟨L k - q, by omega⟩
  have he1 : 1 ≤ e := by omega
  have heh : e ≤ h := by omega
  have hla := L_add k
  have hsp := spec k
  have hkept : (n + 1) % Md.nu (I k) ≠ Md.omitted (I k) := by
    rw [hnk]
    exact kept k
  have heq : p + e + (n + 1) % Md.nu (I k) = Mx (I k) := by
    rw [hm, hnk] at hbal
    rw [hnk]
    change p + e + rho k = Mx (I k)
    omega
  exact havoid (n + 1) hmod p hp (I k) (Choices.positive k) hkept e he1 heh heq

/-- The shifted construction satisfies the level covering condition at every width sequence. -/
theorem level_condition (h : ℕ → ℕ) (hmono : Monotone h) (hpos : ∀ i, 1 ≤ h i) :
    LevelCondition L (Fine L) h := by
  classical
  set H := h 1 with hH
  set J := H + 2 with hJ
  set h' := h J with hh'
  have hJ2 : 2 ≤ J := by omega
  have hHh : H ≤ h' := hmono (by omega : 1 ≤ J)
  have hslots : H ≤ 2 ^ J := by
    have ht : J < 2 ^ J := Nat.lt_two_pow_self
    omega
  have hex : ∀ p : ℕ, ∃ i, p < Mx i := fun p => ⟨p, lt_of_lt_of_le (by omega) (Mx_big p)⟩
  let t0 : ℕ → ℕ := fun p => Nat.find (hex p)
  refine ⟨J, by omega, Mx h' + 1, fun P hP _ => ?_⟩
  have hband : ∀ p ∈ P, ∀ i e z : ℕ, e ≤ h' → z ≤ i →
      p + e + z = Mx i → 1 ≤ e → t0 p = i := by
    intro p hp i e z he hz heq he1
    have hhigh := hP p hp
    have hih : h' < i := by
      by_contra hc
      have := Mx_mono.monotone (not_lt.1 hc)
      omega
    apply (Nat.find_eq_iff (hex p)).2
    refine ⟨by omega, fun a ha hlt => ?_⟩
    have hg := Mx_gap ha
    omega
  set N := 2 * ∏ p ∈ P, Md.nu (t0 p) with hNdef
  have hprod : 1 ≤ ∏ p ∈ P, Md.nu (t0 p) :=
    Finset.one_le_prod fun p _ => le_trans (by norm_num) (Md.two _)
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hdiv : ∀ p ∈ P, Md.nu (t0 p) ∣ N := by
    intro p hp
    exact (Finset.dvd_prod_of_mem (fun p => Md.nu (t0 p)) hp).trans (dvd_mul_left _ _)
  have hres : ∀ a z p : ℕ, p ∈ P → a % N = z % N →
      a % Md.nu (t0 p) = z % Md.nu (t0 p) := by
    intro a z p hp he
    calc a % Md.nu (t0 p) = (a % N) % Md.nu (t0 p) :=
        (Nat.mod_mod_of_dvd a (hdiv p hp)).symm
      _ = (z % N) % Md.nu (t0 p) := by rw [he]
      _ = z % Md.nu (t0 p) := Nat.mod_mod_of_dvd z (hdiv p hp)
  have hz : ∀ a i : ℕ, 1 ≤ i → a % Md.nu i ≤ i := by
    intro a i hi
    have h1 := Md.small i hi
    have h2 := Nat.mod_lt a (show 0 < Md.nu i by have := Md.two i; omega)
    omega
  let R : ℕ → Finset ℕ := fun j => P.filter fun p =>
    Md.nu (t0 p) ≤ H ∧ Md.omitted (t0 p) = j
  let Q1 : Finset ℕ := P.filter fun p => H < Md.nu (t0 p) ∧ p + H < Mx (t0 p)
  let Q2 : Finset ℕ := P.filter fun p => H < Md.nu (t0 p) ∧ Mx (t0 p) ≤ p + H
  have hR : ∀ j, j < H → Fine L h' (R j) := by
    intro j _
    refine fine_of_residue N (j % N) h' hN (Nat.mod_lt _ (by omega)) (R j) ?_
    intro a ha p hp i hi hkept e he1 heh heq
    obtain ⟨hpP, hsmall, hj⟩ := Finset.mem_filter.1 hp
    have ht := hband p hpP i e (a % Md.nu i) heh (hz a i hi) heq he1
    have hm := hres a j p hpP ha
    rw [ht] at hm hj hsmall
    have hjnu : j < Md.nu i := by rw [← hj]; exact Md.omitted_lt i
    rw [Nat.mod_eq_of_lt hjnu] at hm
    exact hkept (hm.trans hj.symm)
  have hQ1 : Fine L H Q1 := by
    refine fine_of_residue N (0 % N) H hN (Nat.mod_lt _ (by omega)) Q1 ?_
    intro a ha p hp i hi _ e he1 heh heq
    obtain ⟨hpP, _, hpband⟩ := Finset.mem_filter.1 hp
    have ht := hband p hpP i e (a % Md.nu i) (heh.trans hHh) (hz a i hi) heq he1
    have hm := hres a 0 p hpP ha
    rw [ht, Nat.zero_mod] at hm
    rw [ht] at hpband
    omega
  have hQ2 : Fine L H Q2 := by
    refine fine_of_residue N (H % N) H hN (Nat.mod_lt _ (by omega)) Q2 ?_
    intro a ha p hp i hi _ e he1 heh heq
    obtain ⟨hpP, hlarge, hpband⟩ := Finset.mem_filter.1 hp
    have ht := hband p hpP i e (a % Md.nu i) (heh.trans hHh) (hz a i hi) heq he1
    have hm := hres a H p hpP ha
    rw [ht] at hm hlarge hpband
    rw [Nat.mod_eq_of_lt hlarge] at hm
    omega
  refine ⟨fun i => if i = 1 then {Q1, Q2} else if i = J then (Finset.range H).image R else ∅,
    ?_, ?_, ?_⟩
  · intro i e he
    by_cases hi : i = 1
    · subst i
      simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at he
      refine ⟨by omega, by omega, ?_⟩
      rcases he with rfl | rfl
      exacts [hQ1, hQ2]
    · by_cases hiJ : i = J
      · subst i
        simp only [hi, ↓reduceIte] at he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
        exact ⟨by omega, le_refl _, hR j (Finset.mem_range.1 hj)⟩
      · simp [hi, hiJ] at he
  · intro i
    by_cases hi : i = 1
    · subst i
      simp only [↓reduceIte, Nat.sub_zero, pow_one]
      exact Finset.card_le_two
    · by_cases hiJ : i = J
      · subst i
        simp only [hi, ↓reduceIte, Nat.sub_zero]
        exact (Finset.card_image_le.trans (le_of_eq (Finset.card_range H))).trans hslots
      · simp [hi, hiJ]
  · intro p hp
    by_cases hs : Md.nu (t0 p) ≤ H
    · set j := Md.omitted (t0 p)
      have hj : j < H := (Md.omitted_lt _).trans_le hs
      refine ⟨J, R j, ?_, Finset.mem_filter.2 ⟨hp, hs, rfl⟩⟩
      simp only [show J ≠ 1 by omega, ↓reduceIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)
    · by_cases hb : p + H < Mx (t0 p)
      · refine ⟨1, Q1, by simp, Finset.mem_filter.2 ⟨hp, by omega, hb⟩⟩
      · refine ⟨1, Q2, by simp, Finset.mem_filter.2 ⟨hp, by omega, by omega⟩⟩

/-- The shifted construction is rigid for every admissible choice of square heights. -/
theorem rig_shifted : Rig (dyseq L) :=
  rig_of_levels L L_mono dyadic_coeff level_condition

end LevelExample
end Three
end PVG
