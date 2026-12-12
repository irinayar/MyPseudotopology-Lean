import Mathlib
import LeanCheck.PGSevenFinite

/-!
# PGseven, Lemma 3.11 and Theorem 3.12: the sieve and the reciprocal sum of the omitted primes

Stage 1 of the formalization: the Chinese remainder count.
-/

open Finset

namespace PG
namespace SevenSieve

/-- Chinese remainder count in `ZMod (∏ a i)`. -/
theorem card_crt {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (cop : Pairwise (Function.onFun Nat.Coprime a)) (A : ∀ i, Finset (ZMod (a i))) :
    haveI : NeZero (∏ i, a i) := ⟨(Finset.prod_pos fun i _ => ha i).ne'⟩
    (Finset.univ.filter fun y : ZMod (∏ i, a i) =>
      ∀ i, ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) (ZMod (a i)) y ∈ A i).card = ∏ i, (A i).card := by
  have : NeZero (∏ i, a i) := ⟨(Finset.prod_pos fun i _ => ha i).ne'⟩
  have : ∀ i, NeZero (a i) := fun i => ⟨(ha i).ne'⟩
  let e := ZMod.prodEquivPi a cop
  have : (Finset.univ.filter fun y : ZMod (∏ i, a i) =>
      ∀ i, ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) (ZMod (a i)) y ∈ A i)
      = (Fintype.piFinset A).map e.symm.toEquiv.toEmbedding := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_map, Fintype.mem_piFinset, Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨e y, fun i => ?_, ?_⟩
      · have := ZMod.prodEquivPi_apply a cop y i
        simpa [e, this] using h i
      · simp [e]
    · rintro ⟨z, hz, rfl⟩ i
      have h1 := ZMod.prodEquivPi_apply a cop (e.symm.toEquiv z) i
      have h2 : e (e.symm.toEquiv z) i = z i := by simp
      have h3 : (ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) (ZMod (a i))) (e.symm.toEquiv z) = z i := by
        rw [← h1]; exact h2
      rw [h3]; exact hz i
  rw [this, card_map, Fintype.card_piFinset]

/-- The same count over the integers `0 ≤ t < ∏ a i`. -/
theorem card_window {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (cop : Pairwise (Function.onFun Nat.Coprime a)) (A : ∀ i, Finset (ZMod (a i))) :
    ((Finset.range (∏ i, a i)).filter fun t : ℕ => ∀ i, (t : ZMod (a i)) ∈ A i).card = ∏ i, (A i).card := by
  have hL : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  have : NeZero (∏ i, a i) := ⟨hL.ne'⟩
  rw [← card_crt a ha cop A]
  refine Finset.card_bij (fun t _ => ((t : ℕ) : ZMod (∏ i, a i))) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_range] at ht
    simp only [mem_filter, mem_univ, true_and]
    intro i
    rw [map_natCast]
    exact ht.2 i
  · intro t ht t' ht' h
    simp only [mem_filter, mem_range] at ht ht'
    have := (ZMod.natCast_eq_natCast_iff' t t' (∏ i, a i)).1 h
    rwa [Nat.mod_eq_of_lt ht.1, Nat.mod_eq_of_lt ht'.1] at this
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt y, fun i => ?_⟩
    have := hy i
    rwa [← ZMod.natCast_zmod_val y, map_natCast] at this

open Classical in
/-- The allowed residues `r` modulo `q` of `t`: no `α + M t` with `α` in the finite set is divisible by `q`. -/
noncomputable def Aset (M : ℕ) (Al : Finset ℤ) (q : ℕ) : Finset (ZMod q) :=
  if h : 0 < q then
    haveI : NeZero q := ⟨h.ne'⟩
    Finset.univ.filter fun r : ZMod q => ∀ α ∈ Al, ((α : ℤ) : ZMod q) + (M : ZMod q) * r ≠ 0
  else ∅

theorem mem_Aset_iff {M : ℕ} {Al : Finset ℤ} {q : ℕ} (hq : 0 < q) (t : ℕ) :
    (t : ZMod q) ∈ Aset M Al q ↔ ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t := by
  unfold Aset
  rw [dif_pos hq]
  simp only [mem_filter, mem_univ, true_and]
  refine forall_congr' fun α => forall_congr' fun _ => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- The count of the `t` below `∏ q` for which no `q ∈ K` divides any `α + M t`. -/
theorem card_good (K : Finset ℕ) (hK : ∀ q ∈ K, q.Prime) (M : ℕ) (Al : Finset ℤ) :
    ((Finset.range (∏ q ∈ K, q)).filter fun t : ℕ => ∀ q ∈ K, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t).card
      = ∏ q ∈ K, (Aset M Al q).card := by
  classical
  let ι := {q // q ∈ K}
  have hpos : ∀ i : ι, 0 < (i : ℕ) := fun i => (hK i.1 i.2).pos
  have cop : Pairwise (Function.onFun Nat.Coprime (fun i : ι => (i : ℕ))) := by
    intro i j hij
    exact (Nat.coprime_primes (hK i.1 i.2) (hK j.1 j.2)).2 (fun h => hij (Subtype.ext h))
  have h := card_window (fun i : ι => (i : ℕ)) hpos cop (fun i => Aset M Al i)
  have hprod : (∏ i : ι, (i : ℕ)) = ∏ q ∈ K, q := Finset.prod_coe_sort K (fun q => q)
  have hprod2 : (∏ i : ι, (Aset M Al i).card) = ∏ q ∈ K, (Aset M Al q).card :=
    Finset.prod_coe_sort K (fun q => (Aset M Al q).card)
  rw [← hprod2, ← h, hprod]
  congr 1
  ext t
  simp only [mem_filter, mem_range]
  refine and_congr_right fun _ => ?_
  constructor
  · intro H i
    rw [mem_Aset_iff (hpos i)]
    intro α hα
    exact H i i.2 α hα
  · intro H q hq α hα
    have := (mem_Aset_iff (hK q hq).pos t).1 (H ⟨q, hq⟩) α hα
    exact this

theorem mem_Aset_iff_int {M : ℕ} {Al : Finset ℤ} {q : ℕ} (hq : 0 < q) (t : ℤ) :
    (t : ZMod q) ∈ Aset M Al q ↔ ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t := by
  unfold Aset
  rw [dif_pos hq]
  simp only [mem_filter, mem_univ, true_and]
  refine forall_congr' fun α => forall_congr' fun _ => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- At least `q - |Al|` residues are allowed. -/
theorem card_Aset_ge {M : ℕ} {Al : Finset ℤ} {q : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) :
    q ≤ (Aset M Al q).card + Al.card := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hMne : (M : ZMod q) ≠ 0 := by
    intro h
    exact hqM ((ZMod.natCast_eq_zero_iff M q).1 h)
  have hsub : (Finset.univ.filter fun r : ZMod q => r ∉ Aset M Al q) ⊆
      Al.image (fun α : ℤ => -((α : ZMod q)) * (M : ZMod q)⁻¹) := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    unfold Aset at hr
    rw [dif_pos hq.pos] at hr
    simp only [mem_filter, mem_univ, true_and, not_forall] at hr
    obtain ⟨α, hα, hne⟩ := hr
    rw [mem_image]
    refine ⟨α, hα, ?_⟩
    have : (α : ZMod q) + (M : ZMod q) * r = 0 := by simpa using hne
    field_simp
    linear_combination -this
  have h1 : (Finset.univ.filter fun r : ZMod q => r ∉ Aset M Al q).card ≤ Al.card :=
    (card_le_card hsub).trans card_image_le
  have h2 : (Finset.univ.filter fun r : ZMod q => r ∉ Aset M Al q).card + (Aset M Al q).card = q := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod q)))
      (fun r => r ∈ Aset M Al q)
    have e : (Finset.univ.filter fun r : ZMod q => r ∈ Aset M Al q) = Aset M Al q := by
      ext r; simp
    rw [e, Finset.card_univ, ZMod.card] at h
    omega
  omega

/-- Weierstrass product inequality. -/
theorem weier (J : Finset ℕ) (x : ℕ → ℝ) (h0 : ∀ q ∈ J, 0 ≤ x q) (h1 : ∀ q ∈ J, x q ≤ 1) :
    1 - ∑ q ∈ J, x q ≤ ∏ q ∈ J, (1 - x q) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun q hq => h0 q (Finset.mem_insert_of_mem hq)) (fun q hq => h1 q (Finset.mem_insert_of_mem hq))
    have hxa0 := h0 a (Finset.mem_insert_self a J)
    have hxa1 := h1 a (Finset.mem_insert_self a J)
    have hS : 0 ≤ ∑ q ∈ J, x q := Finset.sum_nonneg fun q hq => h0 q (Finset.mem_insert_of_mem hq)
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 hxa1), mul_nonneg hxa0 hS]

/-- The product of the numbers of allowed residues is at least `1/2` of the product of the primes divided by the
product over the finite set `K0` of the "small" primes. -/
theorem prod_ge (K K0 : Finset ℕ) (hK0 : K0 ⊆ K) (hK : ∀ q ∈ K, q.Prime) (M : ℕ)
    (hM : ∀ q ∈ K, ¬ q ∣ M) (Al : Finset ℤ) (hne : ∀ q ∈ K, 1 ≤ (Aset M Al q).card)
    (hsmall : (Al.card : ℝ) * ∑ q ∈ K \ K0, (1 / (q : ℝ)) ≤ 1 / 2) :
    ((∏ q ∈ K, q : ℕ) : ℝ) ≤ 2 * ((∏ q ∈ K0, q : ℕ) : ℝ) * ((∏ q ∈ K, (Aset M Al q).card : ℕ) : ℝ) := by
  classical
  set J := K \ K0 with hJ
  have hd : (0 : ℝ) ≤ Al.card := Nat.cast_nonneg _
  have hqpos : ∀ q ∈ K, (0 : ℝ) < q := fun q hq => by exact_mod_cast (hK q hq).pos
  -- each term of J: d / q ≤ 1/2
  have hterm : ∀ q ∈ J, (Al.card : ℝ) * (1 / (q : ℝ)) ≤ 1 / 2 := by
    intro q hq
    have : (1 / (q : ℝ)) ≤ ∑ r ∈ J, (1 / (r : ℝ)) :=
      Finset.single_le_sum (f := fun r : ℕ => (1 / (r : ℝ))) (fun r hr => by
        have := hqpos r (Finset.mem_sdiff.1 hr).1
        positivity) hq
    nlinarith
  have hW := weier J (fun q => (Al.card : ℝ) * (1 / (q : ℝ)))
    (fun q hq => by have := hqpos q (Finset.mem_sdiff.1 hq).1; positivity)
    (fun q hq => (hterm q hq).trans (by norm_num))
  rw [← Finset.mul_sum] at hW
  -- lower bound on the product over J
  have hJprod : (1 / 2 : ℝ) * ∏ q ∈ J, (q : ℝ) ≤ ∏ q ∈ J, ((Aset M Al q).card : ℝ) := by
    have h1 : ∏ q ∈ J, ((q : ℝ) * (1 - (Al.card : ℝ) * (1 / (q : ℝ)))) ≤ ∏ q ∈ J, ((Aset M Al q).card : ℝ) := by
      refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q hq => ?_)
      · have hq' := hqpos q (Finset.mem_sdiff.1 hq).1
        have := hterm q hq
        have h2 : (0 : ℝ) ≤ q * (1 - Al.card * (1 / q)) := by
          apply mul_nonneg hq'.le; linarith
        exact h2
      · have hqK := (Finset.mem_sdiff.1 hq).1
        have h3 := card_Aset_ge (M := M) (Al := Al) (hK q hqK) (hM q hqK)
        have hq' := hqpos q hqK
        have : (q : ℝ) * (1 - Al.card * (1 / q)) = q - Al.card := by field_simp
        rw [this]
        have h3' : (q : ℝ) ≤ (Aset M Al q).card + Al.card := by exact_mod_cast h3
        linarith
    have h2 : ∏ q ∈ J, ((q : ℝ) * (1 - (Al.card : ℝ) * (1 / (q : ℝ))))
        = (∏ q ∈ J, (q : ℝ)) * ∏ q ∈ J, (1 - (Al.card : ℝ) * (1 / (q : ℝ))) := Finset.prod_mul_distrib
    rw [h2] at h1
    have hP : 0 ≤ ∏ q ∈ J, (q : ℝ) := Finset.prod_nonneg fun q hq => (hqpos q (Finset.mem_sdiff.1 hq).1).le
    have : (1 / 2 : ℝ) ≤ ∏ q ∈ J, (1 - (Al.card : ℝ) * (1 / (q : ℝ))) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hP]
  -- split the products
  have hsplitK : ∏ q ∈ K, q = (∏ q ∈ J, q) * ∏ q ∈ K0, q := by
    rw [hJ, Finset.prod_sdiff hK0]
  have hsplitA : ∏ q ∈ K, (Aset M Al q).card = (∏ q ∈ J, (Aset M Al q).card) * ∏ q ∈ K0, (Aset M Al q).card := by
    rw [hJ, Finset.prod_sdiff hK0]
  have hK0A : (1 : ℝ) ≤ ((∏ q ∈ K0, (Aset M Al q).card : ℕ) : ℝ) := by
    have : 1 ≤ ∏ q ∈ K0, (Aset M Al q).card :=
      Finset.one_le_prod (fun q hq => hne q (hK0 hq))
    exact_mod_cast this
  have hJA : 0 ≤ ∏ q ∈ J, ((Aset M Al q).card : ℝ) := Finset.prod_nonneg fun q _ => Nat.cast_nonneg _
  rw [hsplitK, hsplitA]
  push_cast
  have hK0q : (0 : ℝ) ≤ ∏ q ∈ K0, (q : ℝ) := Finset.prod_nonneg fun q hq => (hqpos q (hK0 hq)).le
  have hK0A' : (1 : ℝ) ≤ ∏ q ∈ K0, ((Aset M Al q).card : ℝ) := by exact_mod_cast hK0A
  nlinarith [mul_le_mul_of_nonneg_left hK0A' hJA, mul_nonneg hK0q hJA]

/-- Vanishing of the tails of a summable family of reciprocals of primes. -/
theorem vanish (Q' : Set ℕ) (hsum : Summable fun q : Q' => (1 : ℝ) / ((q : ℕ) : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ K1 : Finset ℕ, (∀ q ∈ K1, q ∈ Q') ∧
      ∀ J : Finset ℕ, (∀ q ∈ J, q ∈ Q') → Disjoint J K1 → ∑ q ∈ J, (1 / (q : ℝ)) < ε := by
  classical
  have hg : Summable (Q'.indicator fun q : ℕ => (1 : ℝ) / (q : ℝ)) :=
    (summable_subtype_iff_indicator (s := Q') (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))).1 hsum
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.1 hg) ε hε
  refine ⟨s.filter (· ∈ Q'), fun q hq => (Finset.mem_filter.1 hq).2, fun J hJ hdis => ?_⟩
  have hd : Disjoint J s := by
    rw [Finset.disjoint_left] at hdis ⊢
    intro q hqJ hqs
    exact hdis hqJ (Finset.mem_filter.2 ⟨hqs, hJ q hqJ⟩)
  have := hs J hd
  have e : ∑ q ∈ J, Q'.indicator (fun q : ℕ => (1 : ℝ) / (q : ℝ)) q = ∑ q ∈ J, (1 / (q : ℝ)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    simp [Set.indicator_of_mem (hJ q hq)]
  rw [e, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun q _ => by positivity)] at this
  exact this

/-- At most `L / q + 1` of the `t < L` have `q ∣ α + M t`, for a prime `q` not dividing `M`. -/
theorem card_tail {q M : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (α : ℤ) (L : ℕ) :
    ((Finset.range L).filter fun t : ℕ => (q : ℤ) ∣ α + M * t).card ≤ L / q + 1 := by
  classical
  have hqpos := hq.pos
  have hmap : ∀ t ∈ (Finset.range L).filter (fun t : ℕ => (q : ℤ) ∣ α + M * t), t / q ∈ Finset.range (L / q + 1) := by
    intro t ht
    simp only [mem_filter, mem_range] at ht
    simp only [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.le)
  refine (Finset.card_le_card_of_injOn (fun t => t / q) hmap ?_).trans (by simp)
  intro t ht t' ht' h
  simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_range] at ht ht'
  have h1 : (q : ℤ) ∣ (M : ℤ) * ((t : ℤ) - t') := by
    have := dvd_sub ht.2 ht'.2
    convert this using 1
    ring
  have h2 : (q : ℤ) ∣ ((t : ℤ) - t') := by
    rcases (Int.Prime.dvd_mul' hq h1) with h | h
    · exact absurd (Int.natCast_dvd_natCast.1 h) hqM
    · exact h
  have h3 : t % q = t' % q := by
    have h4 : (t' : ℤ) ≡ t [ZMOD q] := Int.modEq_iff_dvd.2 (by simpa using h2)
    exact_mod_cast h4.symm
  calc t = q * (t / q) + t % q := (Nat.div_add_mod t q).symm
    _ = q * (t' / q) + t' % q := by
      have h' : t / q = t' / q := h
      rw [h', h3]
    _ = t' := Nat.div_add_mod t' q

/-- The finite case: finitely many primes, periodicity. -/
theorem sieve_core_fin (M : ℕ) (hM : 0 < M) (Al : Finset ℤ) (Q' : Set ℕ) (hQ : ∀ q ∈ Q', q.Prime)
    (hQM : ∀ q ∈ Q', ¬ q ∣ M)
    (hres : ∀ q ∈ Q', ∃ t : ℤ, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t) (hfin : Q'.Finite) (B : ℕ) :
    ∃ t : ℕ, B < t ∧ ∀ α ∈ Al, α + M * t ≠ 0 ∧ ∀ q ∈ Q', ¬ (q : ℤ) ∣ α + M * t := by
  classical
  set K := hfin.toFinset with hK
  have hKQ : ∀ q ∈ K, q ∈ Q' := fun q hq => hfin.mem_toFinset.1 hq
  have hKP : ∀ q ∈ K, q.Prime := fun q hq => hQ q (hKQ q hq)
  have hne : ∀ q ∈ K, 1 ≤ (Aset M Al q).card := by
    intro q hq
    obtain ⟨t, ht⟩ := hres q (hKQ q hq)
    exact Finset.card_pos.2 ⟨(t : ZMod q), (mem_Aset_iff_int (hKP q hq).pos t).2 ht⟩
  have hG := card_good K hKP M Al
  have hGpos : 0 < ((Finset.range (∏ q ∈ K, q)).filter fun t : ℕ => ∀ q ∈ K, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t).card := by
    rw [hG]
    exact Finset.prod_pos fun q hq => hne q hq
  obtain ⟨t0, ht0⟩ := Finset.card_pos.1 hGpos
  simp only [mem_filter, mem_range] at ht0
  set L := ∏ q ∈ K, q with hL
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hKP q hq).pos
  set c : ℕ := ∑ α ∈ Al, α.natAbs with hc
  set k := B + c + 1 with hk
  refine ⟨t0 + L * k, ?_, ?_⟩
  · have : k ≤ L * k := Nat.le_mul_of_pos_left k hLpos
    omega
  · intro α hα
    have hbig : c < L * k := by
      have : k ≤ L * k := Nat.le_mul_of_pos_left k hLpos
      omega
    have hαc : α.natAbs ≤ c := Finset.single_le_sum (f := fun α : ℤ => α.natAbs) (fun _ _ => Nat.zero_le _) hα
    constructor
    · intro h0
      have hαz : -(α.natAbs : ℤ) ≤ α := by
        rcases Int.natAbs_eq α with h | h <;> omega
      have hcz : (α.natAbs : ℤ) ≤ (c : ℤ) := by exact_mod_cast hαc
      have h2 : (c : ℤ) < ((t0 + L * k : ℕ) : ℤ) := by exact_mod_cast (by omega : c < t0 + L * k)
      have h3 : ((t0 + L * k : ℕ) : ℤ) ≤ M * ((t0 + L * k : ℕ) : ℤ) := by
        have : (1 : ℤ) ≤ M := by exact_mod_cast hM
        nlinarith [Int.natCast_nonneg (t0 + L * k)]
      omega
    · intro q hq hdvd
      have hqK : q ∈ K := hfin.mem_toFinset.2 hq
      have hqL : (q : ℤ) ∣ (L : ℤ) := by
        exact_mod_cast (Finset.dvd_prod_of_mem (fun q : ℕ => q) hqK)
      have hmod := ht0.2 q hqK α hα
      apply hmod
      have : (α + M * ((t0 + L * k : ℕ) : ℤ)) = (α + M * t0) + M * L * k := by push_cast; ring
      rw [this] at hdvd
      have h5 : (q : ℤ) ∣ M * L * k := Dvd.dvd.mul_right (Dvd.dvd.mul_left hqL _) _
      exact (dvd_add_left h5).1 hdvd

set_option maxHeartbeats 1600000 in
/-- The infinite case: the counting argument of Lemma 3.11. -/
theorem sieve_core_inf (M : ℕ) (hM : 0 < M) (Al : Finset ℤ) (Q' : Set ℕ) (hQ : ∀ q ∈ Q', q.Prime)
    (hQM : ∀ q ∈ Q', ¬ q ∣ M) (hsum : Summable fun q : Q' => (1 : ℝ) / ((q : ℕ) : ℝ))
    (hres : ∀ q ∈ Q', ∃ t : ℤ, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t) (hinf : Q'.Infinite) (B : ℕ) :
    ∃ t : ℕ, B < t ∧ ∀ α ∈ Al, α + M * t ≠ 0 ∧ ∀ q ∈ Q', ¬ (q : ℤ) ∣ α + M * t := by
  classical
  by_contra hcon
  push_neg at hcon
  set d : ℕ := Al.card with hd
  set c : ℕ := ∑ α ∈ Al, α.natAbs with hc
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  -- the small primes
  obtain ⟨K0, hK0Q, hK0⟩ := vanish Q' hsum (1 / (2 * ((d : ℝ) + 1))) (by positivity)
  set P0 : ℕ := ∏ q ∈ K0, q with hP0
  have hP0pos : 0 < P0 := Finset.prod_pos fun q hq => (hQ q (hK0Q q hq)).pos
  have hP0r : (0 : ℝ) < P0 := by exact_mod_cast hP0pos
  set δ : ℝ := 1 / (2 * (P0 : ℝ)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 2 := by
    rw [hδ]
    have : (1 : ℝ) ≤ P0 := by exact_mod_cast hP0pos
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set ε1 : ℝ := δ / (4 * ((d : ℝ) + 1) * ((M : ℝ) + 1)) with hε1
  have hε1pos : 0 < ε1 := by positivity
  obtain ⟨K1, hK1Q, hK1⟩ := vanish Q' hsum ε1 hε1pos
  set Lmin : ℕ := ⌈(2 / δ) * ((B : ℝ) + 1 + d + c)⌉₊ with hLmin
  obtain ⟨K2, hK2sub, hK2card⟩ := hinf.exists_subset_card_eq Lmin
  set K : Finset ℕ := K0 ∪ K1 ∪ K2 with hK
  have hKQ : ∀ q ∈ K, q ∈ Q' := by
    intro q hq
    simp only [hK, Finset.mem_union] at hq
    rcases hq with (h | h) | h
    · exact hK0Q q h
    · exact hK1Q q h
    · exact hK2sub h
  have hKP : ∀ q ∈ K, q.Prime := fun q hq => hQ q (hKQ q hq)
  have hK0K : K0 ⊆ K := fun q hq => by simp [hK, hq]
  have hK1K : K1 ⊆ K := fun q hq => by simp [hK, hq]
  have hK2K : K2 ⊆ K := fun q hq => by simp [hK, hq]
  set L : ℕ := ∏ q ∈ K, q with hL
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hKP q hq).pos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  -- L is large
  have hLlarge : (Lmin : ℝ) ≤ L := by
    have h1 : Lmin ≤ ∏ q ∈ K2, q := by
      have : 2 ^ K2.card ≤ ∏ q ∈ K2, q := by
        have := Finset.prod_le_prod' (s := K2) (f := fun _ => 2) (g := fun q => q)
          (fun q hq => (hQ q (hK2sub hq)).two_le)
        simpa using this
      rw [hK2card] at this
      exact (Nat.lt_two_pow_self).le.trans this
    have h2 : ∏ q ∈ K2, q ≤ L := Finset.prod_le_prod_of_subset_of_one_le' hK2K (fun q hq _ => (hKP q hq).one_lt.le)
    exact_mod_cast h1.trans h2
  have hLmin : (2 / δ) * ((B : ℝ) + 1 + d + c) ≤ L := by
    have h := Nat.le_ceil ((2 / δ) * ((B : ℝ) + 1 + d + c))
    have h' : ((⌈(2 / δ) * ((B : ℝ) + 1 + d + c)⌉₊ : ℕ) : ℝ) ≤ L := hLlarge
    linarith
  have hne : ∀ q ∈ K, 1 ≤ (Aset M Al q).card := by
    intro q hq
    obtain ⟨t, ht⟩ := hres q (hKQ q hq)
    exact Finset.card_pos.2 ⟨(t : ZMod q), (mem_Aset_iff_int (hKP q hq).pos t).2 ht⟩
  -- the number of good residues
  have hGlow : δ * L ≤ ((Finset.range L).filter fun t : ℕ => ∀ q ∈ K, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t).card := by
    rw [card_good K hKP M Al]
    have hsmall : (Al.card : ℝ) * ∑ q ∈ K \ K0, (1 / (q : ℝ)) ≤ 1 / 2 := by
      have h := hK0 (K \ K0) (fun q hq => hKQ q (Finset.mem_sdiff.1 hq).1) (Finset.sdiff_disjoint)
      have h2 : (d : ℝ) * (1 / (2 * ((d : ℝ) + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      calc (Al.card : ℝ) * ∑ q ∈ K \ K0, (1 / (q : ℝ)) ≤ d * (1 / (2 * ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left h.le hd0
        _ ≤ 1 / 2 := h2
    have := prod_ge K K0 hK0K hKP M (fun q hq => hQM q (hKQ q hq)) Al hne hsmall
    rw [← hL, ← hP0] at this
    rw [hδ]
    have hP0r' : (0 : ℝ) < P0 := hP0r
    have : (L : ℝ) / (2 * P0) ≤ ((∏ q ∈ K, (Aset M Al q).card : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc 1 / (2 * (P0 : ℝ)) * L = (L : ℝ) / (2 * P0) := by field_simp
      _ ≤ _ := this
  -- the bad part
  set X : ℕ := M * L + c with hX
  set J : Finset ℕ := (Finset.range (X + 1)).filter (fun q => q ∈ Q' ∧ q ∉ K) with hJ
  have hJQ : ∀ q ∈ J, q ∈ Q' := fun q hq => (Finset.mem_filter.1 hq).2.1
  have hJdis : Disjoint J K1 := by
    rw [Finset.disjoint_left]
    intro q hqJ hqK1
    exact (Finset.mem_filter.1 hqJ).2.2 (hK1K hqK1)
  have hJsum : ∑ q ∈ J, (1 / (q : ℝ)) < ε1 := hK1 J hJQ hJdis
  let good : ℕ → Prop := fun t => ∀ q ∈ K, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t
  let S : Finset ℕ := (Finset.range L).filter good
  have hSsub : S ⊆ Finset.range (B + 1) ∪
      Al.biUnion (fun α => ((Finset.range L).filter fun t : ℕ => α + M * t = 0) ∪
        J.biUnion fun q => (Finset.range L).filter fun t : ℕ => (q : ℤ) ∣ α + M * t) := by
    intro t ht
    have ht' := Finset.mem_filter.1 ht
    have htL : t < L := Finset.mem_range.1 ht'.1
    by_cases htB : t ≤ B
    · exact Finset.mem_union_left _ (Finset.mem_range.2 (Nat.lt_succ_of_le htB))
    · apply Finset.mem_union_right
      have htB' : B < t := not_le.1 htB
      obtain ⟨α, hα, hbad⟩ := hcon t htB'
      rw [Finset.mem_biUnion]
      refine ⟨α, hα, ?_⟩
      by_cases h0 : α + M * t = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 htL, h0⟩)
      · apply Finset.mem_union_right
        obtain ⟨q, hqQ, hqd⟩ := hbad h0
        have hqK : q ∉ K := fun hqK => ht'.2 q hqK α hα hqd
        have hqle : q ≤ X := by
          have h1 : q ≤ (α + M * t).natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 h0) (Int.natCast_dvd.1 hqd)
          have h2 : (α + M * t).natAbs ≤ α.natAbs + M * t := by
            have := Int.natAbs_add_le α (M * t : ℤ)
            simpa [Int.natAbs_mul] using this
          have h3 : α.natAbs ≤ c := Finset.single_le_sum (f := fun α : ℤ => α.natAbs) (fun _ _ => Nat.zero_le _) hα
          have h4 : M * t ≤ M * L := Nat.mul_le_mul_left M htL.le
          omega
        rw [Finset.mem_biUnion]
        exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hqle), hqQ, hqK⟩,
          Finset.mem_filter.2 ⟨Finset.mem_range.2 htL, hqd⟩⟩
  have hScard : S.card ≤ (B + 1) + ∑ α ∈ Al, (1 + ∑ q ∈ J, (L / q + 1)) := by
    refine (Finset.card_le_card hSsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range]
    refine Nat.add_le_add_left ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun α hα => ?_)) _
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Finset.card_le_one]
      intro t1 h1 t2 h2
      have h1' := (Finset.mem_filter.1 h1).2
      have h2' := (Finset.mem_filter.1 h2).2
      have : (M : ℤ) * t1 = M * t2 := by linarith
      have := mul_left_cancel₀ (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0) this
      exact_mod_cast this
    · refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun q hq => ?_)
      have hqK : q ∈ Q' := hJQ q hq
      have := card_tail (M := M) (hQ q hqK) (hQM q hqK) α L
      exact this
  -- real arithmetic
  have hXr : (X : ℝ) = M * L + c := by simp [hX]
  have hterm : ∀ q ∈ J, (((L / q : ℕ) : ℝ) + 1) ≤ ((L : ℝ) + X) * (1 / (q : ℝ)) := by
    intro q hq
    have hqK := hJQ q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hQ q hqK).pos
    have hqX : (q : ℝ) ≤ X := by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hq).1)
      exact_mod_cast this
    have h1 : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / q := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ (X : ℝ) / q := by rw [le_div_iff₀ (by positivity)]; linarith
    calc ((L / q : ℕ) : ℝ) + 1 ≤ (L : ℝ) / q + (X : ℝ) / q := add_le_add h1 h2
      _ = ((L : ℝ) + X) * (1 / (q : ℝ)) := by field_simp
  have hJbound : ∑ q ∈ J, (((L / q : ℕ) : ℝ) + 1) ≤ ((L : ℝ) + X) * ε1 := by
    calc ∑ q ∈ J, (((L / q : ℕ) : ℝ) + 1) ≤ ∑ q ∈ J, ((L : ℝ) + X) * (1 / (q : ℝ)) := Finset.sum_le_sum hterm
      _ = ((L : ℝ) + X) * ∑ q ∈ J, (1 / (q : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ ((L : ℝ) + X) * ε1 := by
        apply mul_le_mul_of_nonneg_left hJsum.le
        positivity
  have hScardR : (S.card : ℝ) ≤ (B + 1) + d * (1 + ((L : ℝ) + X) * ε1) := by
    have h1 : (S.card : ℝ) ≤ (((B + 1) + ∑ α ∈ Al, (1 + ∑ q ∈ J, (L / q + 1)) : ℕ) : ℝ) := by exact_mod_cast hScard
    have h2 : (((B + 1) + ∑ α ∈ Al, (1 + ∑ q ∈ J, (L / q + 1)) : ℕ) : ℝ)
        = (B + 1) + d * (1 + ∑ q ∈ J, (((L / q : ℕ) : ℝ) + 1)) := by
      rw [Finset.sum_const, smul_eq_mul]
      push_cast
      rfl
    rw [h2] at h1
    have h3 : (d : ℝ) * (1 + ∑ q ∈ J, (((L / q : ℕ) : ℝ) + 1)) ≤ d * (1 + ((L : ℝ) + X) * ε1) :=
      mul_le_mul_of_nonneg_left (by linarith) hd0
    linarith
  -- the final contradiction
  have hGS : δ * L ≤ S.card := hGlow
  have hdε : (d : ℝ) * ((M + 1) * ε1) ≤ δ / 4 := by
    rw [hε1]
    have : (d : ℝ) * (((M : ℝ) + 1) * (δ / (4 * ((d : ℝ) + 1) * ((M : ℝ) + 1)))) = δ / 4 * ((d : ℝ) / (d + 1)) := by
      field_simp
    rw [this]
    have : (d : ℝ) / (d + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hdε2 : (d : ℝ) * ε1 ≤ 1 := by
    have h1 : (d : ℝ) * ((M + 1) * ε1) ≤ δ / 4 := hdε
    have h2 : (d : ℝ) * ε1 ≤ (d : ℝ) * ((M + 1) * ε1) := by
      apply mul_le_mul_of_nonneg_left _ hd0
      nlinarith
    linarith
  have hcr : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have key : (3 / 4) * (δ * L) ≤ (B + 1) + d + c := by
    have e1 : (d : ℝ) * (((L : ℝ) + X) * ε1) = (d : ℝ) * ((M + 1) * ε1) * L + (d * ε1) * c := by
      rw [hXr]; ring
    have e2 : (d : ℝ) * ((M + 1) * ε1) * L ≤ δ / 4 * L := mul_le_mul_of_nonneg_right hdε hLr.le
    have e3 : ((d : ℝ) * ε1) * c ≤ c := by nlinarith
    nlinarith
  have hbig : 2 * ((B : ℝ) + 1 + d + c) ≤ δ * L := by
    have := hLmin
    rw [div_mul_eq_mul_div, div_le_iff₀ hδpos] at this
    linarith
  have hpos : (1 : ℝ) ≤ (B : ℝ) + 1 + d + c := by
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    linarith
  linarith

/-- **Lemma 3.11** (existence form): finite or infinite set of primes with convergent reciprocal sum. -/
theorem sieve_core (M : ℕ) (hM : 0 < M) (Al : Finset ℤ) (Q' : Set ℕ) (hQ : ∀ q ∈ Q', q.Prime)
    (hQM : ∀ q ∈ Q', ¬ q ∣ M) (hsum : Summable fun q : Q' => (1 : ℝ) / ((q : ℕ) : ℝ))
    (hres : ∀ q ∈ Q', ∃ t : ℤ, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t) (B : ℕ) :
    ∃ t : ℕ, B < t ∧ ∀ α ∈ Al, α + M * t ≠ 0 ∧ ∀ q ∈ Q', ¬ (q : ℤ) ∣ α + M * t := by
  rcases Q'.finite_or_infinite with h | h
  · exact sieve_core_fin M hM Al Q' hQ hQM hres h B
  · exact sieve_core_inf M hM Al Q' hQ hQM hsum hres h B

/-- If the residues of the elements of `Al` modulo the prime `q ∤ M` are fewer than `q`, some `t` avoids them. -/
theorem exists_avoid {q M : ℕ} (hq : q.Prime) (hqM : ¬ q ∣ M) (Al : Finset ℤ)
    (hcard : (Al.image fun α : ℤ => (α : ZMod q)).card < q) :
    ∃ t : ℤ, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hMne : (M : ZMod q) ≠ 0 := fun h => hqM ((ZMod.natCast_eq_zero_iff M q).1 h)
  let f : ZMod q → ZMod q := fun r => -r * (M : ZMod q)⁻¹
  have himg : ((Al.image fun α : ℤ => (α : ZMod q)).image f).card < Fintype.card (ZMod q) := by
    rw [ZMod.card]
    exact lt_of_le_of_lt Finset.card_image_le hcard
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Al.image fun α : ℤ => (α : ZMod q)).image f) (t := (Finset.univ : Finset (ZMod q)))
    (by simpa using himg)
  refine ⟨(r.val : ℤ), fun α hα hdvd => hr ?_⟩
  have h1 : ((α : ℤ) : ZMod q) + (M : ZMod q) * r = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (α + M * (r.val : ℤ)) q).2 hdvd
    push_cast at this
    simpa [ZMod.natCast_zmod_val] using this
  rw [Finset.mem_image]
  refine ⟨(α : ZMod q), Finset.mem_image.2 ⟨α, hα, rfl⟩, ?_⟩
  simp only [f]
  have h2 : (α : ZMod q) = -((M : ZMod q) * r) := by linear_combination h1
  rw [h2, neg_neg, mul_comm (M : ZMod q) r, mul_assoc, mul_inv_cancel₀ hMne, mul_one]

/-- A subset of a set of primes with convergent reciprocal sum has a convergent reciprocal sum. -/
theorem summable_subset {Q Q' : Set ℕ} (h : Q' ⊆ Q)
    (hsum : Summable fun q : Q => (1 : ℝ) / ((q : ℕ) : ℝ)) :
    Summable fun q : Q' => (1 : ℝ) / ((q : ℕ) : ℝ) := by
  have hg : Summable (Q.indicator fun q : ℕ => (1 : ℝ) / (q : ℝ)) :=
    (summable_subtype_iff_indicator (s := Q) (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))).1 hsum
  refine (summable_subtype_iff_indicator (s := Q') (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))).2 ?_
  refine Summable.of_nonneg_of_le (fun q => Set.indicator_nonneg (fun r _ => by positivity) q)
    (fun q => Set.indicator_le_indicator_of_subset h (fun r => by positivity) q) hg

/-! ### Theorem 3.12: the construction of the two sequences -/

section Construction

variable (Q : Set ℕ) (q0 : ℕ)

/-- The invariant of the construction after `n` steps: `x i` for `1 ≤ i ≤ n`, `y j` for `1 ≤ j < n`. -/
def Inv (n : ℕ) (x y : ℕ → ℤ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → Even (x i) ∧ 0 < x i ∧ ¬ (q0 : ℤ) ∣ x i) ∧
  (∀ j, 1 ≤ j → j < n → Odd (y j) ∧ 0 < y j ∧ (q0 : ℤ) ∣ y j) ∧
  (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j < n → ∀ q ∈ Q, ¬ (q : ℤ) ∣ x i + y j) ∧
  (∀ q ∈ Q, q ≠ q0 → ∀ j, 1 ≤ j → j < n → q ≤ j → y j ≡ y 1 [ZMOD q]) ∧
  (∀ i, 1 ≤ i → i < n → x i < x (i + 1)) ∧
  (∀ j, 1 ≤ j → j + 1 < n → y j < y (j + 1))

variable {Q q0}

/-- Few residues: the values `Y j`, `1 ≤ j ≤ n`, take fewer than `q` values modulo `q`. -/
theorem few_res {q n : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (Y : ℕ → ℤ)
    (hc : q ≠ q0 → ∀ j, 1 ≤ j → j ≤ n → q ≤ j → Y j ≡ Y 1 [ZMOD q])
    (h0 : q = q0 → ∀ j, 1 ≤ j → j ≤ n → (q : ℤ) ∣ Y j) (hn : 1 ≤ n) :
    (((Finset.Icc 1 n).image Y).image fun α : ℤ => (α : ZMod q)).card < q := by
  classical
  by_cases hqq : q = q0
  · have hsub : (((Finset.Icc 1 n).image Y).image fun α : ℤ => (α : ZMod q)) ⊆ {0} := by
      intro r hr
      simp only [mem_image, mem_Icc] at hr
      obtain ⟨α, ⟨j, hj, rfl⟩, rfl⟩ := hr
      simp only [mem_singleton]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 (h0 hqq j hj.1 hj.2)
    exact lt_of_le_of_lt (card_le_card hsub) (by simpa using hq.one_lt)
  · have hsub : (((Finset.Icc 1 n).image Y).image fun α : ℤ => (α : ZMod q)) ⊆
        (Finset.Icc 1 (q - 1)).image fun j => ((Y j : ℤ) : ZMod q) := by
      intro r hr
      simp only [mem_image, mem_Icc] at hr
      obtain ⟨α, ⟨j, hj, rfl⟩, rfl⟩ := hr
      simp only [mem_image, mem_Icc]
      by_cases hjq : j ≤ q - 1
      · exact ⟨j, ⟨hj.1, hjq⟩, rfl⟩
      · have hqj : q ≤ j := by omega
        refine ⟨1, ⟨le_refl 1, by omega⟩, ?_⟩
        have := hc hqq j hj.1 hj.2 hqj
        exact ((ZMod.intCast_eq_intCast_iff _ _ q).2 this).symm
    refine lt_of_le_of_lt (card_le_card hsub) (lt_of_le_of_lt card_image_le ?_)
    simp
    omega

/-- The choice of `y_n`. -/
theorem ystep (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (hq0 : q0 ∈ Q)
    (hsum : Summable fun q : Q => (1 : ℝ) / ((q : ℕ) : ℝ)) {n : ℕ} (hn : 1 ≤ n) {x y : ℕ → ℤ}
    (h : Inv Q q0 n x y) :
    ∃ y' : ℤ, Odd y' ∧ 0 < y' ∧ (q0 : ℤ) ∣ y' ∧ (2 ≤ n → y (n - 1) < y') ∧
      (∀ i, 1 ≤ i → i ≤ n → ∀ q ∈ Q, ¬ (q : ℤ) ∣ x i + y') ∧
      (∀ q ∈ Q, q ≠ q0 → q ≤ n → y' ≡ y 1 [ZMOD q]) := by
  classical
  obtain ⟨hx, hy, hxy, hc, hxm, hym⟩ := h
  have hq0P := hQ q0 hq0
  obtain ⟨Qn, hQn⟩ : ∃ Qn : Finset ℕ, Qn = (Finset.range (n + 1)).filter (fun q => q ∈ Q ∧ q ≠ q0) := ⟨_, rfl⟩
  have hmemQn : ∀ q, q ∈ Qn ↔ q ≤ n ∧ q ∈ Q ∧ q ≠ q0 := by
    intro q
    rw [hQn, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℕ, Bn = ∏ q ∈ Qn, q := ⟨_, rfl⟩
  have hQnP : ∀ q ∈ Qn, q.Prime ∧ q ≠ 2 ∧ q ≠ q0 ∧ q ≤ n := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := (hmemQn q).1 hq
    exact ⟨(hQ q h2).1, (hQ q h2).2, h3, h1⟩
  have hBpos : 0 < Bn := by
    rw [hBn]; exact Finset.prod_pos fun q hq => (hQnP q hq).1.pos
  have hBdvd : ∀ q ∈ Qn, q ∣ Bn := by
    intro q hq; rw [hBn]; exact Finset.dvd_prod_of_mem _ hq
  have hq0odd : q0 % 2 = 1 := by
    rcases hq0P.1.eq_two_or_odd with h | h
    · exact absurd h hq0P.2
    · exact h
  have hcop : Nat.Coprime (2 * q0) Bn := by
    rw [hBn]
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hqp, hq2, hqq0, -⟩ := hQnP q hq
    rw [Nat.coprime_comm, hqp.coprime_iff_not_dvd]
    intro hd
    rcases (Nat.Prime.dvd_mul hqp).1 hd with h2 | h2
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2)
    · exact hqq0 ((Nat.prime_dvd_prime_iff_eq hqp hq0P.1).1 h2)
  have hcrt : ∃ a0 : ℕ, a0 ≡ q0 [MOD 2 * q0] ∧ a0 ≡ (y 1).toNat [MOD Bn] :=
    ⟨(Nat.chineseRemainder hcop q0 (y 1).toNat).1, (Nat.chineseRemainder hcop q0 (y 1).toNat).2⟩
  obtain ⟨a0, ha0a, ha0b⟩ := hcrt
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * q0 * Bn := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    rw [hM]; exact Nat.mul_pos (Nat.mul_pos two_pos hq0P.1.pos) hBpos
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Set ℕ, Q' = {q | q ∈ Q ∧ q ≠ q0 ∧ n < q} := ⟨_, rfl⟩
  have hmemQ' : ∀ q, q ∈ Q' ↔ q ∈ Q ∧ q ≠ q0 ∧ n < q := by
    intro q; rw [hQ']; rfl
  have hQ'Q : Q' ⊆ Q := fun q hq => ((hmemQ' q).1 hq).1
  have hQ'P : ∀ q ∈ Q', q.Prime := fun q hq => (hQ q ((hmemQ' q).1 hq).1).1
  have hQ'M : ∀ q ∈ Q', ¬ q ∣ M := by
    intro q hq hd
    obtain ⟨hqQ, hqq0, hnq⟩ := (hmemQ' q).1 hq
    obtain ⟨hqp, hq2⟩ := hQ q hqQ
    rw [hM] at hd
    rcases (Nat.Prime.dvd_mul hqp).1 hd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hqp).1 h1 with h2 | h2
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2)
      · exact hqq0 ((Nat.prime_dvd_prime_iff_eq hqp hq0P.1).1 h2)
    · rw [hBn] at h1
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 h1
      have h5 := (Nat.prime_dvd_prime_iff_eq hqp (hQnP r hr).1).1 hqr
      have h6 := (hQnP r hr).2.2.2
      omega
  have hsum' : Summable fun q : Q' => (1 : ℝ) / ((q : ℕ) : ℝ) := summable_subset hQ'Q hsum
  obtain ⟨Al, hAl⟩ : ∃ Al : Finset ℤ, Al = (Finset.Icc 1 n).image (fun i => x i + (a0 : ℤ)) := ⟨_, rfl⟩
  have hmemAl : ∀ i, 1 ≤ i → i ≤ n → x i + (a0 : ℤ) ∈ Al := by
    intro i h1 h2
    rw [hAl]; exact Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩
  have hAlcard : Al.card ≤ n := by
    rw [hAl]
    calc _ ≤ (Finset.Icc 1 n).card := card_image_le
      _ = n := by simp
  have hres : ∀ q ∈ Q', ∃ t : ℤ, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + M * t := by
    intro q hq
    refine exists_avoid (hQ'P q hq) (hQ'M q hq) Al ?_
    calc (Al.image fun α : ℤ => (α : ZMod q)).card ≤ Al.card := card_image_le
      _ ≤ n := hAlcard
      _ < q := ((hmemQ' q).1 hq).2.2
  obtain ⟨t, htB, ht⟩ := sieve_core M hMpos Al Q' hQ'P hQ'M hsum' hres (y (n - 1)).toNat
  refine ⟨(a0 : ℤ) + M * t, ?_⟩
  have ha0q : ((2 * q0 : ℕ) : ℤ) ∣ (q0 : ℤ) - a0 := (Nat.modEq_iff_dvd.1 ha0a)
  obtain ⟨k, hk⟩ := ha0q
  have hMt : (M : ℤ) = 2 * q0 * Bn := by rw [hM]; push_cast; ring
  have hy'form : (a0 : ℤ) + M * t = q0 * (1 - 2 * k + 2 * Bn * t) := by
    push_cast at hk
    rw [hMt]
    linear_combination -hk
  have hq0oddZ : Odd (q0 : ℤ) := by
    exact_mod_cast Nat.odd_iff.2 hq0odd
  have hy'odd : Odd ((a0 : ℤ) + M * t) := by
    rw [hy'form]
    exact hq0oddZ.mul ⟨-k + Bn * t, by ring⟩
  have htpos : (0 : ℤ) < t := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) htB)
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hMpos
  have ha0nn : (0 : ℤ) ≤ a0 := Int.natCast_nonneg a0
  have hty : (t : ℤ) ≤ (a0 : ℤ) + M * t := by nlinarith
  have hpos : 0 < (a0 : ℤ) + M * t := by linarith
  have hycong : ∀ q ∈ Q, q ≠ q0 → q ≤ n → ((a0 : ℤ) + M * t) ≡ y 1 [ZMOD q] := by
    intro q hqQ hqq0 hqn
    have hqQn : q ∈ Qn := (hmemQn q).2 ⟨hqn, hqQ, hqq0⟩
    have hqB : q ∣ Bn := hBdvd q hqQn
    have h3 : 3 ≤ q := by
      have := (hQ q hqQ).1.two_le
      have := (hQ q hqQ).2
      omega
    have hn2 : 1 < n := by omega
    have hy1 : 0 < y 1 := (hy 1 le_rfl hn2).2.1
    have h1 : ((a0 : ℤ)) ≡ ((y 1).toNat : ℤ) [ZMOD Bn] := by
      have := Nat.modEq_iff_dvd.1 ha0b
      exact Int.modEq_iff_dvd.2 this
    rw [Int.toNat_of_nonneg hy1.le] at h1
    have h2 : ((a0 : ℤ) + M * t) ≡ a0 [ZMOD Bn] :=
      Int.modEq_iff_dvd.2 ⟨-(2 * q0 * t), by rw [hMt]; ring⟩
    exact Int.ModEq.of_dvd (by exact_mod_cast hqB) (h2.trans h1)
  refine ⟨hy'odd, hpos, ?_, ?_, ?_, hycong⟩
  · rw [hy'form]; exact Dvd.intro _ rfl
  · intro hn2
    have h1 := Int.self_le_toNat (y (n - 1))
    have h2 : ((y (n - 1)).toNat : ℤ) < t := by exact_mod_cast htB
    linarith
  · intro i hi1 hin q hqQ hdvd
    by_cases hqq0 : q = q0
    · subst hqq0
      have hdy : (q : ℤ) ∣ (a0 : ℤ) + M * t := by rw [hy'form]; exact Dvd.intro _ rfl
      have : (q : ℤ) ∣ x i := (dvd_add_left hdy).1 hdvd
      exact (hx i hi1 hin).2.2 this
    · by_cases hqn : q ≤ n
      · have hcg := hycong q hqQ hqq0 hqn
        have hn2 : 1 < n := by
          have h3 : 3 ≤ q := by
            have := (hQ q hqQ).1.two_le
            have := (hQ q hqQ).2
            omega
          omega
        have h1 : x i + ((a0 : ℤ) + M * t) ≡ x i + y 1 [ZMOD q] := Int.ModEq.add_left _ hcg
        have h2 : (q : ℤ) ∣ x i + y 1 :=
          Int.modEq_zero_iff_dvd.1 (h1.symm.trans (Int.modEq_zero_iff_dvd.2 hdvd))
        exact hxy i 1 hi1 hin le_rfl hn2 q hqQ h2
      · have hqQ' : q ∈ Q' := (hmemQ' q).2 ⟨hqQ, hqq0, by omega⟩
        have := (ht _ (hmemAl i hi1 hin)).2 q hqQ'
        apply this
        have e : x i + (a0 : ℤ) + M * t = x i + ((a0 : ℤ) + M * t) := by ring
        rw [e]; exact hdvd

/-- The choice of `x_{n+1}`, given the new `y_n`. -/
theorem xstep (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (hq0 : q0 ∈ Q)
    (hsum : Summable fun q : Q => (1 : ℝ) / ((q : ℕ) : ℝ)) {n : ℕ} (hn : 1 ≤ n) (Y : ℕ → ℤ) (xn : ℤ)
    (hc : ∀ q ∈ Q, q ≠ q0 → ∀ j, 1 ≤ j → j ≤ n → q ≤ j → Y j ≡ Y 1 [ZMOD q])
    (h0 : ∀ j, 1 ≤ j → j ≤ n → (q0 : ℤ) ∣ Y j) :
    ∃ x' : ℤ, Even x' ∧ 0 < x' ∧ ¬ (q0 : ℤ) ∣ x' ∧ xn < x' ∧
      ∀ j, 1 ≤ j → j ≤ n → ∀ q ∈ Q, ¬ (q : ℤ) ∣ x' + Y j := by
  classical
  have hq0P := hQ q0 hq0
  obtain ⟨Al, hAl⟩ : ∃ Al : Finset ℤ, Al = (Finset.Icc 1 n).image Y := ⟨_, rfl⟩
  have hres : ∀ q ∈ Q, ∃ t : ℤ, ∀ α ∈ Al, ¬ (q : ℤ) ∣ α + (2 : ℕ) * t := by
    intro q hq
    obtain ⟨hqp, hq2⟩ := hQ q hq
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    refine exists_avoid hqp ?_ Al ?_
    · intro hd
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 hd)
    · rw [hAl]
      exact few_res hqp hq3 Y (fun hne j h1 h2 h3 => hc q hq hne j h1 h2 h3)
        (fun heq j h1 h2 => by subst heq; exact h0 j h1 h2) hn
  have hQ2 : ∀ q ∈ Q, ¬ q ∣ 2 := by
    intro q hq hd
    exact (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).1 hd)
  obtain ⟨t, htB, ht⟩ := sieve_core 2 two_pos Al Q (fun q hq => (hQ q hq).1) hQ2 hsum hres xn.toNat
  have htz : xn < 2 * (t : ℤ) := by
    have h1 := Int.self_le_toNat xn
    have h2 : (xn.toNat : ℤ) < t := by exact_mod_cast htB
    have : (0 : ℤ) ≤ t := Int.natCast_nonneg t
    linarith
  refine ⟨2 * (t : ℤ), ⟨t, by ring⟩, by linarith [Int.natCast_nonneg t, (by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) htB) : (0 : ℤ) < t)], ?_, htz, ?_⟩
  · intro hd
    have h1 := ht (Y 1) (by rw [hAl]; exact Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩, rfl⟩)
    have h2 := h1.2 q0 hq0
    apply h2
    have e : Y 1 + ((2 : ℕ) : ℤ) * t = Y 1 + 2 * t := by push_cast; ring
    rw [e]
    exact dvd_add (h0 1 le_rfl hn) hd
  · intro j hj1 hjn q hq
    have hmem : Y j ∈ Al := by rw [hAl]; exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hjn⟩, rfl⟩
    have := (ht (Y j) hmem).2 q hq
    intro hd
    apply this
    have e : Y j + ((2 : ℕ) : ℤ) * t = 2 * (t : ℤ) + Y j := by push_cast; ring
    rw [e]; exact hd

/-- One step of the construction: from the invariant at `n` to the invariant at `n + 1`. -/
theorem step (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (hq0 : q0 ∈ Q)
    (hsum : Summable fun q : Q => (1 : ℝ) / ((q : ℕ) : ℝ)) {n : ℕ} (hn : 1 ≤ n) {x y : ℕ → ℤ}
    (h : Inv Q q0 n x y) :
    ∃ y' x' : ℤ, Inv Q q0 (n + 1) (Function.update x (n + 1) x') (Function.update y n y') := by
  classical
  obtain ⟨y', hyodd, hypos, hyq0, hyprev, hypair, hycong⟩ := ystep hQ hq0 hsum hn h
  obtain ⟨hx, hy, hxy, hc, hxm, hym⟩ := h
  set Y : ℕ → ℤ := Function.update y n y' with hY
  have hYlt : ∀ j, j < n → Y j = y j := fun j hj => by simp [hY, Function.update_apply, hj.ne]
  have hYn : Y n = y' := by simp [hY]
  have hY1 : 2 ≤ n → Y 1 = y 1 := fun h2 => hYlt 1 (by omega)
  have hcY : ∀ q ∈ Q, q ≠ q0 → ∀ j, 1 ≤ j → j ≤ n → q ≤ j → Y j ≡ Y 1 [ZMOD q] := by
    intro q hq hqq0 j hj1 hjn hqj
    rcases Nat.lt_or_ge j n with hjlt | hjge
    · have hn2 : 2 ≤ n := by omega
      rw [hYlt j hjlt, hY1 hn2]
      exact hc q hq hqq0 j hj1 hjlt hqj
    · have hjn' : j = n := by omega
      subst hjn'
      have h3 : 3 ≤ q := by
        have := (hQ q hq).1.two_le
        have := (hQ q hq).2
        omega
      have hn2 : 2 ≤ j := by omega
      rw [hYn, hY1 hn2]
      exact hycong q hq hqq0 hqj
  have h0Y : ∀ j, 1 ≤ j → j ≤ n → (q0 : ℤ) ∣ Y j := by
    intro j hj1 hjn
    rcases Nat.lt_or_ge j n with hjlt | hjge
    · rw [hYlt j hjlt]; exact (hy j hj1 hjlt).2.2
    · have : j = n := by omega
      subst this; rw [hYn]; exact hyq0
  obtain ⟨x', hxe, hxp, hxq0, hxlt, hxpair⟩ := xstep hQ hq0 hsum hn Y (x n) hcY h0Y
  refine ⟨y', x', ?_⟩
  set X : ℕ → ℤ := Function.update x (n + 1) x' with hX
  have hXle : ∀ i, i ≤ n → X i = x i := fun i hi => by simp [hX, Function.update_apply]; omega
  have hXn1 : X (n + 1) = x' := by simp [hX]
  change Inv Q q0 (n + 1) X Y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hin
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · rw [hXle i (by omega)]; exact hx i hi1 (by omega)
    · have : i = n + 1 := by omega
      subst this; rw [hXn1]; exact ⟨hxe, hxp, hxq0⟩
  · intro j hj1 hjn
    rcases Nat.lt_or_ge j n with hlt | hge
    · rw [hYlt j hlt]; exact hy j hj1 hlt
    · have : j = n := by omega
      subst this; rw [hYn]; exact ⟨hyodd, hypos, hyq0⟩
  · intro i j hi1 hin hj1 hjn q hq
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · rw [hXle i (by omega)]
      rcases Nat.lt_or_ge j n with hjlt | hjge
      · rw [hYlt j hjlt]; exact hxy i j hi1 (by omega) hj1 hjlt q hq
      · have : j = n := by omega
        subst this; rw [hYn]; exact hypair i hi1 (by omega) q hq
    · have : i = n + 1 := by omega
      subst this; rw [hXn1]
      exact hxpair j hj1 (by omega) q hq
  · intro q hq hqq0 j hj1 hjn hqj
    exact hcY q hq hqq0 j hj1 (by omega) hqj
  · intro i hi1 hin
    rcases Nat.lt_or_ge i n with hlt | hge
    · rw [hXle i (by omega), hXle (i + 1) (by omega)]; exact hxm i hi1 hlt
    · have : i = n := by omega
      subst this; rw [hXle i le_rfl, hXn1]; exact hxlt
  · intro j hj1 hjn
    rcases Nat.lt_or_ge (j + 1) n with hlt | hge
    · rw [hYlt j (by omega), hYlt (j + 1) hlt]; exact hym j hj1 hlt
    · have hjn' : j + 1 = n := by omega
      have hjlt : j < n := by omega
      have h1 := hyprev (by omega)
      have e : n - 1 = j := by omega
      rw [e] at h1
      rw [hYlt j hjlt, hjn', hYn]
      exact h1

/-- The two infinite sequences of Theorem 3.12. -/
theorem seq_exists (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (hq0 : q0 ∈ Q)
    (hsum : Summable fun q : Q => (1 : ℝ) / ((q : ℕ) : ℝ)) :
    ∃ x y : ℕ → ℤ, (∀ i, 1 ≤ i → Even (x i) ∧ 0 < x i ∧ ¬ (q0 : ℤ) ∣ x i) ∧
      (∀ j, 1 ≤ j → Odd (y j) ∧ 0 < y j ∧ (q0 : ℤ) ∣ y j) ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → ∀ q ∈ Q, ¬ (q : ℤ) ∣ x i + y j) ∧
      (∀ i, 1 ≤ i → x i < x (i + 1)) ∧ (∀ j, 1 ≤ j → y j < y (j + 1)) := by
  classical
  have hq0P := hQ q0 hq0
  -- the base state
  let x0 : ℕ → ℤ := fun i => if i = 1 then 2 else 0
  let y0 : ℕ → ℤ := fun _ => 0
  have hbase : Inv Q q0 1 x0 y0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi1 hi
      have : i = 1 := by omega
      subst this
      refine ⟨⟨1, by simp [x0]⟩, by simp [x0], ?_⟩
      simp only [x0, if_true]
      intro hd
      have : q0 ∣ 2 := by exact_mod_cast hd
      exact hq0P.2 ((Nat.prime_dvd_prime_iff_eq hq0P.1 Nat.prime_two).1 this)
    · intro j hj1 hj; omega
    · intro i j hi1 hi hj1 hj; omega
    · intro q hq hqq0 j hj1 hj; omega
    · intro i hi1 hi; omega
    · intro j hj1 hj; omega
  let g : ℕ → (ℕ → ℤ) × (ℕ → ℤ) → ℤ × ℤ := fun n p =>
    if h : Inv Q q0 n p.1 p.2 ∧ 1 ≤ n then
      (Classical.choose (step hQ hq0 hsum h.2 h.1),
        Classical.choose (Classical.choose_spec (step hQ hq0 hsum h.2 h.1)))
    else (0, 0)
  have hg : ∀ n p, Inv Q q0 n p.1 p.2 → 1 ≤ n →
      Inv Q q0 (n + 1) (Function.update p.1 (n + 1) (g n p).2) (Function.update p.2 n (g n p).1) := by
    intro n p h1 h2
    have hh : Inv Q q0 n p.1 p.2 ∧ 1 ≤ n := ⟨h1, h2⟩
    simp only [g, dif_pos hh]
    exact Classical.choose_spec (Classical.choose_spec (step hQ hq0 hsum h2 h1))
  let F : ℕ → (ℕ → ℤ) × (ℕ → ℤ) := fun k =>
    Nat.rec (x0, y0) (fun k p => (Function.update p.1 (k + 2) (g (k + 1) p).2,
      Function.update p.2 (k + 1) (g (k + 1) p).1)) k
  have hF0 : F 0 = (x0, y0) := rfl
  have hFs : ∀ k, F (k + 1) = (Function.update (F k).1 (k + 2) (g (k + 1) (F k)).2,
      Function.update (F k).2 (k + 1) (g (k + 1) (F k)).1) := fun k => rfl
  have hInv : ∀ k, Inv Q q0 (k + 1) (F k).1 (F k).2 := by
    intro k
    induction k with
    | zero => rw [hF0]; exact hbase
    | succ k ih => rw [hFs]; exact hg (k + 1) (F k) ih (by omega)
  have consX : ∀ i m, 1 ≤ i → i - 1 ≤ m → (F m).1 i = (F (i - 1)).1 i := by
    intro i m hi hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [hFs m]
      simp only [Function.update_apply]
      rw [if_neg (by omega)]
      exact ih
  have consY : ∀ j m, j ≤ m → (F m).2 j = (F j).2 j := by
    intro j m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [hFs m]
      simp only [Function.update_apply]
      rw [if_neg (by omega)]
      exact ih
  refine ⟨fun i => (F (i - 1)).1 i, fun j => (F j).2 j, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (hInv (i - 1)).1 i hi (by omega)
  · intro j hj
    exact (hInv j).2.1 j hj (by omega)
  · intro i j hi hj q hq
    have hm := hInv (max (i - 1) j)
    have e1 := consX i (max (i - 1) j) hi (le_max_left _ _)
    have e2 := consY j (max (i - 1) j) (le_max_right _ _)
    simp only
    rw [← e1, ← e2]
    exact hm.2.2.1 i j hi (by omega) hj (by omega) q hq
  · intro i hi
    have hm := (hInv (i + 1)).2.2.2.2.1 i hi (by omega)
    have e1 := consX i (i + 1) hi (by omega)
    have e2 := consX (i + 1) (i + 1) (by omega) (by omega)
    show (F (i - 1)).1 i < (F (i + 1 - 1)).1 (i + 1)
    rw [← e1, ← e2]
    exact hm
  · intro j hj
    show (F j).2 j < (F (j + 1)).2 (j + 1)
    rw [← consY j (j + 1) (by omega)]
    exact (hInv (j + 1)).2.2.2.2.2 j hj (by omega)

end Construction

open PG.PrimesSix

/-- **Theorem 3.12 of PGseven.** Let `P` be a set of primes and `Q` the set of the odd primes not in `P`. If `Q`
is nonempty and `∑_{q ∈ Q} 1/q` converges, then `V_E` for `E ∪ {0} = 2ℤ ∪ T_P` is not the vicinity filter of a
pseudotopological group convergence on `ℤ`. -/
theorem qdiverges {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) {P : Set ℕ} {q0 : ℕ} (hq0 : q0.Prime)
    (hq02 : q0 ≠ 2) (hq0P : q0 ∉ P)
    (hsum : Summable fun q : {q : ℕ | q.Prime ∧ q ≠ 2 ∧ q ∉ P} => (1 : ℝ) / ((q : ℕ) : ℝ)) :
    ¬ CrossSix.IsVicinityOf Conv (EP P) := by
  classical
  set Q : Set ℕ := {q : ℕ | q.Prime ∧ q ≠ 2 ∧ q ∉ P} with hQdef
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => ⟨hq.1, hq.2.1⟩
  have hq0Q : q0 ∈ Q := ⟨hq0, hq02, hq0P⟩
  obtain ⟨x, y, hx, hy, hxy, hxm, hym⟩ := seq_exists hQ hq0Q hsum
  have hE0 : (0 : ℤ) ∉ EP P := fun h => h.1 rfl
  have hxinj : Function.Injective fun i : ℕ => x (i + 1) :=
    (strictMono_nat_of_lt_succ fun i => hxm (i + 1) (by omega)).injective
  have hyinj : Function.Injective fun j : ℕ => y (j + 1) :=
    (strictMono_nat_of_lt_succ fun j => hym (j + 1) (by omega)).injective
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF)
    (X := Set.range fun i : ℕ => x (i + 1)) (Y := Set.range fun j : ℕ => y (j + 1)) ?_ ?_
    (Set.infinite_range_of_injective hxinj) (Set.infinite_range_of_injective hyinj) ?_
  · rintro _ ⟨i, rfl⟩
    obtain ⟨he, hp, -⟩ := hx (i + 1) (by omega)
    exact ⟨hp.ne', Or.inl he⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨ho, hp, hd⟩ := hy (j + 1) (by omega)
    exact ⟨hp.ne', Or.inr ⟨ho, q0, hq0, hq0P, hd⟩⟩
  · rintro _ ⟨i, rfl⟩
    refine Set.Finite.subset (Set.finite_empty) ?_
    rintro _ ⟨⟨j, rfl⟩, hmem⟩
    exfalso
    obtain ⟨he, -, -⟩ := hx (i + 1) (by omega)
    obtain ⟨ho, -, -⟩ := hy (j + 1) (by omega)
    have hodd : Odd (x (i + 1) + y (j + 1)) := he.add_odd ho
    refine not_mem_EP (P := P) (s := x (i + 1) + y (j + 1)) hodd ?_ hmem
    intro p hp hpd
    by_contra hpP
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even (x (i + 1) + y (j + 1)) := by
        rcases even_iff_two_dvd.2 (by exact_mod_cast hpd) with h
        exact h
      exact (Int.not_even_iff_odd.2 hodd) this
    exact hxy (i + 1) (j + 1) (by omega) (by omega) p ⟨hp, hp2, hpP⟩ hpd

end SevenSieve
end PG
