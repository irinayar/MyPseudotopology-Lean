import LeanCheck.PVGThreeLevels
import LeanCheck.PVGThreeLevelCover

/-!
# PVGthree: the two covering quantifier orders

`KServes L K` uses manuscript tail index `K+1`: the size slack is `K+1`,
while the zero-based exponent indices satisfy `K ≤ k`. A forbidden equality
is written without truncated subtraction, so negative shifted places are retained.
This file is new; no supplied article Lean file is modified.
-/

open Filter Topology Set
open scoped Pointwise

set_option maxHeartbeats 1000000

namespace PVG
namespace Three
open Two Q95 Lac

/-- Exact tail serving from Theorem 4.23, with manuscript K represented by `K+1`. -/
def KServes (L : ℕ → ℕ) (K h n : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ p ∈ Q, p ≤ (n + 1) ^ 2 + (K + 1) ∧
    ∀ k m e : ℕ, K ≤ k → 1 ≤ e → e ≤ h → p + e ≤ (n + 1) ^ 2 →
      (m + 1) ^ 2 + p + e ≠ (n + 1) ^ 2 + L k

def KGood (L : ℕ → ℕ) (K h : ℕ) (Q : Finset ℕ) : Prop :=
  ∃ n, KServes L K h n Q

def SqueezeC (L : ℕ → ℕ) (K : ℕ) (h : ℕ → ℕ) : Prop :=
  LevelCondition L (KGood L K) h

lemma kServes_subset {L : ℕ → ℕ} {K h n : ℕ} {P Q : Finset ℕ}
    (hQ : Q ⊆ P) (hP : KServes L K h n P) : KServes L K h n Q :=
  fun p hp => hP p (hQ hp)

lemma kServes_tail_mono {L : ℕ → ℕ} {K K' h n : ℕ} {Q : Finset ℕ}
    (hK : K ≤ K') (hQ : KServes L K h n Q) : KServes L K' h n Q := by
  intro p hp
  obtain ⟨h1, h2⟩ := hQ p hp
  exact ⟨by omega, fun k m e hk he heh hep => h2 k m e (hK.trans hk) he heh hep⟩

lemma kServes_width_mono {L : ℕ → ℕ} {K h h' n : ℕ} {Q : Finset ℕ}
    (hh : h ≤ h') (hQ : KServes L K h' n Q) : KServes L K h n Q := by
  intro p hp
  obtain ⟨h1, h2⟩ := hQ p hp
  exact ⟨h1, fun k m e hk he heh hep => h2 k m e hk he (heh.trans hh) hep⟩

lemma kGood_subset {L : ℕ → ℕ} {K h : ℕ} {P Q : Finset ℕ}
    (hQ : Q ⊆ P) (hP : KGood L K h P) : KGood L K h Q := by
  obtain ⟨n, hn⟩ := hP
  exact ⟨n, kServes_subset hQ hn⟩

/-- Old serving implies tail serving once the set also avoids its own windows. -/
lemma kGood_zero_of_fine {L : ℕ → ℕ} {h : ℕ} {P : Finset ℕ}
    (hout : ∀ p ∈ P, Out L h p) (hf : Fine L h P) : KGood L 0 h P := by
  obtain ⟨n, hn, hserve⟩ := hf (P.sup id + h + 2)
  refine ⟨n, fun p hp => ?_⟩
  have hpmax : p ≤ P.sup id := Finset.le_sup (f := id) hp
  have hnsq : n ≤ (n + 1) ^ 2 := le_trans (Nat.le_succ n) (Nat.le_self_pow two_ne_zero _)
  refine ⟨by omega, fun k m e _ he heh hep heq => ?_⟩
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · have hs : (m + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn 2
    have hnexp : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  · subst m
    exact hout p hp k (by omega) (by omega)
  · have hs : (n + 1) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have heL : e ≤ L k := by omega
    exact hserve p hp k m (L k - e) hmn (by omega) (by omega) (by omega)

/-- Tail membership in A is unchanged by removal of a finite prefix. -/
lemma inA_tail_iff (δ t : ℕ → ℝ) (K : ℕ) (a : ℝ) :
    InA (fun k => δ (K + k)) t a ↔ InA δ t a := by
  constructor
  · intro ha ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ha ε hε)
    refine eventually_atTop.2 ⟨K + M, fun k hk n => ?_⟩
    have h1 : M ≤ k - K := by omega
    have h2 : K + (k - K) = k := by omega
    simpa only [h2] using hM (k - K) h1 n
  · intro ha ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ha ε hε)
    exact eventually_atTop.2 ⟨M, fun k hk n => hM (K + k) (by omega) n⟩

/-- Each bad-position set of a coefficient is eventually served using the full tail. -/
lemma kGood_badPositions (L : ℕ → ℕ) (h : ℕ → ℕ) (P : ℕ → Finset ℕ)
    (a : ℝ) (ha : InA (dyseq L) sT a) (r : ℕ) :
    ∀ᶠ c in atTop, ∀ n, KGood L c (h (r + 2)) (badPositions P (a * sT n) (r + 1) c) := by
  classical
  let H := h (r + 2)
  let θ : ℝ := ((4 : ℝ) ^ (r + 2))⁻¹
  have hθ : 0 < θ := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ha (θ / 2 ^ (H + 1)) (by positivity))
  obtain ⟨c1, hc1⟩ := pow_unbounded_of_one_lt (|a| / θ) (one_lt_two (α := ℝ))
  refine eventually_atTop.2 ⟨K + c1, fun c hc n => ?_⟩
  refine ⟨n, fun p hp => ?_⟩
  obtain ⟨hpP, hpθ⟩ := Finset.mem_filter.1 hp
  change θ ≤ dint (a * sT n / 2 ^ (p + 1)) at hpθ
  have hsT : sT n = (2 : ℝ) ^ ((n + 1) ^ 2) := rfl
  refine ⟨?_, fun k m e hk he heH hep heq => ?_⟩
  · by_contra hcon
    have h1 : dint (a * sT n / 2 ^ (p + 1)) < θ := by
      refine lt_of_le_of_lt (dint_le_abs _) ?_
      rw [abs_div, abs_mul, hsT, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((n + 1) ^ 2)),
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (p + 1)), div_lt_iff₀ (by positivity)]
      have h2 : |a| < θ * 2 ^ c1 := by
        rw [div_lt_iff₀ hθ] at hc1
        linarith
      have h3 : (2 : ℝ) ^ c1 * 2 ^ ((n + 1) ^ 2) ≤ 2 ^ (p + 1) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ one_le_two (by omega)
      calc |a| * 2 ^ ((n + 1) ^ 2) < θ * 2 ^ c1 * 2 ^ ((n + 1) ^ 2) :=
            mul_lt_mul_of_pos_right h2 (by positivity)
        _ = θ * (2 ^ c1 * 2 ^ ((n + 1) ^ 2)) := by ring
        _ ≤ θ * 2 ^ (p + 1) := mul_le_mul_of_nonneg_left h3 hθ.le
    exact (not_le.2 h1) hpθ
  · have hm := hK k (by omega) m
    have hsm : sT m = (2 : ℝ) ^ ((m + 1) ^ 2) := rfl
    have heq' : (e - 1) + (m + 1) ^ 2 + (p + 1) = (n + 1) ^ 2 + L k := by omega
    have e1 : a * sT n / 2 ^ (p + 1) =
        ((2 ^ (e - 1) : ℕ) : ℝ) * (a * dyseq L k * sT m) := by
      rw [hsT, hsm]
      unfold dyseq
      push_cast
      rw [div_eq_iff (by positivity)]
      have he2 : (2 : ℝ) ^ (e - 1) * 2 ^ ((m + 1) ^ 2) * 2 ^ (p + 1) =
          2 ^ ((n + 1) ^ 2) * 2 ^ L k := by
        rw [← pow_add, ← pow_add, ← pow_add, heq']
      field_simp
      linear_combination (-a) * he2
    have hsmall : dint (a * sT n / 2 ^ (p + 1)) < θ := by
      rw [e1]
      refine lt_of_le_of_lt (dint_nat_mul_le _ _) ?_
      have hepow : ((2 ^ (e - 1) : ℕ) : ℝ) ≤ 2 ^ H := by
        push_cast
        exact pow_le_pow_right₀ one_le_two (by omega)
      refine lt_of_le_of_lt (mul_le_mul hepow hm (by unfold dint; exact norm_nonneg _) (by positivity)) ?_
      have he2 : (2 : ℝ) ^ H * (θ / 2 ^ (H + 1)) = θ / 2 := by
        rw [pow_succ]
        field_simp
      rw [he2]
      linarith
    exact (not_le.2 hsmall) hpθ

/-- Finite covers of sums over served places, uniformly at sufficiently large widths. -/
lemma kGood_uniform (L : ℕ → ℕ)
    (hdy : ∀ z j : ℕ, InA (dyseq L) sT ((z : ℝ) / 2 ^ j))
    (K : ℕ) (N : Filter ℝ)
    (hhalf : ∀ W ∈ N, ∃ V ∈ N, (∀ x ∈ V, -x ∈ V) ∧ ∀ x ∈ V, ∀ y ∈ V, x + y ∈ W)
    (heu : euclidNhds 0 ≤ N)
    (htb : ∀ a, InA (dyseq L) sT a → Tb N (dil a Sset))
    (U : Set ℝ) (hU : U ∈ N) :
    ∃ h0 : ℕ, ∀ h, h0 ≤ h → ∃ F : Finset ℝ, ∀ Q : Finset ℕ,
      KGood L K h Q → ∃ f ∈ F, (∑ p ∈ Q, (2 : ℝ) ^ p) - f ∈ U := by
  classical
  obtain ⟨V, hV, _, hVV⟩ := hhalf U hU
  have htb' : ∀ a, InA (fun k => dyseq L (K + k)) sT a → Tb N (dil a Sset) :=
    fun a ha => htb a ((inA_tail_iff _ _ K a).1 ha)
  obtain ⟨η, hη, F0, hF0⟩ := unif (fun k => dyseq L (K + k)) sT Sset N hhalf heu htb' V hV
  obtain ⟨h0, hh0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < η / 4 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div, inv_pow] at hh0
  refine ⟨h0, fun h hh => ?_⟩
  have hhη : ((2 : ℝ) ^ h)⁻¹ ≤ η / 4 :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hh)).trans hh0.le
  have hnet : ∀ z : ℕ, ∃ E : Finset ℝ, ∀ s ∈ Sset,
      ∃ f ∈ E, (z : ℝ) / 2 ^ h * s - f ∈ V := by
    intro z
    obtain ⟨E, hE⟩ := htb _ (hdy z h) V hV
    exact ⟨E, fun s hs => hE _ ⟨s, hs, rfl⟩⟩
  choose E hE using hnet
  let Eall := (Finset.range (2 ^ (h + K + 2))).biUnion E
  refine ⟨(F0 ×ˢ Eall).image (fun f => f.1 + f.2), fun Q hQ => ?_⟩
  obtain ⟨n, hn⟩ := hQ
  let e := (n + 1) ^ 2
  let Qlo := Q.filter fun p => p + h ≤ e
  let Qhi := Q.filter fun p => ¬ p + h ≤ e
  let y : ℝ := ∑ p ∈ Qlo, (2 : ℝ) ^ p
  have he : sT n = (2 : ℝ) ^ e := rfl
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hysmall : y / 2 ^ e ≤ 2 * ((2 : ℝ) ^ h)⁻¹ := by
    rcases Qlo.eq_empty_or_nonempty with hnil | ⟨p0, hp0⟩
    · simp [y, hnil]
    have hhe : h ≤ e := by have := (Finset.mem_filter.1 hp0).2; omega
    have hsum : ∑ p ∈ Qlo, 2 ^ p < 2 ^ (e - h + 1) :=
      Nat.geomSum_lt le_rfl fun p hp => by have := (Finset.mem_filter.1 hp).2; omega
    have hy : y ≤ 2 ^ (e - h + 1) := by
      dsimp only [y]
      exact_mod_cast hsum.le
    rw [div_le_iff₀ (by positivity)]
    refine hy.trans (le_of_eq ?_)
    have e1 : (2 : ℝ) ^ e = 2 ^ (e - h) * 2 ^ h := by rw [← pow_add, Nat.sub_add_cancel hhe]
    rw [e1, pow_succ]
    field_simp
  have hbA : InA (fun k => dyseq L (K + k)) sT (y / 2 ^ e) := by
    apply (inA_tail_iff _ _ K _).2
    have hb := hdy (∑ p ∈ Qlo, 2 ^ p) e
    push_cast at hb
    exact hb
  have hbabs : |y / 2 ^ e| ≤ η := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hbnorm : ∀ k m, dint (y / 2 ^ e * dyseq L (K + k) * sT m) ≤ η := by
    intro k m
    let M := (m + 1) ^ 2
    have hsM : sT m = (2 : ℝ) ^ M := rfl
    have hform : y / 2 ^ e * dyseq L (K + k) * sT m =
        (∑ q ∈ Qlo.image (fun p => p + M), (2 : ℝ) ^ q) / 2 ^ (e + L (K + k)) := by
      rw [Finset.sum_image (fun a _ b _ hab => Nat.add_right_cancel hab)]
      simp only [pow_add]
      rw [← Finset.sum_mul, show (∑ p ∈ Qlo, (2 : ℝ) ^ p) = y from rfl, hsM]
      unfold dyseq
      field_simp
    rw [hform]
    refine (dint_sum_pow _ (e + L (K + k)) h fun q hq => ?_).trans (by linarith)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    by_contra hcon
    push_neg at hcon
    have hlo := (Finset.mem_filter.1 hp).2
    have hpQ := (Finset.mem_filter.1 hp).1
    let d := e + L (K + k) - (p + M)
    have hd1 : 1 ≤ d := by dsimp [d]; omega
    have hdh : d ≤ h := by dsimp [d]; omega
    have hpd : p + d ≤ e := by omega
    apply (hn p hpQ).2 (K + k) m d (by omega) hd1 hdh hpd
    dsimp [M, d, e] at *
    omega
  have hsS : sT n ∈ Sset := by simpa using sign_mem_Sset (c := 1) (by simp) n
  obtain ⟨f0, hf0, hyf⟩ := hF0 _ hbA hbabs hbnorm _ hsS
  have hycancel : y / 2 ^ e * sT n = y := by rw [he]; field_simp
  rw [hycancel] at hyf
  let R := Qhi.image fun p => p + h - e
  let z : ℕ := ∑ r ∈ R, 2 ^ r
  have hzbound : z < 2 ^ (h + K + 2) := by
    apply Nat.geomSum_lt le_rfl
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    have hpQ := (Finset.mem_filter.1 hp).1
    have hphi := (Finset.mem_filter.1 hp).2
    have hbound := (hn p hpQ).1
    change p ≤ e + (K + 1) at hbound
    omega
  have hhi_eq : (∑ p ∈ Qhi, (2 : ℝ) ^ p) = (z : ℝ) / 2 ^ h * sT n := by
    dsimp [z]
    push_cast
    rw [Finset.sum_image (fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      omega)]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_filter.1 hp).2
    have heq : p + h - e + e = p + h := by omega
    rw [he, div_mul_eq_mul_div, ← pow_add, heq, pow_add]
    field_simp
  obtain ⟨f1, hf1, hhif⟩ := hE z _ hsS
  rw [← hhi_eq] at hhif
  have hf1all : f1 ∈ Eall := Finset.mem_biUnion.2 ⟨z, Finset.mem_range.2 hzbound, hf1⟩
  refine ⟨f0 + f1, Finset.mem_image.2 ⟨(f0, f1), Finset.mem_product.2 ⟨hf0, hf1all⟩, rfl⟩, ?_⟩
  have hsplit : (∑ p ∈ Q, (2 : ℝ) ^ p) = y + ∑ p ∈ Qhi, (2 : ℝ) ^ p := by
    exact (Finset.sum_filter_add_sum_filter_not Q (fun p => p + h ≤ e) (fun p => (2 : ℝ) ^ p)).symm
  rw [hsplit]
  have hform : y + (∑ p ∈ Qhi, (2 : ℝ) ^ p) - (f0 + f1) =
      (y - f0) + ((∑ p ∈ Qhi, (2 : ℝ) ^ p) - f1) := by ring
  rw [hform]
  exact hVV _ hyf _ hhif

/-- **Theorem 4.23(a).** A single tail works for all admissible width sequences. -/
theorem squeeze_sufficient (L : ℕ → ℕ) (hL : StrictMono L)
    (hdy : ∀ z j : ℕ, InA (dyseq L) sT ((z : ℝ) / 2 ^ j))
    (hfixed : ∃ K, ∀ h, UnboundedWidths h → SqueezeC L K h) : Rig (dyseq L) := by
  obtain ⟨K, hK⟩ := hfixed
  intro γ hg heu htb W hW
  have hhalf := group_half γ hg
  refine level_condition_filter L hL (KGood L K) ?_ ?_ hK
    (@nhds ℝ γ 0) hhalf heu ?_ W hW
  · intro h
    exact ⟨0, by simp [KServes]⟩
  · intro h Q Q' hsub hQ
    exact kGood_subset hsub hQ
  · intro V hV
    exact kGood_uniform L hdy K (@nhds ℝ γ 0) hhalf heu htb V hV

/-- The qualified comparison in line 448: the old level condition uses tail one. -/
lemma squeezeC_zero_of_levels (L : ℕ → ℕ) (h : ℕ → ℕ) (hm : Monotone h)
    (hc : LevelCondition L (Fine L) h) : SqueezeC L 0 h := by
  classical
  obtain ⟨I, hI, p1, hcover⟩ := hc
  refine ⟨I, hI, p1, fun P hP hout => ?_⟩
  obtain ⟨E, hg, hcard, hcov⟩ := hcover P hP hout
  refine ⟨fun i => (E i).image (fun e => e ∩ P), ?_, ?_, ?_⟩
  · intro i e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hi, hiI, hf⟩ := hg i e0 he0
    refine ⟨hi, hiI, kGood_zero_of_fine (fun p hp => ?_) ?_⟩
    · exact out_width_mono (hm hiI) (hout p (Finset.mem_inter.1 hp).2)
    · intro N0
      obtain ⟨n, hn, hnf⟩ := hf N0
      exact ⟨n, hn, fun p hp => hnf p (Finset.mem_inter.1 hp).1⟩
  · intro i
    exact (Finset.card_image_le).trans (hcard i)
  · intro p hp
    obtain ⟨i, e, he, hpe⟩ := hcov p hp
    exact ⟨i, e ∩ P, Finset.mem_image_of_mem _ he, Finset.mem_inter.2 ⟨hpe, hp⟩⟩

/-- **Theorem 4.20.** The full earlier level criterion, including bounded widths. -/
theorem rig_of_levels (L : ℕ → ℕ) (hL : StrictMono L)
    (hdy : ∀ z j : ℕ, InA (dyseq L) sT ((z : ℝ) / 2 ^ j))
    (hc : ∀ h : ℕ → ℕ, Monotone h → (∀ i, 1 ≤ h i) →
      LevelCondition L (Fine L) h) : Rig (dyseq L) := by
  apply squeeze_sufficient L hL hdy
  refine ⟨0, fun h hh => ?_⟩
  exact squeezeC_zero_of_levels L h hh.1 (hc h hh.1 hh.2.1)

/-- Failure at every tail yields a separated finite obstruction at every level. -/
lemma squeeze_failure_block (L : ℕ → ℕ) (h : ℕ → ℕ)
    (hfail : ∀ K, ¬ SqueezeC L K h) (c B : ℕ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, B ≤ p) ∧ (∀ p ∈ P, Out L (h (c + 1)) p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p < q → p + 2 ≤ q) ∧
      ¬ LevelCov (fun i => KGood L c (h (i + 1))) 0 c P := by
  classical
  have hn := hfail c
  unfold SqueezeC LevelCondition at hn
  push_neg at hn
  obtain ⟨P, hP, hout, hnoc⟩ := hn (c + 1) (by omega) B
  let E := P.filter fun p => p % 2 = 0
  let O := P.filter fun p => ¬ p % 2 = 0
  have hEO : E ∪ O = P := Finset.filter_union_filter_not_eq _ _
  by_cases hE : LevelCov (fun i => KGood L c (h (i + 1))) 0 c E
  · refine ⟨O, fun p hp => hP p (Finset.mem_filter.1 hp).1,
      fun p hp => hout p (Finset.mem_filter.1 hp).1, ?_, ?_⟩
    · intro p hp q hq hpq
      have hp2 := (Finset.mem_filter.1 hp).2
      have hq2 := (Finset.mem_filter.1 hq).2
      omega
    · intro hO
      have hb := levelCov_merge_shift (good := fun i => KGood L c (h i)) hE hO
      rw [hEO] at hb
      exact hnoc hb
  · refine ⟨E, fun p hp => hP p (Finset.mem_filter.1 hp).1,
      fun p hp => hout p (Finset.mem_filter.1 hp).1, ?_, hE⟩
    intro p hp q hq hpq
    have hp2 := (Finset.mem_filter.1 hp).2
    have hq2 := (Finset.mem_filter.1 hq).2
    omega

/-- **Theorem 4.23(b).** Rigidity implies the width-first covering order.
No dyadic-coefficient hypothesis is required. -/
theorem squeeze_necessary (L : ℕ → ℕ) (hrig : Rig (dyseq L))
    (h : ℕ → ℕ) (hh : UnboundedWidths h) : ∃ K, SqueezeC L K h := by
  classical
  by_contra hn
  have hfail : ∀ K, ¬ SqueezeC L K h := by simpa only [not_exists] using hn
  have hblocks := squeeze_failure_block L h hfail
  choose pick hlow hout hsep hnoc using hblocks
  let g : ℕ → Finset ℕ := fun n => Nat.rec ∅
    (fun n G => G ∪ pick n (G.sup id + 2)) n
  have hg : ∀ n, g (n + 1) = g n ∪ pick n ((g n).sup id + 2) := fun n => rfl
  let P : ℕ → Finset ℕ := fun c => pick c ((g c).sup id + 2)
  have hmono : Monotone g := monotone_nat_of_le_succ fun n => by
    rw [hg]
    exact Finset.subset_union_left
  have hmem : ∀ c d, c < d → P c ⊆ g d := by
    intro c d hcd
    have hu : P c ⊆ g (c + 1) := by
      rw [hg]
      exact Finset.subset_union_right
    exact hu.trans (hmono (Nat.succ_le_of_lt hcd))
  have hseparate : ∀ c d, c < d → ∀ p ∈ P c, ∀ q ∈ P d, p + 2 ≤ q := by
    intro c d hcd p hp q hq
    have hp' : p ≤ (g d).sup id := Finset.le_sup (f := id) (hmem c d hcd hp)
    have hq' := hlow d ((g d).sup id + 2) q hq
    omega
  have hsep' : ∀ c d, ∀ p ∈ P c, ∀ q ∈ P d, p < q → p + 2 ≤ q := by
    intro c d p hp q hq hpq
    rcases lt_trichotomy c d with hcd | hcd | hcd
    · exact hseparate c d hcd p hp q hq
    · subst d
      exact hsep c ((g c).sup id + 2) p hp q hq hpq
    · have hqp := hseparate d c hcd q hq p hp
      omega
  have hinc : ∀ c d, c < d → ∀ p ∈ P c, ∀ q ∈ P d, p < q := by
    intro c d hcd p hp q hq
    have := hseparate c d hcd p hp q hq
    omega
  have hout' : ∀ w, ∀ᶠ c in atTop, ∀ p ∈ P c, Out L w p := by
    intro w
    have hw : ∀ᶠ c in atTop, w ≤ h c := (tendsto_atTop.1 hh.2.2) w
    filter_upwards [hw] with c hc p hp
    exact out_width_mono (hc.trans (hh.1 (Nat.le_succ c))) (hout c ((g c).sup id + 2) p hp)
  have hnoc' : ∀ᶠ c in atTop, ¬ LevelCov (fun i => KGood L c (h (i + 1))) 0 c (P c) :=
    Eventually.of_forall fun c => hnoc c ((g c).sup id + 2)
  have hgood : ∀ a, InA (dyseq L) sT a → ∀ r,
      ∀ᶠ c in atTop, ∀ n, KGood L c (h (r + 1 + 1)) (badPositions P (a * sT n) (r + 1) c) := by
    intro a ha r
    simpa [Nat.add_assoc] using kGood_badPositions L h P a ha r
  exact not_rig_of_level_scheme L P (fun c i => KGood L c (h (i + 1)))
    hsep' hinc hout' hnoc' hgood hrig

end Three
end PVG
