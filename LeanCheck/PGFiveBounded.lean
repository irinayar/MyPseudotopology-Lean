import Mathlib
import LeanCheck.PGFiveUnbounded

/-!
# PGfive: bounded exponent and the classification (Lean check)

`G` is a countable abelian group and `bG` the group of all additive maps from its abstract character group to
the circle.

* `nodense` : if `n G` is finite and not zero, no dense subgroup of `bG` meets `G` only in `0`;
* `bounded` : if `G` is infinite, of bounded exponent, and every `n G` is zero or infinite, there are distinct
  `t k` such that for different free ultrafilters `p j` and points `x j` there is a countable dense `M` which
  meets `G` only in `0` and whose adherence of a set of terms is computed exactly;
* `classification` : for a countably infinite `G` there is a countable dense `M` meeting `G` only in `0`
  exactly when every `n G` is zero or infinite, and then one with three different filters and long chains.

The proof of `bounded` uses no structure theorem: with `N` the exponent, `G` contains a copy of the direct sum
of countably many `ZMod N`, which is a direct summand.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise
open PG PG.BelowFive PG.UnboundedFive
open PG.ElementaryFive (second_strict)

namespace PG
namespace BoundedFive

variable {G : Type} [AddCommGroup G]

/-! ### No dense subgroup when some `n G` is finite and not zero -/

theorem dense_range_e : DenseRange (e : G → bG G) := by
  have h : Dense (((e : G →+ bG G).range : AddSubgroup (bG G)) : Set (bG G)) := by
    refine dense_of_ann _ fun χ hχ => ?_
    refine AddMonoidHom.ext fun g => ?_
    exact hχ (e g) ⟨g, rfl⟩
  exact h

theorem nodense (n : ℕ) (hf : (range fun g : G => n • g).Finite) (hz : ∃ g : G, n • g ≠ 0)
    (M : AddSubgroup (bG G)) (hd : Dense (M : Set (bG G))) (hM : ∀ g : G, (e g : bG G) ∈ M → g = 0) :
    False := by
  set F : Set (bG G) := (e : G → bG G) '' (range fun g : G => n • g) with hF
  have Ff : F.Finite := hf.image _
  have cont : Continuous fun y : bG G => n • y := continuous_nsmul n
  have all : ∀ y : bG G, n • y ∈ F := by
    intro y
    have h1 : closure (range (e : G → bG G)) ⊆ (fun y : bG G => n • y) ⁻¹' F := by
      refine closure_minimal ?_ (Ff.isClosed.preimage cont)
      rintro _ ⟨g, rfl⟩
      exact ⟨n • g, ⟨g, rfl⟩, map_nsmul (e : G →+ bG G) n g⟩
    exact h1 (dense_range_e y)
  obtain ⟨g, hg⟩ := hz
  have h1 : n • (e g : bG G) ∈ closure ((fun y : bG G => n • y) '' (M : Set (bG G))) :=
    image_closure_subset_closure_image cont ⟨_, hd _, rfl⟩
  have h2 : (fun y : bG G => n • y) '' (M : Set (bG G)) ⊆ F ∩ (M : Set (bG G)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨all y, M.nsmul_mem hy n⟩
  have h3 := closure_minimal h2 (Ff.inter_of_left _).isClosed h1
  have h4 : (e (n • g) : bG G) ∈ M := by
    rw [map_nsmul]
    exact h3.2
  exact hg (hM _ h4)

/-! ### Independent elements of order `N` -/

theorem exists_independent (N : ℕ) (N0 : 0 < N) (hN : ∀ g : G, N • g = 0)
    (big : ∀ p : ℕ, p.Prime → p ∣ N → (range fun g : G => (N / p) • g).Infinite) (F : Set G) (hF : F.Finite)
    (S : AddSubgroup G) (hS : (S : Set G) = F) : ∃ y : G, ∀ m : ℕ, m • y ∈ S → N ∣ m := by
  classical
  have out : ∀ p ∈ N.primeFactors, ∃ y : G, (N / p) • y ∉ S := by
    intro p hp
    obtain ⟨hp1, hp2, _⟩ := Nat.mem_primeFactors.1 hp
    obtain ⟨_, ⟨y, rfl⟩, hz⟩ := (big p hp1 hp2).exists_notMem_finite hF
    exact ⟨y, by rwa [← SetLike.mem_coe, hS]⟩
  have out' : ∀ p : ℕ, ∃ y : G, p ∈ N.primeFactors → (N / p) • y ∉ S := by
    intro p
    by_cases hp : p ∈ N.primeFactors
    · obtain ⟨y, hy⟩ := out p hp
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose y hy using out'
  let pw : ℕ → ℕ := fun p => p ^ N.factorization p
  have pwd : ∀ p, pw p ∣ N := fun p => Nat.ordProj_dvd N p
  have cop : ∀ p ∈ N.primeFactors, Nat.Coprime (pw p) (N / pw p) := by
    intro p hp
    have hp1 := (Nat.mem_primeFactors.1 hp).1
    exact (Nat.coprime_ordCompl hp1 N0.ne').pow_left _
  have idem : ∀ p : ℕ, ∃ k : ℕ, p ∈ N.primeFactors → k ≡ 1 [MOD pw p] ∧ N / pw p ∣ k := by
    intro p
    by_cases hp : p ∈ N.primeFactors
    · obtain ⟨k, h1, h2⟩ := Nat.chineseRemainder (cop p hp) 1 0
      exact ⟨k, fun _ => ⟨h1, Nat.modEq_zero_iff_dvd.1 h2⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose c hc using idem
  set z : G := ∑ q ∈ N.primeFactors, c q • y q with hz
  have red : ∀ a b : ℕ, a ≡ b [MOD N] → ∀ g : G, a • g = b • g := by
    intro a b h g
    have h1 : addOrderOf g ∣ N := addOrderOf_dvd_of_nsmul_eq_zero (hN g)
    exact nsmul_eq_nsmul_iff_modEq.2 (h.of_dvd h1)
  have key : ∀ p ∈ N.primeFactors, (N / p) • z = (N / p) • y p := by
    intro p hp
    obtain ⟨hp1, hp2, _⟩ := Nat.mem_primeFactors.1 hp
    have vpos : 0 < N.factorization p := hp1.factorization_pos_of_dvd N0.ne' hp2
    rw [hz, Finset.smul_sum, Finset.sum_eq_single p]
    · rw [smul_smul]
      refine red _ _ ?_ _
      have h1 : N / p * pw p = N * p ^ (N.factorization p - 1) := by
        have h2 : pw p = p * p ^ (N.factorization p - 1) := by
          show p ^ N.factorization p = _
          rw [← pow_succ']
          congr 1
          omega
        rw [h2, ← mul_assoc, Nat.div_mul_cancel hp2]
      have h3 : N / p * c p ≡ N / p * 1 [MOD N / p * pw p] := Nat.ModEq.mul_left' _ (hc p hp).1
      rw [mul_one] at h3
      exact h3.of_dvd (h1 ▸ dvd_mul_right _ _)
    · intro q hq hne
      obtain ⟨hq1, hq2, _⟩ := Nat.mem_primeFactors.1 hq
      have h1 : pw q ∣ N / p := by
        have h2 : Nat.Coprime (pw q) p :=
          ((Nat.coprime_primes hq1 hp1).2 hne).pow_left _
        have h3 : pw q ∣ p * (N / p) := by
          rw [Nat.mul_div_cancel' hp2]
          exact pwd q
        exact h2.dvd_of_dvd_mul_left h3
      have h4 : N ∣ N / p * c q := by
        have h5 := mul_dvd_mul h1 (hc q hq).2
        rwa [Nat.mul_div_cancel' (pwd q)] at h5
      rw [smul_smul]
      have h6 := red (N / p * c q) 0 (Nat.modEq_zero_iff_dvd.2 h4) (y q)
      rwa [zero_smul] at h6
    · intro h
      exact absurd hp h
  refine ⟨z, fun m hm => ?_⟩
  set d := Nat.gcd m N with hd
  have dS : d • z ∈ S := by
    have h1 : (d : ℤ) • z = Nat.gcdA m N • (m • z) := by
      have h2 : (d : ℤ) = m * Nat.gcdA m N + N * Nat.gcdB m N := Nat.gcd_eq_gcd_ab m N
      rw [h2, add_smul, mul_comm (m : ℤ), mul_smul, natCast_zsmul, mul_comm (N : ℤ), mul_smul,
        natCast_zsmul z N, hN, smul_zero, add_zero]
    rw [natCast_zsmul] at h1
    rw [h1]
    exact S.zsmul_mem hm _
  have dN : d ∣ N := Nat.gcd_dvd_right m N
  by_cases hdN : d = N
  · rw [← hdN]
    exact Nat.gcd_dvd_left m N
  · exfalso
    obtain ⟨k, hk⟩ := dN
    have k1 : k ≠ 1 := fun h => hdN (by rw [hk, h, mul_one])
    set p := k.minFac with hpdef
    have pp : p.Prime := Nat.minFac_prime k1
    have pk : p ∣ k := Nat.minFac_dvd k
    have pN : p ∣ N := hk ▸ dvd_mul_of_dvd_right pk d
    have pmem : p ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨pp, pN, N0.ne'⟩
    have h1 : (N / p) • z ∈ S := by
      have h2 : N / p = k / p * d := by
        rw [hk, Nat.mul_div_assoc d pk, mul_comm]
      rw [h2, mul_smul]
      exact S.nsmul_mem dS _
    rw [key p pmem] at h1
    exact hy p pmem h1

theorem exists_embedding (N : ℕ) (N1 : 1 < N) (hN : ∀ g : G, N • g = 0)
    (big : ∀ p : ℕ, p.Prime → p ∣ N → (range fun g : G => (N / p) • g).Infinite) :
    ∃ ι : (ℕ →₀ ZMod N) →+ G, Function.Injective ι := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  have tor : ∀ g : G, IsOfFinAddOrder g := fun g =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, hN g⟩
  let Fin' : AddSubgroup G → Prop := fun S => (S : Set G).Finite
  have bot : Fin' ⊥ := by
    show ((⊥ : AddSubgroup G) : Set G).Finite
    rw [AddSubgroup.coe_bot]
    exact finite_singleton _
  have sup : ∀ (S : AddSubgroup G) (a : G), Fin' S → Fin' (S ⊔ AddSubgroup.zmultiples a) := by
    intro S a hS
    show ((S ⊔ AddSubgroup.zmultiples a : AddSubgroup G) : Set G).Finite
    rw [AddSubgroup.add_normal]
    exact hS.add (tor a).finite_zmultiples
  have pick : ∀ S : AddSubgroup G, Fin' S → ∃ y : G, ∀ m : ℕ, m • y ∈ S → N ∣ m := fun S hS =>
    exists_independent N (by omega) hN big _ hS S rfl
  let S : ℕ → {S : AddSubgroup G // Fin' S} := fun n =>
    Nat.rec (motive := fun _ => {S : AddSubgroup G // Fin' S}) ⟨⊥, bot⟩
      (fun _ F => ⟨F.1 ⊔ AddSubgroup.zmultiples (pick F.1 F.2).choose, sup _ _ F.2⟩) n
  let y : ℕ → G := fun k => (pick (S k).1 (S k).2).choose
  have Ss : ∀ k, (S (k + 1)).1 = (S k).1 ⊔ AddSubgroup.zmultiples (y k) := fun _ => rfl
  have yind : ∀ k m, m • y k ∈ (S k).1 → N ∣ m := fun k => (pick (S k).1 (S k).2).choose_spec
  have Smono : Monotone fun k => (S k).1 := monotone_nat_of_le_succ fun k => by
    rw [Ss]
    exact le_sup_left
  have yS : ∀ k, y k ∈ (S (k + 1)).1 := fun k => by
    rw [Ss]
    exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
  have zm : ∀ k, zmultiplesHom G (y k) (N : ℤ) = 0 := fun k => by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact hN _
  let f : ℕ → ZMod N →+ G := fun k => ZMod.lift N ⟨zmultiplesHom G (y k), zm k⟩
  have fval : ∀ k (a : ZMod N), f k a = a.val • y k := by
    intro k a
    have h1 : f k (((a.val : ℕ) : ℤ) : ZMod N) = zmultiplesHom G (y k) (a.val : ℤ) := ZMod.lift_coe _ _ _
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, zmultiplesHom_apply, natCast_zsmul] at h1
    exact h1
  refine ⟨Finsupp.liftAddHom f, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra c0
  have ne : c.support.Nonempty := Finsupp.support_nonempty_iff.2 c0
  set k := c.support.max' ne with hk
  have kmem : k ∈ c.support := c.support.max'_mem ne
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ kmem] at hc
  have rest : ∑ j ∈ c.support.erase k, f j (c j) ∈ (S k).1 := by
    refine AddSubgroup.sum_mem _ fun j hj => ?_
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.1 hj
    have h1 : j < k := lt_of_le_of_ne (c.support.le_max' j hj') hne
    rw [fval]
    exact AddSubgroup.nsmul_mem _ (Smono (Nat.succ_le_of_lt h1) (yS j)) _
  have h1 : (c k).val • y k ∈ (S k).1 := by
    rw [← fval]
    have h2 : f k (c k) = -∑ j ∈ c.support.erase k, f j (c j) := eq_neg_of_add_eq_zero_left hc
    rw [h2]
    exact neg_mem rest
  have h2 := yind k _ h1
  have h3 : (c k).val = 0 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _)
  exact Finsupp.mem_support_iff.1 kmem ((ZMod.val_eq_zero _).1 h3)

/-! ### The direct sum of countably many `ZMod N` is an injective `ZMod N`-module -/

theorem baer_sum (N : ℕ) [NeZero N] : Module.Baer (ZMod N) (ℕ →₀ ZMod N) := by
  intro I g
  haveI : IsPrincipalIdealRing (ZMod N) :=
    IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod N)) ZMod.intCast_surjective
  set a := Submodule.IsPrincipal.generator I with ha
  have aI : a ∈ I := Submodule.IsPrincipal.generator_mem I
  set y := g ⟨a, aI⟩ with hy
  set d := Nat.gcd a.val N with hd
  have dN : d ∣ N := Nat.gcd_dvd_right _ _
  have dpos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne N))
  set s : ZMod N := (Nat.gcdA a.val N : ZMod N) with hs
  have bez : (d : ZMod N) = a * s := by
    have h1 : (d : ℤ) = a.val * Nat.gcdA a.val N + N * Nat.gcdB a.val N := Nat.gcd_eq_gcd_ab _ _
    have h2 := congrArg (fun z : ℤ => (z : ZMod N)) h1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at h2
    exact h2
  have ann : ((N / d : ℕ) : ZMod N) * a = 0 := by
    have h1 : N ∣ N / d * a.val := by
      have h2 : d ∣ a.val := Nat.gcd_dvd_left _ _
      have h3 := mul_dvd_mul_left (N / d) h2
      rwa [Nat.div_mul_cancel dN] at h3
    have h4 := (ZMod.natCast_eq_zero_iff (N / d * a.val) N).2 h1
    rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at h4
  have anny : ((N / d : ℕ) : ZMod N) • y = 0 := by
    have h1 : ((N / d : ℕ) : ZMod N) • (⟨a, aI⟩ : I) = 0 := Subtype.ext ann
    rw [hy, ← map_smul, h1, map_zero]
  have div : ∀ c, d ∣ (y c).val := by
    intro c
    have h1 : ((N / d : ℕ) : ZMod N) * y c = 0 := by
      have h2 := congrArg (fun w : ℕ →₀ ZMod N => w c) anny
      simpa using h2
    have h3 : ((N / d * (y c).val : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact h1
    have h4 := (ZMod.natCast_eq_zero_iff _ _).1 h3
    have h5 : N / d * d ∣ N / d * (y c).val := by rwa [Nat.div_mul_cancel dN]
    have h6 : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) dN) dpos
    exact Nat.dvd_of_mul_dvd_mul_left h6 h5
  let z : ℕ →₀ ZMod N := Finsupp.mapRange (fun w : ZMod N => s * (((w.val / d : ℕ)) : ZMod N)) (by simp) y
  have az : a • z = y := by
    refine Finsupp.ext fun c => ?_
    show a * (s * (((y c).val / d : ℕ) : ZMod N)) = y c
    rw [← mul_assoc, ← bez, ← Nat.cast_mul, Nat.mul_div_cancel' (div c), ZMod.natCast_zmod_val]
  refine ⟨LinearMap.toSpanSingleton (ZMod N) _ z, fun r hr => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ZMod N, r = b * a := by
    have h1 : r ∈ Submodule.span (ZMod N) {a} := by
      rw [ha, Submodule.IsPrincipal.span_singleton_generator]
      exact hr
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨b, hb.symm⟩
  have h2 : (⟨r, hr⟩ : I) = b • ⟨a, aI⟩ := Subtype.ext hb
  rw [LinearMap.toSpanSingleton_apply, h2, map_smul, ← hy, ← az, smul_smul, ← hb]

/-! ### The adherence formula from a separating dense family -/

theorem L_torsion (N : ℕ) (t : ℕ → G) (tN : ∀ k, N • t k = 0) (s : Ultrafilter ℕ) :
    (N : ℤ) • L t s = 0 := by
  rw [natCast_zsmul]
  have h1 : Tendsto (fun k => N • (e (t k) : bG G)) (s : Filter ℕ) (𝓝 (N • L t s)) :=
    ((continuous_nsmul N).tendsto _).comp (tendsto_L t s)
  have h2 : (fun k => N • (e (t k) : bG G)) = fun _ => 0 := by
    funext k
    rw [← map_nsmul, tN, map_zero]
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

theorem indepN (N : ℕ) (N0 : 0 < N) (t : ℕ → G)
    (I1 : ∀ g : G, g ≠ 0 → ∃ χ : X G, χ g ≠ 0 ∧ Tendsto (fun k => χ (t k)) atTop (𝓝 0))
    (I2 : ∀ z : ℕ → UnitAddCircle, (∀ k, N • z k = 0) →
      ∃ χ : X G, Tendsto (fun k => χ (t k) - z k) atTop (𝓝 0))
    (C : Ultrafilter ℕ →₀ ℤ) (hC : ∀ p ∈ C.support, (p : Filter ℕ) ≤ atTop) (g : G)
    (h : (C.sum fun p a => a • L t p) = e g) : g = 0 ∧ ∀ p, (N : ℤ) ∣ C p := by
  classical
  have evsum : ∀ χ : X G, ∑ p ∈ C.support, C p • ev χ (L t p) = χ g := by
    intro χ
    have h1 := congrArg (ev χ) h
    rw [ev_e, Finsupp.sum, map_sum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun p _ => (map_zsmul (ev χ) (C p) (L t p)).symm
  have g0 : g = 0 := by
    by_contra hg
    obtain ⟨χ, hχ, ht⟩ := I1 g hg
    refine hχ ?_
    rw [← evsum χ]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [L_val t p χ 0 (ht.mono_left (hC p hp)), smul_zero]
  refine ⟨g0, fun p0 => ?_⟩
  by_cases mem0 : p0 ∈ C.support
  swap
  · rw [Finsupp.notMem_support_iff.1 mem0]
    exact dvd_zero _
  have sepu : ∀ p r : Ultrafilter ℕ, ∃ A : Set ℕ, p ≠ r → A ∈ p ∧ Aᶜ ∈ r := by
    intro p r
    by_cases hpr : p = r
    · exact ⟨univ, fun h => absurd hpr h⟩
    have : ∃ A ∈ p, A ∉ r := by
      by_contra hc
      push Not at hc
      exact hpr (Ultrafilter.coe_le_coe.1 (fun A hA => by
        by_contra hAp
        have h1 : Aᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.2 hAp
        exact (Ultrafilter.compl_mem_iff_notMem.1 (hc _ h1)) hA)).symm.symm
    obtain ⟨A, h1, h2⟩ := this
    exact ⟨A, fun _ => ⟨h1, Ultrafilter.compl_mem_iff_notMem.2 h2⟩⟩
  choose A hA using sepu
  let P : Set ℕ := ⋂ r ∈ C.support.erase p0, A p0 r
  have Pm : P ∈ p0 := by
    refine (biInter_finset_mem _).2 fun r hr => ?_
    exact (hA p0 r (Finset.mem_erase.1 hr).1.symm).1
  have Pn : ∀ r ∈ C.support, r ≠ p0 → Pᶜ ∈ r := by
    intro r hr hne
    refine Filter.mem_of_superset (hA p0 r hne.symm).2 fun k hk hkP => hk ?_
    exact mem_iInter₂.1 hkP r (Finset.mem_erase.2 ⟨hne, hr⟩)
  set w : UnitAddCircle := ((1 / (N : ℝ) : ℝ) : UnitAddCircle) with hw
  have NR : (N : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have Nw : N • w = 0 := by
    rw [hw, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div_cancel NR]
    exact AddCircle.coe_period 1
  obtain ⟨χ, hχ⟩ := I2 (fun k => if k ∈ P then w else 0) fun k => by
    split
    · exact Nw
    · exact smul_zero _
  have val : ∀ p ∈ C.support, ev χ (L t p) = if p = p0 then w else 0 := by
    intro p hp
    refine L_val t p χ _ ?_
    have h1 := hχ.mono_left (hC p hp)
    have h2 : Tendsto (fun k => if k ∈ P then w else 0) (p : Filter ℕ) (𝓝 (if p = p0 then w else 0)) := by
      refine tendsto_const_nhds.congr' ?_
      by_cases hpp : p = p0
      · rw [if_pos hpp]
        have : P ∈ p := by rw [hpp]; exact Pm
        filter_upwards [(this : P ∈ (p : Filter ℕ))] with k hk
        rw [if_pos hk]
      · rw [if_neg hpp]
        filter_upwards [(Pn p hp hpp : Pᶜ ∈ (p : Filter ℕ))] with k hk
        rw [if_neg hk]
    have h3 := h1.add h2
    rw [zero_add] at h3
    refine h3.congr fun k => ?_
    rw [sub_add_cancel]
  have h1 := evsum χ
  rw [g0, map_zero, Finset.sum_eq_single p0
    (fun r hr hne => by rw [val r hr, if_neg hne, smul_zero]) (fun hn => absurd mem0 hn),
    val p0 mem0, if_pos rfl, hw, ← AddCircle.coe_zsmul, zsmul_eq_mul] at h1
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
  rw [zsmul_eq_mul, mul_one] at hm
  have h2 : (C p0 : ℝ) = (N : ℝ) * m := by
    rw [hm]
    field_simp
  exact ⟨m, by exact_mod_cast h2⟩

theorem core (N : ℕ) (N1 : 1 < N) (hGN : ∀ g : G, N • g = 0) (t : ℕ → G)
    (I1 : ∀ g : G, g ≠ 0 → ∃ χ : X G, χ g ≠ 0 ∧ Tendsto (fun k => χ (t k)) atTop (𝓝 0))
    (I2 : ∀ z : ℕ → UnitAddCircle, (∀ k, N • z k = 0) →
      ∃ χ : X G, Tendsto (fun k => χ (t k) - z k) atTop (𝓝 0))
    (Kc : Set (X G)) (hK : ∀ χ ∈ Kc, Tendsto (fun k => χ (t k)) atTop (𝓝 0))
    {Λ : Type} [AddCommGroup Λ] [Countable Λ] (lm : Λ →+ bG G)
    (hsep : ∀ (l : Λ) (g : G), (∀ χ ∈ Kc, ev χ (lm l) = χ g) → lm l = 0)
    (hann : ∀ χ : X G, (∀ l, ev χ (lm l) = 0) → χ = 0)
    (p : ℕ → Ultrafilter ℕ) (pinj : Function.Injective p) (pt : ∀ j, (p j : Filter ℕ) ≤ atTop) (x : ℕ → G) :
    ∃ M : AddSubgroup (bG G), (M : Set (bG G)).Countable ∧ Dense (M : Set (bG G)) ∧
      (∀ g : G, (e g : bG G) ∈ M → g = 0) ∧
      ∀ I : Set ℕ, PG.ElementaryFive.D (e : G →+ bG G) M (t '' I) = t '' I ∪ {g | ∃ j, g = x j ∧ I ∈ p j} := by
  classical
  have N0 : 0 < N := by omega
  let v : ℕ → bG G := fun j => L t (p j) - e (x j)
  let ψ : (ℕ →₀ ℤ) × Λ →+ bG G := (Finsupp.liftAddHom fun j => zmultiplesHom (bG G) (v j)).coprod lm
  have ψapp : ∀ (c : ℕ →₀ ℤ) (l : Λ), ψ (c, l) = (c.sum fun j y => y • v j) + lm l := fun _ _ => rfl
  let M : AddSubgroup (bG G) := ψ.range
  have Mv : ∀ j, v j ∈ M := by
    intro j
    refine ⟨(Finsupp.single j 1, 0), ?_⟩
    rw [ψapp, Finsupp.sum_single_index (h := fun i (y : ℤ) => y • v i) (by exact zero_smul ℤ (v j)), one_smul,
      map_zero, add_zero]
  have Ml : ∀ l, lm l ∈ M := by
    intro l
    refine ⟨(0, l), ?_⟩
    rw [ψapp, Finsupp.sum_zero_index, zero_add]
  have Md : Dense (M : Set (bG G)) := dense_of_ann M fun χ hχ => hann χ fun l => hχ _ (Ml l)
  have Lz : ∀ s : Ultrafilter ℕ, (s : Filter ℕ) ≤ atTop → ∀ χ ∈ Kc, ev χ (L t s) = 0 := fun s hs χ hχ =>
    L_val t s χ 0 ((hK χ hχ).mono_left hs)
  have atK : ∀ (c : ℕ →₀ ℤ) (l : Λ), ∀ χ ∈ Kc, ev χ (ψ (c, l))
      = ev χ (lm l) - χ (c.sum fun j y => y • x j) := by
    intro c l χ hχ
    have h1 : ev χ (c.sum fun j y => y • v j) = -χ (c.sum fun j y => y • x j) := by
      rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ev χ (v j) = -χ (x j) := by
        simp only [v]
        rw [map_sub, Lz _ (pt j) χ hχ, ev_e, zero_sub]
      rw [map_zsmul, h2, smul_neg, map_zsmul]
    rw [ψapp, map_add, h1]
    abel
  have lzero : ∀ (c : ℕ →₀ ℤ) (l : Λ) (y : G), (∀ χ ∈ Kc, ev χ (ψ (c, l)) = χ y) → lm l = 0 := by
    intro c l y hy
    refine hsep l (y + c.sum fun j z => z • x j) fun χ hχ => ?_
    have h1 := hy χ hχ
    rw [atK c l χ hχ] at h1
    rw [map_add, ← h1, sub_add_cancel]
  have Cfsum : ∀ c : ℕ →₀ ℤ, ((Finsupp.mapDomain p c).sum fun s y => y • L t s)
      = ψ (c, 0) + e (c.sum fun j y => y • x j) := by
    intro c
    have h1 : ((Finsupp.mapDomain p c).sum fun s y => y • L t s) = c.sum fun j y => y • L t (p j) :=
      Finsupp.sum_mapDomain_index (h := fun s (y : ℤ) => y • L t s) (fun s => zero_smul ℤ (L t s))
        (fun s a b => add_smul a b (L t s))
    have h2 : (c.sum fun j y => y • L t (p j))
        = (c.sum fun j y => y • v j) + e (c.sum fun j y => y • x j) := by
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, ← smul_add]
      simp only [v, sub_add_cancel]
    rw [h1, h2, ψapp, map_zero, add_zero]
  have Cfp : ∀ (c : ℕ →₀ ℤ) j, Finsupp.mapDomain p c (p j) = c j := fun c j =>
    Finsupp.mapDomain_apply_of_injective pinj c j
  have Cffree : ∀ c : ℕ →₀ ℤ, ∀ s ∈ (Finsupp.mapDomain p c).support, (s : Filter ℕ) ≤ atTop := by
    intro c s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
    exact pt j
  have killx : ∀ c : ℕ →₀ ℤ, (∀ j, (N : ℤ) ∣ c j) → (c.sum fun j z => z • x j) = 0 := by
    intro c hc
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨k, hk⟩ := hc j
    show c j • x j = 0
    rw [hk, mul_comm, mul_smul, natCast_zsmul, hGN, smul_zero]
  have trace : ∀ (c : ℕ →₀ ℤ) (l : Λ) (g : G), ψ (c, l) = e g → g = 0 := by
    intro c l g hg
    have l0 : lm l = 0 := lzero c l g (fun χ _ => by rw [hg, ev_e])
    have h2 : ((Finsupp.mapDomain p c).sum fun s y => y • L t s) = e (g + c.sum fun j z => z • x j) := by
      have h4 : ψ (c, 0) = e g := by
        rw [← hg, ψapp, ψapp, map_zero, l0]
      rw [Cfsum, h4, map_add]
    obtain ⟨h3, h4⟩ := indepN N N0 t I1 I2 _ (Cffree c) _ h2
    have c0 : (c.sum fun j z => z • x j) = 0 := killx c fun j => by
      rw [← Cfp c j]
      exact h4 (p j)
    rwa [c0, add_zero] at h3
  have hG : ∀ g : G, (e g : bG G) ∈ M → g = 0 := by
    intro g hg
    obtain ⟨⟨c, l⟩, hx⟩ := hg
    exact trace c l g hx
  have Mc : (M : Set (bG G)).Countable := countable_range _
  refine ⟨M, Mc, Md, hG, fun I => Subset.antisymm ?_ ?_⟩
  · rintro g ⟨m, hm, hcl⟩
    let F : ℕ → bG G := fun k => e (t k)
    have hF : (e : G →+ bG G) '' (t '' I) = F '' I := image_image _ _ _
    rw [hF] at hcl
    have hne : (comap F (𝓝 (e g - m)) ⊓ 𝓟 I).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨W, hW, hWU⟩ := mem_comap.1 hU
      obtain ⟨_, hzW, k, hk, rfl⟩ := mem_closure_iff_nhds.1 hcl W hW
      exact ⟨k, hWU hzW, hk⟩
    haveI := hne
    set s : Ultrafilter ℕ := Ultrafilter.of (comap F (𝓝 (e g - m)) ⊓ 𝓟 I) with hs
    have ht : Tendsto F (s : Filter ℕ) (𝓝 (e g - m)) :=
      tendsto_comap.mono_left (le_trans (Ultrafilter.of_le _) inf_le_left)
    have sI : I ∈ s := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
    rcases Ultrafilter.le_cofinite_or_eq_pure s with hc | ⟨k, hk⟩
    · right
      have st : (s : Filter ℕ) ≤ atTop := by rwa [Nat.cofinite_eq_atTop] at hc
      have ys : e g - m = L t s := tendsto_nhds_unique ht (tendsto_L t s)
      obtain ⟨⟨c, l⟩, hx⟩ := hm
      have hx' : ψ (c, l) = e g - L t s := by
        rw [hx, ← ys]
        abel
      have l0 : lm l = 0 := lzero c l g (fun χ hχ => by rw [hx', map_sub, Lz s st χ hχ, sub_zero, ev_e])
      have hx0 : ψ (c, 0) = e g - L t s := by
        rw [← hx', ψapp, ψapp, map_zero, l0]
      let C : Ultrafilter ℕ →₀ ℤ := Finsupp.mapDomain p c + Finsupp.single s 1
      have h3 : (C.sum fun s y => y • L t s) = e (g + c.sum fun j z => z • x j) := by
        simp only [C]
        rw [Finsupp.sum_add_index' (h := fun s (y : ℤ) => y • L t s) (fun s => zero_smul ℤ (L t s))
            (fun s a b => add_smul a b (L t s)), Cfsum, hx0,
          Finsupp.sum_single_index (h := fun s (y : ℤ) => y • L t s) (by exact zero_smul ℤ (L t s)), one_smul,
          map_add]
        abel
      have Cfree : ∀ r ∈ C.support, (r : Filter ℕ) ≤ atTop := by
        intro r hr
        rcases Finset.mem_union.1 (Finsupp.support_add hr) with h4 | h4
        · exact Cffree c r h4
        · have := Finset.mem_singleton.1 (Finsupp.support_single_subset h4)
          rw [this]
          exact st
      obtain ⟨g0, C0⟩ := indepN N N0 t I1 I2 C Cfree _ h3
      obtain ⟨j0, hj0⟩ : ∃ j0, p j0 = s := by
        by_contra hcon
        have h4 := C0 s
        have h5 : Finsupp.mapDomain p c s = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j, hj⟩ => hcon ⟨j, hj⟩)
        simp only [C, Finsupp.add_apply, h5, Finsupp.single_eq_same, zero_add] at h4
        have h6 := Int.le_of_dvd one_pos h4
        omega
      have call : ∀ j, (N : ℤ) ∣ (c + Finsupp.single j0 1 : ℕ →₀ ℤ) j := by
        intro j
        have h4 := C0 (p j)
        simp only [C, Finsupp.add_apply, Cfp] at h4
        rw [Finsupp.add_apply]
        by_cases hj : j = j0
        · rw [hj, hj0, Finsupp.single_eq_same] at h4
          rw [hj, Finsupp.single_eq_same]
          exact h4
        · have h5 : p j ≠ s := fun h6 => hj (pinj (h6.trans hj0.symm))
          rw [Finsupp.single_eq_of_ne h5, add_zero] at h4
          rw [Finsupp.single_eq_of_ne hj, add_zero]
          exact h4
      refine ⟨j0, ?_, by rw [hj0]; exact sI⟩
      have h7 := killx _ call
      rw [Finsupp.sum_add_index' (h := fun j (z : ℤ) => z • x j) (fun j => zero_smul ℤ (x j))
          (fun j a b => add_smul a b (x j)),
        Finsupp.sum_single_index (h := fun j (z : ℤ) => z • x j) (by exact zero_smul ℤ (x j0)), one_smul] at h7
      have h8 : (c.sum fun j z => z • x j) = -x j0 := eq_neg_of_add_eq_zero_left h7
      rw [h8, ← sub_eq_add_neg] at g0
      exact sub_eq_zero.1 g0
    · left
      have kI : k ∈ I := by
        rw [hk] at sI
        exact sI
      have yk : e g - m = F k := by
        rw [hk] at ht
        exact tendsto_nhds_unique ht (tendsto_pure_nhds F k)
      have h1 : e (g - t k) ∈ M := by
        have : e (g - t k) = m := by
          rw [map_sub, show (e (t k) : bG G) = F k from rfl, ← yk]
          abel
        rw [this]
        exact hm
      have h2 := hG _ h1
      exact ⟨k, kI, (sub_eq_zero.1 h2).symm⟩
  · rintro g (⟨k, hk, rfl⟩ | ⟨j, rfl, hj⟩)
    · refine ⟨0, M.zero_mem, ?_⟩
      rw [sub_zero]
      exact subset_closure ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    · refine ⟨-v j, M.neg_mem (Mv j), ?_⟩
      have h1 : e (x j) - -v j = L t (p j) := by
        simp only [v]
        abel
      rw [h1]
      refine mem_closure_of_tendsto (tendsto_L t (p j)) (Filter.mem_of_superset hj fun k hk => ?_)
      exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩

/-! ### Bounded exponent -/

theorem torsion_circle (N : ℕ) [NeZero N] (y : UnitAddCircle) (h : N • y = 0) :
    ∃ a : ZMod N, ZMod.toAddCircle a = y := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h1 : (((N : ℝ) * s : ℝ) : UnitAddCircle) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
    exact h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
  rw [zsmul_eq_mul, mul_one] at hm
  refine ⟨(m : ZMod N), ?_⟩
  rw [ZMod.toAddCircle_intCast]
  have NR : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have h2 : (m : ℝ) / N = s := by
    rw [hm]
    field_simp
  rw [h2]

theorem bounded [Countable G] (N : ℕ) (N1 : 1 < N) (hN : ∀ g : G, N • g = 0)
    (big : ∀ p : ℕ, p.Prime → p ∣ N → (range fun g : G => (N / p) • g).Infinite) :
    ∃ t : ℕ → G, Function.Injective t ∧
      ∀ p : ℕ → Ultrafilter ℕ, Function.Injective p → (∀ j, (p j : Filter ℕ) ≤ atTop) → ∀ x : ℕ → G,
        ∃ M : AddSubgroup (bG G), (M : Set (bG G)).Countable ∧ Dense (M : Set (bG G)) ∧
          (∀ g : G, (e g : bG G) ∈ M → g = 0) ∧
          ∀ I : Set ℕ, PG.ElementaryFive.D (e : G →+ bG G) M (t '' I)
            = t '' I ∪ {g | ∃ j, g = x j ∧ I ∈ p j} := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  haveI : Fact (1 < N) := ⟨N1⟩
  obtain ⟨ι, ιinj⟩ := exists_embedding N N1 hN big
  letI : Module (ZMod N) G := AddCommGroup.zmodModule hN
  -- a retraction onto the copy of the direct sum
  obtain ⟨ρl, hρ⟩ := (baer_sum N).extension_property (ι.toZModLinearMap N) ιinj LinearMap.id
  let ρ : G →+ (ℕ →₀ ZMod N) := ρl.toAddMonoidHom
  have ρι : ∀ k, ρ (ι k) = k := fun k => LinearMap.congr_fun hρ k
  let π : G →+ G := AddMonoidHom.id G - ι.comp ρ
  have πv : ∀ g, π g = g - ι (ρ g) := fun _ => rfl
  have πι : ∀ k, π (ι k) = 0 := fun k => by rw [πv, ρι, sub_self]
  -- the retraction of the product onto the sum, and the shear
  obtain ⟨r, hr⟩ := (baer_sum N).extension_property
    (Finsupp.lcoeFun : (ℕ →₀ ZMod N) →ₗ[ZMod N] ℕ → ZMod N) DFunLike.coe_injective LinearMap.id
  have rc : ∀ k : ℕ →₀ ZMod N, r (k : ℕ → ZMod N) = k := fun k => LinearMap.congr_fun hr k
  let η : ℕ → (ℕ →₀ ZMod N) := fun m =>
    if (Nat.unpair (Nat.unpair m).2).1 ≠ 0 ∧ (Nat.unpair (Nat.unpair m).2).1 - 1 < m then
      Finsupp.single ((Nat.unpair (Nat.unpair m).2).1 - 1) 1 else 0
  have ηlow : ∀ m c, m ≤ c → η m c = 0 := by
    intro m c hmc
    simp only [η]
    split
    · rename_i h
      exact Finsupp.single_eq_of_ne (by omega)
    · rfl
  let τ : (ℕ →₀ ZMod N) →ₗ[ZMod N] (ℕ →₀ ZMod N) :=
    Finsupp.linearCombination (ZMod N) fun m => Finsupp.single m 1 + η m
  have τsingle : ∀ m, τ (Finsupp.single m 1) = Finsupp.single m 1 + η m := by
    intro m
    simp only [τ]
    rw [Finsupp.linearCombination_single, one_smul]
  have τinj : Function.Injective τ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra c0
    have ne : c.support.Nonempty := Finsupp.support_nonempty_iff.2 c0
    set k := c.support.max' ne with hk
    have kmem : k ∈ c.support := c.support.max'_mem ne
    have h1 : τ c k = c k := by
      have h2 : τ c = ∑ m ∈ c.support, c m • (Finsupp.single m 1 + η m) :=
        Finsupp.linearCombination_apply (ZMod N) c
      rw [h2, Finsupp.finsetSum_apply, Finset.sum_eq_single k]
      · rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same, ηlow k k le_rfl, add_zero,
          smul_eq_mul, mul_one]
      · intro m hm hne
        have h3 : m ≤ k := c.support.le_max' m hm
        rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne), ηlow m k h3,
          add_zero, smul_zero]
      · intro h
        exact absurd kmem h
    rw [hc] at h1
    exact Finsupp.mem_support_iff.1 kmem h1.symm
  let σ : (ℕ → ZMod N) →+ (ℕ → ZMod N) :=
    { toFun := fun ψ => (τ (r ψ) : ℕ → ZMod N) + (ψ - (r ψ : ℕ → ZMod N))
      map_zero' := by simp
      map_add' := fun a b => by
        funext c
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, Pi.sub_apply]
        ring }
  have σv : ∀ ψ, σ ψ = (τ (r ψ) : ℕ → ZMod N) + (ψ - (r ψ : ℕ → ZMod N)) := fun _ => rfl
  have σinj : ∀ ψ, σ ψ = 0 → ψ = 0 := by
    intro ψ h
    have h1 := congrArg r h
    rw [σv, map_add, map_sub, rc, rc, sub_self, add_zero, map_zero] at h1
    have h2 : r ψ = 0 := τinj (by rw [h1, map_zero])
    rw [σv, h2, map_zero, Finsupp.coe_zero, zero_add, sub_zero] at h
    exact h
  have σsingle : ∀ m, σ (Finsupp.single m 1 : ℕ →₀ ZMod N)
      = (Finsupp.single m 1 + η m : ℕ →₀ ZMod N) := by
    intro m
    rw [σv, rc, τsingle, sub_self, add_zero]
  -- the pairing
  let pr : (ℕ →₀ ZMod N) →+ (ℕ → ZMod N) →+ ZMod N :=
    Finsupp.liftAddHom fun k => AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun ψ => a * ψ k) (fun s t => by
      show a * (s k + t k) = a * s k + a * t k
      ring)) (fun a b => by
      ext ψ
      show (a + b) * ψ k = a * ψ k + b * ψ k
      ring)
  have pr_apply : ∀ (c : ℕ →₀ ZMod N) (ψ : ℕ → ZMod N), pr c ψ = c.sum fun k a => a * ψ k := by
    intro c ψ
    simp only [pr]
    rw [Finsupp.liftAddHom_apply, Finsupp.sum, AddMonoidHom.finsetSum_apply]
    rfl
  have pr_single : ∀ k (a : ZMod N) (ψ : ℕ → ZMod N), pr (Finsupp.single k a) ψ = a * ψ k := by
    intro k a ψ
    rw [pr_apply, Finsupp.sum_single_index (zero_mul _)]
  have pr_delta : ∀ (c : ℕ →₀ ZMod N) m, pr c (Finsupp.single m 1 : ℕ →₀ ZMod N) = c m := by
    intro c m
    rw [pr_apply, Finsupp.sum, Finset.sum_eq_single m
      (fun k _ hk => by rw [Finsupp.single_eq_of_ne hk, mul_zero])
      (fun h => by rw [Finsupp.notMem_support_iff.1 h, zero_mul]), Finsupp.single_eq_same, mul_one]
  -- restriction of a character to the copy of the sum
  have rex : ∀ (χ : X G) (k : ℕ), ∃ a : ZMod N, ZMod.toAddCircle a = χ (ι (Finsupp.single k 1)) := by
    intro χ k
    refine torsion_circle N _ ?_
    rw [← map_nsmul, hN, map_zero]
  choose rs hrs using rex
  let res : X G →+ (ℕ → ZMod N) := AddMonoidHom.mk' rs (fun a b => by
    funext k
    refine ZMod.toAddCircle_injective N ?_
    rw [Pi.add_apply, map_add, hrs, hrs, hrs]
    rfl)
  have resv : ∀ (χ : X G) k, ZMod.toAddCircle (res χ k) = χ (ι (Finsupp.single k 1)) := hrs
  have chiι : ∀ (χ : X G) (c : ℕ →₀ ZMod N), χ (ι c) = ZMod.toAddCircle (pr c (res χ)) := by
    intro χ c
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, AddMonoidHom.zero_apply, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, AddMonoidHom.add_apply, map_add, ha, hb]
    | single k a =>
      have h1 : Finsupp.single k a = a.val • Finsupp.single k (1 : ZMod N) := by
        rw [Finsupp.smul_single, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      have h2 : a * res χ k = a.val • res χ k := by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      rw [pr_single, h2, map_nsmul, resv, h1, map_nsmul, map_nsmul]
  -- the other direct summand and its characters
  obtain ⟨gs, hgs⟩ := exists_surjective_nat G
  let a : ℕ → G := fun i => π (gs i)
  let d : ℕ → ℕ := fun i => addOrderOf (a i)
  have dN : ∀ i, d i ∣ N := fun i => addOrderOf_dvd_of_nsmul_eq_zero (hN _)
  have da : ∀ i, d i • a i = 0 := fun i => addOrderOf_nsmul_eq_zero _
  let u : ℕ → (ℕ →₀ ZMod N) →ₗ[ZMod N] ZMod N := fun i =>
    Finsupp.linearCombination (ZMod N) fun m => if (Nat.unpair m).1 = i then ((N / d i : ℕ) : ZMod N) else 0
  have usingle : ∀ i m, u i (Finsupp.single m 1) = if (Nat.unpair m).1 = i then ((N / d i : ℕ) : ZMod N) else 0 := by
    intro i m
    simp only [u]
    rw [Finsupp.linearCombination_single, one_smul]
  have du : ∀ i (c : ℕ →₀ ZMod N), d i • u i c = 0 := by
    intro i c
    have h1 : d i • u i = 0 := by
      refine Finsupp.lhom_ext fun m b => ?_
      have h2 : Finsupp.single m b = b • Finsupp.single m (1 : ZMod N) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [LinearMap.smul_apply, LinearMap.zero_apply, h2, map_smul, usingle, smul_comm]
      split
      · have h3 : d i • ((N / d i : ℕ) : ZMod N) = 0 := by
          rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (dN i), ZMod.natCast_self]
        rw [h3, smul_zero]
      · rw [smul_zero, smul_zero]
    exact LinearMap.congr_fun h1 c
  -- the separating dense family
  let lm1 : (ℕ →₀ ZMod N) →+ bG G := AddMonoidHom.mk'
    (fun g => ⟨fun χ => ZMod.toAddCircle (pr g (σ (res χ))), fun s t => by
      show ZMod.toAddCircle (pr g (σ (res (s + t)))) = _
      rw [map_add, map_add, map_add, map_add]⟩)
    (fun g g' => Subtype.ext (funext fun χ => by
      show ZMod.toAddCircle (pr (g + g') (σ (res χ)))
        = ZMod.toAddCircle (pr g (σ (res χ))) + ZMod.toAddCircle (pr g' (σ (res χ)))
      rw [map_add, AddMonoidHom.add_apply, map_add]))
  let μ : ℕ → bG G := fun i =>
    ⟨fun χ => ZMod.toAddCircle (u i (r (res χ))) + χ (a i), fun s t => by
      show ZMod.toAddCircle (u i (r (res (s + t)))) + (s + t) (a i)
        = (ZMod.toAddCircle (u i (r (res s))) + s (a i)) + (ZMod.toAddCircle (u i (r (res t))) + t (a i))
      rw [map_add, map_add, map_add, map_add, AddMonoidHom.add_apply]
      abel⟩
  have dμ : ∀ i, (d i : ℤ) • μ i = 0 := by
    intro i
    rw [natCast_zsmul]
    refine Subtype.ext (funext fun χ => ?_)
    show d i • (ZMod.toAddCircle (u i (r (res χ))) + χ (a i)) = 0
    rw [smul_add, ← map_nsmul, du, map_zero, zero_add, ← map_nsmul, da, map_zero]
  let lm : (ℕ →₀ ZMod N) × (ℕ →₀ ℤ) →+ bG G :=
    lm1.coprod (Finsupp.liftAddHom fun i => zmultiplesHom (bG G) (μ i))
  have lmapp : ∀ g (c : ℕ →₀ ℤ), lm (g, c) = lm1 g + c.sum fun i y => y • μ i := fun _ _ => rfl
  have evlm : ∀ (χ : X G) g (c : ℕ →₀ ℤ), ev χ (lm (g, c))
      = ZMod.toAddCircle (pr g (σ (res χ)))
        + ((c.sum fun i y => y • ZMod.toAddCircle (u i (r (res χ)))) + χ (c.sum fun i y => y • a i)) := by
    intro χ g c
    rw [lmapp, map_add]
    have h1 : ev χ (lm1 g) = ZMod.toAddCircle (pr g (σ (res χ))) := rfl
    have h2 : ev χ (c.sum fun i y => y • μ i)
        = (c.sum fun i y => y • ZMod.toAddCircle (u i (r (res χ)))) + χ (c.sum fun i y => y • a i) := by
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_zsmul, ← smul_add]
      rfl
    rw [h1, h2]
  -- the terms
  let tm : ℕ → G := fun k => ι (Finsupp.single k 1)
  have tinj : Function.Injective tm := fun a b h =>
    Finsupp.single_left_injective one_ne_zero (ιinj h)
  let Kc : Set (X G) := {χ | ∀ᶠ k in atTop, χ (tm k) = 0}
  have hK : ∀ χ ∈ Kc, Tendsto (fun k => χ (tm k)) atTop (𝓝 0) := by
    intro χ hχ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ] with k hk
    exact hk.symm
  -- the character which reads one coordinate
  let co : (ℕ → ZMod N) → X G := fun w =>
    { toFun := fun g => ZMod.toAddCircle (pr (ρ g) w)
      map_zero' := by rw [map_zero, map_zero, AddMonoidHom.zero_apply, map_zero]
      map_add' := fun a b => by rw [map_add, map_add, AddMonoidHom.add_apply, map_add] }
  have cov : ∀ w g, co w g = ZMod.toAddCircle (pr (ρ g) w) := fun _ _ => rfl
  have cot : ∀ w k, co w (tm k) = ZMod.toAddCircle (w k) := by
    intro w k
    rw [cov]
    simp only [tm]
    rw [ρι, pr_single, one_mul]
  have resco : ∀ w, res (co w) = w := by
    intro w
    funext k
    refine ZMod.toAddCircle_injective N ?_
    rw [resv]
    exact cot w k
  have cofin : ∀ m, co (Finsupp.single m 1 : ℕ →₀ ZMod N) ∈ Kc := by
    intro m
    filter_upwards [eventually_gt_atTop m] with k hk
    rw [cot, Finsupp.single_eq_of_ne (by omega), map_zero]
  have coa : ∀ w i, co w (a i) = 0 := by
    intro w i
    have h1 : ρ (a i) = 0 := by
      simp only [a]
      rw [πv, map_sub, ρι, sub_self]
    rw [cov, h1, map_zero, AddMonoidHom.zero_apply, map_zero]
  have I1 : ∀ g : G, g ≠ 0 → ∃ χ : X G, χ g ≠ 0 ∧ Tendsto (fun k => χ (tm k)) atTop (𝓝 0) := by
    intro g hg
    by_cases h : π g = 0
    · have h1 : g = ι (ρ g) := by
        rw [πv] at h
        exact sub_eq_zero.1 h
      have h2 : ρ g ≠ 0 := fun h0 => hg (by rw [h1, h0, map_zero])
      obtain ⟨c, hc⟩ : ∃ c, ρ g c ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h2 (Finsupp.ext hcon)
      refine ⟨co (Finsupp.single c 1 : ℕ →₀ ZMod N), ?_, hK _ (cofin c)⟩
      rw [cov, pr_delta]
      intro h0
      exact hc (ZMod.toAddCircle_injective N (by rw [h0, map_zero]))
    · obtain ⟨χ, hχ⟩ := sep _ h
      refine ⟨χ.comp π, hχ, ?_⟩
      refine tendsto_const_nhds.congr fun k => ?_
      simp only [tm]
      rw [AddMonoidHom.comp_apply, πι, map_zero]
  have I2 : ∀ z : ℕ → UnitAddCircle, (∀ k, N • z k = 0) →
      ∃ χ : X G, Tendsto (fun k => χ (tm k) - z k) atTop (𝓝 0) := by
    intro z hz
    choose w hw using fun k => torsion_circle N (z k) (hz k)
    refine ⟨co w, ?_⟩
    refine tendsto_const_nhds.congr fun k => ?_
    rw [cot, hw, sub_self]
  have hann : ∀ χ : X G, (∀ l, ev χ (lm l) = 0) → χ = 0 := by
    intro χ h
    have h1 : σ (res χ) = 0 := by
      funext m
      have h2 := h (Finsupp.single m 1, 0)
      rw [evlm, Finsupp.sum_zero_index, Finsupp.sum_zero_index, map_zero, add_zero, add_zero, pr_single,
        one_mul] at h2
      exact ZMod.toAddCircle_injective N (h2.trans (map_zero _).symm)
    have h3 : res χ = 0 := σinj _ h1
    have onι : ∀ c, χ (ι c) = 0 := fun c => by
      rw [chiι, h3, map_zero, map_zero]
    have onπ : ∀ g, χ (π g) = 0 := by
      intro g
      obtain ⟨i, rfl⟩ := hgs g
      have h4 := h (0, Finsupp.single i 1)
      rw [evlm] at h4
      have z1 : ((Finsupp.single i (1 : ℤ)).sum fun i y => y • ZMod.toAddCircle (u i (r (res χ)))) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          show (Finsupp.single i (1 : ℤ)) j • ZMod.toAddCircle (u j (r (res χ))) = 0
          rw [h3, map_zero, map_zero, map_zero, smul_zero]
      have z2 : ((Finsupp.single i (1 : ℤ)).sum fun i y => y • a i) = a i := by
        rw [Finsupp.sum_single_index (h := fun i (y : ℤ) => y • a i) (by exact zero_smul ℤ (a i)), one_smul]
      rw [z1, z2, map_zero, AddMonoidHom.zero_apply, map_zero, zero_add, zero_add] at h4
      exact h4
    refine AddMonoidHom.ext fun g => ?_
    have h5 : g = π g + ι (ρ g) := by rw [πv, sub_add_cancel]
    rw [h5, map_add, onπ, onι, add_zero, AddMonoidHom.zero_apply]
  have hsep : ∀ (l : (ℕ →₀ ZMod N) × (ℕ →₀ ℤ)) (y : G), (∀ χ ∈ Kc, ev χ (lm l) = χ y) → lm l = 0 := by
    rintro ⟨g, c⟩ y h
    set z : G := c.sum fun i y => y • a i with hz
    have πa : ∀ i, π (a i) = a i := by
      intro i
      have h1 : ρ (a i) = 0 := by
        simp only [a]
        rw [πv, map_sub, ρι, sub_self]
      rw [πv, h1, map_zero, sub_zero]
    have πz : π z = z := by
      rw [hz, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, πa]
    -- characters which vanish on the sum
    have zy : z = π y := by
      by_contra hne
      obtain ⟨χ, hχ⟩ := sep (z - π y) (sub_ne_zero.2 hne)
      have h1 : res (χ.comp π) = 0 := by
        funext k
        refine ZMod.toAddCircle_injective N ?_
        rw [resv, AddMonoidHom.comp_apply, πι, map_zero, Pi.zero_apply, map_zero]
      have h2 : χ.comp π ∈ Kc := Eventually.of_forall fun k => by
        simp only [tm]
        rw [AddMonoidHom.comp_apply, πι, map_zero]
      have h3 := h _ h2
      have h4 : (c.sum fun i y => y • ZMod.toAddCircle (u i (0 : ℕ →₀ ZMod N))) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          show c i • ZMod.toAddCircle (u i 0) = 0
          rw [map_zero, map_zero, smul_zero]
      rw [evlm, h1, map_zero, map_zero, map_zero, map_zero, h4, zero_add, zero_add, ← hz,
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, πz] at h3
      exact hχ (by rw [map_sub, h3, sub_self])
    -- characters which read one coordinate
    have coz : ∀ w, co w (c.sum fun i y => y • a i) = 0 := by
      intro w
      rw [Finsupp.sum, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, coa, smul_zero]
    have eq0 : ∀ᶠ m in atTop, pr g (σ (Finsupp.single m 1 : ℕ →₀ ZMod N))
        + (c (Nat.unpair m).1 : ZMod N) * ((N / d (Nat.unpair m).1 : ℕ) : ZMod N) = 0 := by
      have yz : ∀ᶠ m in atTop, ρ y m = 0 := by
        rw [← Nat.cofinite_eq_atTop]
        filter_upwards [(ρ y).support.finite_toSet.compl_mem_cofinite] with m hm
        exact Finsupp.notMem_support_iff.1 hm
      filter_upwards [yz] with m hm
      have h1 := h _ (cofin m)
      have h2 : (c.sum fun i z => z • ZMod.toAddCircle (u i (r (Finsupp.single m 1 : ℕ →₀ ZMod N))))
          = ZMod.toAddCircle
            ((c (Nat.unpair m).1 : ZMod N) * ((N / d (Nat.unpair m).1 : ℕ) : ZMod N)) := by
        have h3 : ∀ i, ZMod.toAddCircle (u i (r (Finsupp.single m 1 : ℕ →₀ ZMod N)))
            = ZMod.toAddCircle (if (Nat.unpair m).1 = i then ((N / d i : ℕ) : ZMod N) else 0) :=
          fun i => by rw [rc, usingle]
        rw [Finsupp.sum, Finset.sum_eq_single (Nat.unpair m).1]
        · rw [h3, if_pos rfl, ← map_zsmul, zsmul_eq_mul]
        · intro i _ hi
          rw [h3, if_neg (Ne.symm hi), map_zero, smul_zero]
        · intro hi
          rw [Finsupp.notMem_support_iff.1 hi, zero_smul]
      rw [evlm, resco, coz, add_zero] at h1
      exact ZMod.toAddCircle_injective N (by
        rw [map_add, map_zero, ← h2]
        rw [cov, pr_delta, hm, map_zero] at h1
        exact h1)
    have big_m : ∀ i b K : ℕ, ∃ m, K ≤ m ∧ b < m + 1 ∧ (Nat.unpair m).1 = i
        ∧ (Nat.unpair (Nat.unpair m).2).1 = b := by
      intro i b K
      refine ⟨Nat.pair i (Nat.pair b (K + b)), ?_, ?_, by rw [Nat.unpair_pair], by
        rw [Nat.unpair_pair, Nat.unpair_pair]⟩
      · have h1 := Nat.right_le_pair b (K + b)
        have h2 := Nat.right_le_pair i (Nat.pair b (K + b))
        omega
      · have h1 := Nat.right_le_pair b (K + b)
        have h2 := Nat.right_le_pair i (Nat.pair b (K + b))
        omega
    obtain ⟨K, hK'⟩ := eventually_atTop.1 eq0
    have gz : ∀ᶠ m in atTop, g m = 0 := by
      rw [← Nat.cofinite_eq_atTop]
      filter_upwards [g.support.finite_toSet.compl_mem_cofinite] with m hm
      exact Finsupp.notMem_support_iff.1 hm
    obtain ⟨K2, hK2⟩ := eventually_atTop.1 gz
    have prg : ∀ m, K2 ≤ m → pr g (σ (Finsupp.single m 1 : ℕ →₀ ZMod N)) = pr g (η m) := by
      intro m hm
      rw [σsingle, Finsupp.coe_add, map_add, pr_delta, hK2 m hm, zero_add]
    have cz : ∀ i, (c i : ZMod N) * ((N / d i : ℕ) : ZMod N) = 0 := by
      intro i
      obtain ⟨m, h1, _, h3, h4⟩ := big_m i 0 (max K K2)
      have h5 := hK' m (le_trans (le_max_left _ _) h1)
      have h6 : η m = 0 := if_neg fun h => h.1 h4
      rw [prg m (le_trans (le_max_right _ _) h1), h6, Finsupp.coe_zero, map_zero, zero_add, h3] at h5
      exact h5
    have g0 : g = 0 := by
      refine Finsupp.ext fun k => ?_
      obtain ⟨m, h1, _, h3, h4⟩ := big_m 0 (k + 1) (max (max K K2) (k + 1))
      have h5 := hK' m (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1)
      have hkm : k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans (le_max_right _ _) h1)
      have h6 : η m = Finsupp.single k 1 := by
        have h7 : (Nat.unpair (Nat.unpair m).2).1 - 1 = k := by omega
        simp only [η]
        rw [if_pos ⟨by omega, by omega⟩, h7]
      rw [prg m (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h1), h6, pr_delta, h3, cz,
        add_zero] at h5
      rw [h5, Finsupp.zero_apply]
    have ddiv : ∀ i, (d i : ℤ) ∣ c i := by
      intro i
      have h1 : ((c i * ((N / d i : ℕ) : ℤ) : ℤ) : ZMod N) = 0 := by
        rw [Int.cast_mul, Int.cast_natCast]
        exact cz i
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
      have h3 : (N : ℤ) = (d i : ℤ) * ((N / d i : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (dN i)).symm
      have h4 : ((N / d i : ℕ) : ℤ) ≠ 0 := by
        have h5 : 0 < N / d i := Nat.div_pos (Nat.le_of_dvd (by omega) (dN i))
          (Nat.pos_of_dvd_of_pos (dN i) (by omega))
        exact_mod_cast h5.ne'
      rw [h3] at h2
      exact Int.dvd_of_mul_dvd_mul_right h4 h2
    have cμ : (c.sum fun i y => y • μ i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨q, hq⟩ := ddiv i
      show c i • μ i = 0
      rw [hq, mul_comm, mul_smul, dμ, smul_zero]
    rw [lmapp, g0, map_zero, zero_add, cμ]
  exact ⟨tm, tinj, fun p pinj pt x =>
    core N N1 hN tm I1 I2 Kc hK lm hsep hann p pinj pt x⟩

/-! ### Long chains, the three filters, and the classification -/

open PG.RankOneFive (it it_eq T tree)

/-- The conclusions on chains and filters for a subgroup `M`. -/
def Strong (M : AddSubgroup (bG G)) : Prop :=
  (M : Set (bG G)).Countable ∧ Dense (M : Set (bG G)) ∧
  (∀ g : G, (e g : bG G) ∈ M → g = 0) ∧
  (∀ α : Ordinal.{0}, (Iio α).Countable →
    ∃ A : Set G, it (PG.ElementaryFive.D (e : G →+ bG G) M) A α
      ≠ it (PG.ElementaryFive.D (e : G →+ bG G) M) A (α + 1)) ∧
  (∃ B ∈ sSup (Cm (e : G →+ bG G) M), ∀ O ⊆ B, (0 : G) ∈ O → ¬ IsOpenMod (Cm (e : G →+ bG G) M) O) ∧
  (∃ O : Set G, IsOpenMod (Cm (e : G →+ bG G) M) O ∧ (0 : G) ∈ O ∧
    O ∉ @nhds G (quo (e : G →+ bG G) M.topologicalClosure) 0)

theorem chains_of_formula (t : ℕ → G) (tinj : Function.Injective t) (hne : ∃ g : G, g ≠ 0)
    (ht : ∀ p : ℕ → Ultrafilter ℕ, Function.Injective p → (∀ j, (p j : Filter ℕ) ≤ atTop) → ∀ x : ℕ → G,
      ∃ M : AddSubgroup (bG G), (M : Set (bG G)).Countable ∧ Dense (M : Set (bG G)) ∧
        (∀ g : G, (e g : bG G) ∈ M → g = 0) ∧
        ∀ I : Set ℕ, PG.ElementaryFive.D (e : G →+ bG G) M (t '' I)
          = t '' I ∪ {g | ∃ j, g = x j ∧ I ∈ p j}) :
    ∃ M : AddSubgroup (bG G), Strong M := by
  classical
  have : (atTop : Filter ℕ).NeBot := atTop_neBot
  set u : Ultrafilter ℕ := Ultrafilter.of atTop with hudef
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  haveI : Denumerable (List ℕ) := Denumerable.ofEncodableOfInfinite _
  let k : List ℕ ≃ ℕ := (Denumerable.eqv (List ℕ))
  let child : ℕ → ℕ → ℕ := fun j i => k (i :: k.symm j)
  have cinj : ∀ j, Function.Injective (child j) := by
    intro j a b h
    exact (List.cons.inj (k.injective h)).1
  let p : ℕ → Ultrafilter ℕ := fun j => u.map (child j)
  have pt : ∀ j, (p j : Filter ℕ) ≤ atTop := by
    intro j
    exact Tendsto.mono_left (cinj j).nat_tendsto_atTop hu
  have pr : ∀ j, range (child j) ∈ p j := fun j => mem_map.2 (Filter.univ_mem' fun i => ⟨i, rfl⟩)
  have pinj : Function.Injective p := by
    intro a b h
    obtain ⟨m, ⟨i, hi⟩, i', hi'⟩ := Ultrafilter.nonempty_of_mem (inter_mem (pr a) (h ▸ pr b : range (child b) ∈ p a))
    have h1 := k.injective (hi.trans hi'.symm)
    exact k.symm.injective (List.cons.inj h1).2
  obtain ⟨M, hc, hd, hG, hD⟩ := ht p pinj pt fun j => t j
  let φ : List ℕ → G := fun s => t (k s)
  have φinj : Function.Injective φ := fun a b h => k.injective (tinj h)
  have step : ∀ E : Set (List ℕ), PG.ElementaryFive.D (e : G →+ bG G) M (φ '' E) = φ '' (T u E) := by
    intro E
    have h1 : φ '' E = t '' (k '' E) := (image_image t k E).symm
    have h2 : ∀ s, (k '' E) ∈ p (k s) ↔ {i | (i :: s) ∈ E} ∈ u := by
      intro s
      have h3 : child (k s) ⁻¹' (k '' E) = {i | (i :: s) ∈ E} := by
        ext i
        simp only [child, mem_preimage, Equiv.symm_apply_apply, mem_setOf_eq]
        exact k.injective.mem_set_image
      show child (k s) ⁻¹' (k '' E) ∈ u ↔ _
      rw [h3]
    rw [h1, hD, ← h1, T, image_union]
    congr 1
    ext g
    constructor
    · rintro ⟨j, rfl, hj⟩
      refine ⟨k.symm j, ?_, by simp only [φ, Equiv.apply_symm_apply]⟩
      exact (h2 _).1 (by rwa [Equiv.apply_symm_apply])
    · rintro ⟨s, hs, rfl⟩
      exact ⟨k s, rfl, (h2 s).2 hs⟩
  have iter : ∀ (E : Set (List ℕ)) (α : Ordinal.{0}),
      it (PG.ElementaryFive.D (e : G →+ bG G) M) (φ '' E) α = φ '' (it (T u) E α) := by
    intro E α
    induction α using WellFoundedLT.induction with
    | _ α ih =>
      rw [it_eq, it_eq, image_union, image_iUnion]
      congr 1
      refine iUnion_congr fun δ => ?_
      rw [image_iUnion]
      refine iUnion_congr fun h => ?_
      rw [ih δ h, step]
  refine ⟨M, hc, hd, hG, fun α hα => ?_, ?_, ?_⟩
  · obtain ⟨A, _, h1, h2⟩ := tree u hu α hα []
    refine ⟨φ '' A, fun h => h1 ?_⟩
    rw [iter, iter] at h
    rw [φinj.image_injective h]
    exact h2
  · let A : Set (List ℕ) := {l | l.length = 2}
    have h1 : ([] : List ℕ) ∈ T u (T u A) := by
      refine Or.inr (Filter.univ_mem' fun i => Or.inr (Filter.univ_mem' fun j => ?_))
      rfl
    have h0 : ([] : List ℕ) ∉ T u A := by
      rintro (h | h)
      · exact absurd h (by simp [A])
      · obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem h
        exact absurd hi (by simp [A])
    refine second_strict (e : G →+ bG G) M (A := φ '' A) (g := φ []) ?_ ?_
    · rw [step, step]
      exact mem_image_of_mem _ h1
    · rw [step]
      intro h
      exact h0 (φinj.mem_set_image.1 h)
  · obtain ⟨g, hg⟩ := hne
    have hcl : (e g : bG G) ∈ M.topologicalClosure := by
      rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
      exact hd _
    exact PG.NonMetricFive.first_strict_kernel (e : G →+ bG G) M hG _ hg hcl

/-- Every `n G` is zero or infinite. -/
def ZeroOrInfinite (G : Type) [AddCommGroup G] : Prop :=
  ∀ n : ℕ, (∀ g : G, n • g = 0) ∨ (range fun g : G => n • g).Infinite

theorem strong_of_condition [Countable G] [Infinite G] (h : ZeroOrInfinite G) :
    ∃ M : AddSubgroup (bG G), Strong M := by
  have hne : ∃ g : G, g ≠ 0 := exists_ne 0
  by_cases hb : ∃ N : ℕ, 0 < N ∧ ∀ g : G, N • g = 0
  · have ex : AddMonoid.ExponentExists G := hb
    set N := AddMonoid.exponent G with hN
    have N0 : N ≠ 0 := ex.exponent_ne_zero
    have hNg : ∀ g : G, N • g = 0 := AddMonoid.exponent_nsmul_eq_zero
    have N1 : 1 < N := by
      rcases Nat.lt_or_ge 1 N with h1 | h1
      · exact h1
      have h2 : N = 1 := by omega
      obtain ⟨g, hg⟩ := hne
      have h3 := hNg g
      rw [h2, one_smul] at h3
      exact absurd h3 hg
    have big : ∀ p : ℕ, p.Prime → p ∣ N → (range fun g : G => (N / p) • g).Infinite := by
      intro p pp pN
      rcases h (N / p) with h1 | h1
      swap
      · exact h1
      have h2 : N ∣ N / p := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h1
      have h3 : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (by omega) pN) pp.pos
      have h4 := Nat.le_of_dvd h3 h2
      have h5 : N / p < N := Nat.div_lt_self (by omega) pp.one_lt
      omega
    obtain ⟨t, tinj, ht⟩ := bounded N N1 hNg big
    exact chains_of_formula t tinj hne ht
  · have hub : ∀ n : ℕ, 0 < n → ∃ g : G, n • g ≠ 0 := by
      intro n n0
      by_contra hc
      push Not at hc
      exact hb ⟨n, n0, hc⟩
    obtain ⟨t, tinj, ht⟩ := unbounded hub
    exact chains_of_formula t tinj hne ht

theorem classification [Countable G] [Infinite G] :
    (ZeroOrInfinite G ↔ ∃ M : AddSubgroup (bG G), (M : Set (bG G)).Countable ∧ Dense (M : Set (bG G)) ∧
      ∀ g : G, (e g : bG G) ∈ M → g = 0) ∧
    (ZeroOrInfinite G → ∃ M : AddSubgroup (bG G), Strong M) := by
  refine ⟨⟨fun h => ?_, ?_⟩, strong_of_condition⟩
  · obtain ⟨M, h1, h2, h3, _⟩ := strong_of_condition h
    exact ⟨M, h1, h2, h3⟩
  · rintro ⟨M, _, hd, hM⟩ n
    by_contra hc
    rw [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    push Not at h1
    exact nodense n (not_infinite.1 h2) h1 M hd hM

end BoundedFive
end PG
