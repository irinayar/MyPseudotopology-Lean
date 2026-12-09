import Mathlib
import LeanCheck.PGSixCross
import LeanCheck.PGSixGaps

/-!
# PGsix: limits along a homomorphism (Lean check of `prop:limits` and of the argument of
`cor:bohrdense`)

* `limits_core`, `limits_add`, `limits_sub`: if `V_E` is the vicinity filter of a PG, `φ : G →+ K`
  is a homomorphism into a topological additive group, and `x`, `y` are injective sequences in `E`
  with `φ ∘ x → a`, `φ ∘ y → b`, then `a + b` and `a - b` lie in the closure of `φ '' (E ∪ {0})`.
* `odd_obstruction`: for `T` an infinite set of odd integers and `E = (2ℤ ∪ T) \ {0}`, a homomorphism
  `φ : ℤ →+ K` into a compact first-countable group, an open `N ∋ φ c` with `c` odd, such that every
  `n` with `φ n ∈ N` is odd and outside `T`: then `V_E` is not the vicinity filter of any PG
  convergence on `ℤ`. With `K = (ℝ/ℤ)^k × ℤ/2` and characters this is Corollary `cor:bohrdense`;
  the description by characters is not formalized.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set Filter Topology

namespace PG
namespace LimitsSix

/-- An infinite subset of the range of a sequence has an infinite set of indices. -/
theorem indices_infinite {α : Type*} {x : ℕ → α} {X' : Set α} (hX'x : X' ⊆ range x)
    (hX' : X'.Infinite) : {n | x n ∈ X'}.Infinite := by
  intro hfin
  apply hX'
  refine (hfin.image x).subset ?_
  intro g hg
  obtain ⟨n, rfl⟩ := hX'x hg
  exact ⟨n, hg, rfl⟩

section
variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [TopologicalSpace K]
  [IsTopologicalAddGroup K]

theorem limits_core {Conv : Filter G → G → Prop} (hC : IsPGConv Conv) {E : Set G}
    (hE0 : (0 : G) ∉ E) (hV : CrossSix.IsVicinityOf Conv E)
    (σ : G →+ G) (hσ : ∀ F : Filter G, Conv F 0 → Conv (Filter.map σ F) 0)
    (ψ : K →+ K) (hψ : Continuous ψ) (φ : G →+ K) (hcomm : ∀ g, φ (σ g) = ψ (φ g))
    {x y : ℕ → G} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxE : ∀ n, x n ∈ E) (hyE : ∀ n, y n ∈ E) {a b : K}
    (ha : Tendsto (fun n => φ (x n)) atTop (𝓝 a)) (hb : Tendsto (fun n => φ (y n)) atTop (𝓝 b)) :
    a + ψ b ∈ closure (φ '' insert 0 E) := by
  obtain ⟨X', hX'X, Y', hY'Y, hX', hY', hsum⟩ :=
    CrossSix.cross_two hC hV hE0 σ hσ (by rintro _ ⟨n, rfl⟩; exact hxE n)
      (by rintro _ ⟨n, rfl⟩; exact hyE n) (infinite_range_of_injective hx)
      (infinite_range_of_injective hy)
  have hA := indices_infinite hX'X hX'
  have hB := indices_infinite hY'Y hY'
  set eA := Nat.nth (fun n => x n ∈ X') with heA
  set eB := Nat.nth (fun n => y n ∈ Y') with heB
  have hmA : ∀ n, x (eA n) ∈ X' := fun n => Nat.nth_mem_of_infinite hA n
  have hmB : ∀ n, y (eB n) ∈ Y' := fun n => Nat.nth_mem_of_infinite hB n
  have tA : Tendsto eA atTop atTop := (Nat.nth_strictMono hA).tendsto_atTop
  have tB : Tendsto eB atTop atTop := (Nat.nth_strictMono hB).tendsto_atTop
  have hlim : Tendsto (fun n => φ (x (eA n)) + ψ (φ (y (eB n)))) atTop (𝓝 (a + ψ b)) :=
    (ha.comp tA).add ((hψ.tendsto b).comp (hb.comp tB))
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  refine ⟨x (eA n) + σ (y (eB n)), hsum _ (hmA n) _ (hmB n), ?_⟩
  simp only [map_add, hcomm]

/-- **Proposition `prop:limits`**, the sum. -/
theorem limits_add {Conv : Filter G → G → Prop} (hC : IsPGConv Conv) {E : Set G}
    (hE0 : (0 : G) ∉ E) (hV : CrossSix.IsVicinityOf Conv E) (φ : G →+ K)
    {x y : ℕ → G} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxE : ∀ n, x n ∈ E) (hyE : ∀ n, y n ∈ E) {a b : K}
    (ha : Tendsto (fun n => φ (x n)) atTop (𝓝 a)) (hb : Tendsto (fun n => φ (y n)) atTop (𝓝 b)) :
    a + b ∈ closure (φ '' insert 0 E) := by
  simpa using limits_core hC hE0 hV (AddMonoidHom.id G) (fun F hF => by simpa using hF)
    (AddMonoidHom.id K) continuous_id φ (fun g => rfl) hx hy hxE hyE ha hb

/-- **Proposition `prop:limits`**, the difference. -/
theorem limits_sub {Conv : Filter G → G → Prop} (hC : IsPGConv Conv) {E : Set G}
    (hE0 : (0 : G) ∉ E) (hV : CrossSix.IsVicinityOf Conv E) (φ : G →+ K)
    {x y : ℕ → G} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxE : ∀ n, x n ∈ E) (hyE : ∀ n, y n ∈ E) {a b : K}
    (ha : Tendsto (fun n => φ (x n)) atTop (𝓝 a)) (hb : Tendsto (fun n => φ (y n)) atTop (𝓝 b)) :
    a - b ∈ closure (φ '' insert 0 E) := by
  have e : (⇑(-AddMonoidHom.id G)) = fun z : G => -z := by funext z; simp
  have h := limits_core hC hE0 hV (-AddMonoidHom.id G)
    (fun F hF => by rw [e]; simpa using hC.neg F 0 hF) (-AddMonoidHom.id K) continuous_neg φ
    (fun g => by simp) hx hy hxE hyE ha hb
  simpa [sub_eq_add_neg] using h

end

/-- **The argument of Corollary `cor:bohrdense`**, for any homomorphism `φ : ℤ →+ K` into a compact
first-countable group and an open set `N`. -/
theorem odd_obstruction {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [FirstCountableTopology K]
    {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) {T : Set ℤ}
    (hTodd : ∀ t ∈ T, t % 2 = 1) (hT : T.Infinite) (φ : ℤ →+ K) {N : Set K} (hN : IsOpen N)
    {c : ℤ} (hcN : φ c ∈ N) (hNS : ∀ n, φ n ∈ N → n % 2 = 1 ∧ n ∉ T) :
    ¬ CrossSix.IsVicinityOf Conv (GapsSix.E T) := by
  intro hV
  have hE0 : (0 : ℤ) ∉ GapsSix.E T := fun h => h.2 rfl
  have hc := hNS c hcN
  -- an injective sequence in `T`
  let e := hT.natEmbedding T
  let y : ℕ → ℤ := fun n => (e n : ℤ)
  have hy : Function.Injective y := fun m n h => e.injective (Subtype.ext h)
  have hyT : ∀ n, y n ∈ T := fun n => (e n).2
  obtain ⟨b, -, s, hs, hb⟩ := (isCompact_univ (X := K)).tendsto_subseq
    (x := fun n => φ (y n)) (fun n => mem_univ _)
  -- the even sequence `c - y (s n)`
  let x : ℕ → ℤ := fun n => c - y (s n)
  have hx : Function.Injective x := fun m n h => hs.injective (hy (by simpa [x] using h))
  have hxE : ∀ n, x n ∈ GapsSix.E T := by
    intro n
    have h1 := hTodd _ (hyT (s n))
    have h2 : y (s n) ≠ c := fun h => hc.2 (h ▸ hyT (s n))
    refine ⟨Or.inl ?_, ?_⟩
    · simp only [mem_ofPred_eq, x]; omega
    · simp only [mem_singleton_iff, x]; omega
  have hyE : ∀ n, y (s n) ∈ GapsSix.E T := by
    intro n
    have h1 := hTodd _ (hyT (s n))
    exact ⟨Or.inr (hyT (s n)), by simp only [mem_singleton_iff]; omega⟩
  have hbs : Tendsto (fun n => φ (y (s n))) atTop (𝓝 b) := hb
  have hxs : Tendsto (fun n => φ (x n)) atTop (𝓝 (φ c - b)) := by
    simpa [x, map_sub] using (tendsto_const_nhds (x := φ c)).sub hbs
  have hcl := limits_add hC hE0 hV φ hx (hy.comp hs.injective) hxE hyE hxs hbs
  rw [sub_add_cancel] at hcl
  obtain ⟨_, hmN, ⟨m, hmS, rfl⟩⟩ := mem_closure_iff.1 hcl N hN hcN
  obtain ⟨hmodd, hmT⟩ := hNS m hmN
  rcases hmS with h0 | ⟨h | h, -⟩
  · rw [h0] at hmodd; simp at hmodd
  · simp only [mem_ofPred_eq] at h; omega
  · exact hmT h

end LimitsSix
end PG
