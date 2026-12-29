import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice

/-! Abstract obstruction used in the uncountable direction of PVGjournal.
I indexes labels, J indexes pairs i < j, tag records the length-j prefix.
The application to Bohr pieces still needs the hypotheses below. -/
namespace PVGJournal
open Set
variable {I J X : Type} [Uncountable I] [Countable J]
  [TopologicalSpace X] [T2Space X] [Zero X] [Add X]

def pairs (x : I → J → X) (tag : I → J → ℕ) : Set (X × X) :=
  {p | ∃ a b j, a ≠ b ∧ tag a j = tag b j ∧ p = (x a j, x b j)}

omit [T2Space X] [Add X] in
theorem accumulates (x : I → J → X) (tag : I → J → ℕ)
    (near : ∀ V : Set X, IsOpen V → (0 : X) ∈ V → ∀ a, ∃ j, x a j ∈ V) :
    ((0 : X), (0 : X)) ∈ closure (pairs x tag) := by
  apply mem_closure_iff.mpr
  intro O hO hzero
  obtain ⟨U,V,hU,hV,hu,hv,hs⟩ := isOpen_prod_iff.mp hO 0 0 hzero
  have h := near (U ∩ V) (hU.inter hV) ⟨hu,hv⟩
  let j : I → J := fun a => Classical.choose (h a)
  have hj (a : I) : x a (j a) ∈ U ∩ V := Classical.choose_spec (h a)
  let code : I → J × ℕ := fun a => (j a, tag a (j a))
  have bad : ¬ Function.Injective code := fun hi => not_countable hi.countable
  unfold Function.Injective at bad
  obtain ⟨a,ha⟩ := not_forall.mp bad
  obtain ⟨b,hb⟩ := not_forall.mp ha
  obtain ⟨he,hne⟩ := not_imp.mp hb
  have e : j a = j b := congrArg Prod.fst he
  have t : tag a (j a) = tag b (j b) := congrArg Prod.snd he
  rw [← e] at t
  refine ⟨(x a (j a), x b (j a)), hs ⟨(hj a).1, ?_⟩, a,b,j a,hne,t,rfl⟩
  rw [e]
  exact (hj b).2

/-- Compact subsets detect closedness, the paper's Hausdorff k-space test. -/
def CompactTest (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ S : Set Y, (∀ C : Set Y, IsCompact C → IsClosed (S ∩ C)) → IsClosed S

theorem obstruction (x : I → J → X) (tag : I → J → ℕ)
    (near : ∀ V : Set X, IsOpen V → (0 : X) ∈ V → ∀ a, ∃ j, x a j ∈ V)
    (sep : ∀ a b j, a ≠ b → tag a j = tag b j → x a j + x b j ≠ 0)
    (closed : IsClosed ((fun p : X × X => p.1 + p.2) '' pairs x tag))
    (thin : ∀ C : Set (X × X), IsCompact C → (pairs x tag ∩ C).Finite)
    (hz : (0 : X) + 0 = 0) :
    ¬ Continuous (fun p : X × X => p.1 + p.2) ∧ ¬ CompactTest (X × X) := by
  have acc := accumulates x tag near
  have miss : (0 : X) ∉ ((fun p : X × X => p.1 + p.2) '' pairs x tag) := by
    rintro ⟨p, ⟨a,b,j,hne,ht,rfl⟩, he⟩
    exact sep a b j hne ht he
  constructor
  · intro hc
    have inc : pairs x tag ⊆ (fun p : X × X => p.1 + p.2) ⁻¹'
        ((fun p : X × X => p.1 + p.2) '' pairs x tag) := fun p hp => ⟨p,hp,rfl⟩
    have m := closure_minimal inc (closed.preimage hc) acc
    apply miss
    rw [← hz]
    exact m
  · intro hk
    have hc := hk (pairs x tag) (fun C hC => (thin C hC).isClosed)
    exact miss ⟨(0,0), hc.closure_eq ▸ acc, hz⟩

/- Each admissible pair of labels has only finitely many matching tags.
A set allowing only finitely many distinct label pairs has finite trace. -/
omit [Uncountable I] [Countable J] [TopologicalSpace X] [T2Space X] [Zero X] [Add X] in
theorem finiteTrace {Y : Type} (x : I → J → X) (tag : I → J → ℕ)
    (short : ∀ a b, a ≠ b → {j | tag a j = tag b j}.Finite)
    (f : X × X → Y) (C : Set Y)
    (few : {q : I × I | q.1 ≠ q.2 ∧ ∃ j, f (x q.1 j, x q.2 j) ∈ C}.Finite) :
    (f '' pairs x tag ∩ C).Finite := by
  let F : I × I → Set Y := fun q =>
    (fun j => f (x q.1 j, x q.2 j)) '' {j | tag q.1 j = tag q.2 j}
  have hf := few.biUnion (t := F) (fun q hq => (short q.1 q.2 hq.1).image _)
  apply hf.subset
  rintro y ⟨⟨p,⟨a,b,j,hab,ht,rfl⟩,rfl⟩,hc⟩
  exact mem_iUnion₂.mpr ⟨(a,b),⟨hab,j,hc⟩,j,ht,rfl⟩

/-- The two label bounds used in the paper imply the topological obstruction. -/
theorem fromPieceBounds (x : I → J → X) (tag : I → J → ℕ)
    (near : ∀ V : Set X, IsOpen V → (0 : X) ∈ V → ∀ a, ∃ j, x a j ∈ V)
    (short : ∀ a b, a ≠ b → {j | tag a j = tag b j}.Finite)
    (sep : ∀ a b j, a ≠ b → tag a j = tag b j → x a j + x b j ≠ 0)
    (P : Set (Set X))
    (finalTest : ∀ S : Set X, (∀ C ∈ P, (S ∩ C).Finite) → IsClosed S)
    (sumLabels : ∀ C ∈ P, {q : I × I | q.1 ≠ q.2 ∧ ∃ j, x q.1 j + x q.2 j ∈ C}.Finite)
    (labels : ∀ C : Set X, IsCompact C → {a | ∃ j, x a j ∈ C}.Finite)
    (hz : (0 : X) + 0 = 0) :
    ¬ Continuous (fun p : X × X => p.1 + p.2) ∧ ¬ CompactTest (X × X) := by
  apply obstruction x tag near sep _ _ hz
  · apply finalTest
    intro C hC
    exact finiteTrace x tag short (fun p => p.1 + p.2) C (sumLabels C hC)
  · intro C hC
    have h := (labels _ (hC.image continuous_fst)).prod (labels _ (hC.image continuous_snd))
    have hf := finiteTrace x tag short id C (h.subset (by
      rintro ⟨a,b⟩ ⟨_,j,hj⟩
      exact ⟨⟨j,_,hj,rfl⟩,⟨j,_,hj,rfl⟩⟩))
    simpa using hf

abbrev IndexPair := {p : ℕ × ℕ // p.1 < p.2}

omit [Uncountable I] [TopologicalSpace X] [T2Space X] [Add X] [Zero X] in
theorem near_of_colours (x : I → IndexPair → X) (a : I) (V : Set X)
    (r : ℕ) (colour : ℕ → Fin r)
    (same : ∀ j : IndexPair, colour j.val.1 = colour j.val.2 → x a j ∈ V) :
    ∃ j, x a j ∈ V := by
  have bad : ¬ Function.Injective colour :=
    fun h => (Infinite.not_finite (α := ℕ)) (Finite.of_injective colour h)
  unfold Function.Injective at bad
  obtain ⟨i,hi⟩ := not_forall.mp bad
  obtain ⟨j,hj⟩ := not_forall.mp hi
  obtain ⟨e,ne⟩ := not_imp.mp hj
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨⟨(i,j),h⟩,same ⟨(i,j),h⟩ e⟩
  · exact ⟨⟨(j,i),h⟩,same ⟨(j,i),h⟩ e.symm⟩

omit [Uncountable I] in
theorem short_of_prefix (bits : I → ℕ → Bool) (inj : Function.Injective bits)
    (tag : I → IndexPair → ℕ)
    (hprefix : ∀ a b j, tag a j = tag b j → ∀ k < j.val.2, bits a k = bits b k)
    (a b : I) (ne : a ≠ b) : {j | tag a j = tag b j}.Finite := by
  have diff : ¬ ∀ k, bits a k = bits b k := fun h => ne (inj (funext h))
  obtain ⟨k,hk⟩ := not_forall.mp diff
  have hbound (j : {j // tag a j = tag b j}) : j.val.val.2 ≤ k :=
    le_of_not_gt (fun h => hk (hprefix a b j.val j.property k h))
  let f : {j // tag a j = tag b j} → Fin (k+1) × Fin (k+1) :=
    fun j => (⟨j.val.val.1,Nat.lt_succ_of_le (le_trans j.val.property.le (hbound j))⟩,
      ⟨j.val.val.2,Nat.lt_succ_of_le (hbound j)⟩)
  apply _root_.Finite.of_injective f
  intro i j eq
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (congrArg (fun p => p.1.val) eq) (congrArg (fun p => p.2.val) eq)

end PVGJournal
#print axioms PVGJournal.short_of_prefix
#print axioms PVGJournal.near_of_colours
#print axioms PVGJournal.fromPieceBounds
#print axioms PVGJournal.obstruction

