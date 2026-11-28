import LeanCheck.PVGThreeBlockLayout
import LeanCheck.PVGThreeLevelExampleClasses
import LeanCheck.PVGThreeLevelExampleRigidity
import LeanCheck.PVGThreeLevelExampleChoices

/-!
# Theorem 4.22 for the article's repeated-block layout

`BlockLayout` uses the paper's positive construction indices and zero-based block
numbers. Every admissible repeated-block layout gives the asserted properties
for every admissible enumeration and choice of heights. A concrete layout and
canonical admissible choices also give a closed existential example.
-/

open Filter Topology Set
namespace PVG.Three
open Two Q95 Lac
namespace LevelExample
namespace BlockLayout

noncomputable def toMd (B : BlockLayout) : Md where
  nu := B.modulus
  two := B.modulus_two
  omitted := B.omitted
  omitted_lt := B.omitted_lt
  small := B.modulus_small

theorem hasFarBlocks (B : BlockLayout) : @HasFarBlocks B.toMd := B.far_blocks

/-- The full assertion for every admissible pair enumeration and square heights. -/
theorem theorem_4_22 (B : BlockLayout) :
    letI : Md := B.toMd
    ∀ C : Choices, letI : Choices := C
      StrictMono L ∧ dimH {a | InA (dyseq L) sT a} = 1 ∧ Rig (dyseq L) ∧
        ∀ c : ℕ, ¬ ClassesCondition L c := by
  letI : Md := B.toMd
  intro C
  letI : Choices := C
  exact ⟨L_mono, dimH_coeff, rig_shifted, fun c => no_fixed_classes B.hasFarBlocks c⟩

noncomputable def exponentSequence (B : BlockLayout) : ℕ → ℕ :=
  letI : Md := B.toMd
  letI : Choices := canonicalChoices
  L

theorem exponentSequence_properties (B : BlockLayout) :
    StrictMono B.exponentSequence ∧
      dimH {a | InA (dyseq B.exponentSequence) sT a} = 1 ∧
      Rig (dyseq B.exponentSequence) ∧
      ∀ c : ℕ, ¬ ClassesCondition B.exponentSequence c := by
  letI : Md := B.toMd
  exact B.theorem_4_22 canonicalChoices

end BlockLayout

/-- A closed example, with no construction-existence assumption. -/
theorem exists_rigid_dim_one_without_fixed_classes :
    ∃ L : ℕ → ℕ, StrictMono L ∧ dimH {a | InA (dyseq L) sT a} = 1 ∧
      Rig (dyseq L) ∧ ∀ c : ℕ, ¬ ClassesCondition L c :=
  ⟨BlockLayout.standard.exponentSequence, BlockLayout.standard.exponentSequence_properties⟩

end LevelExample
end PVG.Three
