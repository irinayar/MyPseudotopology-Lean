import LeanCheck.PVGFourCommonTerms
import LeanCheck.PVGFourSeparated
import LeanCheck.PVGFourDense
import LeanCheck.PVGFourDimension
import LeanCheck.PVGFourJoins
import LeanCheck.PVGFourHomomorphisms
import LeanCheck.PVGFourComplements
import LeanCheck.PVGFourCharacterized
import LeanCheck.PVGFourReflexive
import LeanCheck.PVGFourCountable
import LeanCheck.PVGFourDuality
import LeanCheck.PVGFourRigid

/-!
Prints the axioms used by the main declarations listed in `PVGfour_supplement/README.md`.
Run from the repository root:

    lake env lean PVGfour_supplement/PVGfourAxioms.lean
-/

open PVGFour

#print axioms PVGFour.finest_eq_bohr_iff
#print axioms PVGFour.not_euclid_of_unbounded
#print axioms PVGFour.not_join_bounded
#print axioms PVGFour.join_quotients
#print axioms PVGFour.join_geometric
#print axioms PVGFour.join_two_three
#print axioms PVGFour.join_interval_dense
#print axioms PVGFour.join_not_badly_approximable
#print axioms PVGFour.refinement_quotients
#print axioms PVGFour.refinement_geometric
#print axioms PVGFour.bogolyubov
#print axioms PVGFour.splits_unconditional
#print axioms PVGFour.common_unconditional
#print axioms PVGFour.sum_of_splits
#print axioms PVGFour.targets_of_quotients
#print axioms PVGFour.geometric_cover
#print axioms PVGFour.targets_of_dense
#print axioms PVGFour.targets_of_well
#print axioms PVGFour.dense_differences
#print axioms PVGFour.common_terms
#print axioms PVGFour.dimH_returns
#print axioms PVGFour.Quad.separated

#print axioms PVGFour.Hom.finest_serves
#print axioms PVGFour.Hom.eq_mul_of_continuous
#print axioms PVGFour.Hom.homomorphisms
#print axioms PVGFour.Hom.homomorphisms_closed
#print axioms PVGFour.Hom.isomorphic_iff
#print axioms PVGFour.Compl.closure_add
#print axioms PVGFour.Compl.tail_ultrafilter
#print axioms PVGFour.Compl.separated_of_null
#print axioms PVGFour.Compl.fibres_finite_iff

#print axioms PVGFour.Char.exists_far
#print axioms PVGFour.Char.avoid
#print axioms PVGFour.Char.characterized

#print axioms PVGFour.Reflexive.characters
#print axioms PVGFour.Reflexive.polar_sequence

#print axioms PVGFour.Countable.kronecker_bounded
#print axioms PVGFour.Countable.approximation
#print axioms PVGFour.Countable.small_character
#print axioms PVGFour.Countable.characters

#print axioms PVGFour.Duality.continuous_iff_mem
#print axioms PVGFour.Duality.quasi_convex
#print axioms PVGFour.Duality.isEmbedding_Coh
#print axioms PVGFour.Duality.character_Coh
#print axioms PVGFour.Duality.isEmbedding_Rnu

#print axioms PVGFour.Rigid.baire_compact_complete
#print axioms PVGFour.Rigid.isCompact_scaled
#print axioms PVGFour.Rigid.not_rigid
