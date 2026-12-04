import LeanCheck.PVGFourCommonTerms
import LeanCheck.PVGFourSeparated
import LeanCheck.PVGFourDense
import LeanCheck.PVGFourDimension
import LeanCheck.PVGFourJoins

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
