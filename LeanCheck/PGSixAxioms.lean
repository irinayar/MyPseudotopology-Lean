import LeanCheck.PGSixVicinity
import LeanCheck.PGSixSemigroup
import LeanCheck.PGSixUncountable
import LeanCheck.PGSixMetric
import LeanCheck.PGSixSmall
import LeanCheck.PGSixSmallSemi
import LeanCheck.PGSixWhich
import LeanCheck.PGSixNormedGroup
import LeanCheck.PGSixCross
import LeanCheck.PGSixBlocks
import LeanCheck.PGSixThick
import LeanCheck.PGSixGaps
import LeanCheck.PGSixSymm
import LeanCheck.PGSixLimits
import LeanCheck.PGSixExamples
import LeanCheck.PGSixDilation
import LeanCheck.PGSixPrimes

/-! Axioms used by the PGsix modules. -/

#print axioms PG.VicinitySix.vicinity_not_neighbourhood
#print axioms PG.VicinitySix.weakStar_vicinity_not_neighbourhood
#print axioms PG.SemiSix.nbhds_iff_uniform
#print axioms PG.SemiSix.semigroup_of_nbhds
#print axioms PG.SemiSix.add_mem_finer
#print axioms PG.SemiSix.lam_add
#print axioms PG.SemiSix.mem_vicU_iff
#print axioms PG.SemiSix.finiteIndex
#print axioms PG.SemiSix.not_semigroup_metrizable
#print axioms PG.UncountSix.exists_group
#print axioms PG.UncountSix.consequences
#print axioms PG.UncountSix.continuum_le_card
#print axioms PG.SemiSix.not_semigroup_metrizable_small
#print axioms PG.UncountSix.continuum_le_inter
#print axioms PG.MetricSix.closed_semigroup
#print axioms PG.MetricSix.not_semigroup_infinite_index
#print axioms PG.MetricSix.not_semigroup_index_three
#print axioms PG.MetricSix.index_two
#print axioms PG.MetricSix.bohr_example
#print axioms PG.SmallSix.haar_average
#print axioms PG.SmallSix.null_holes
#print axioms PG.SmallSix.not_semigroup_small_infinite
#print axioms PG.SmallSix.not_semigroup_small_finite
#print axioms PG.SmallSix.not_semigroup_countable_infinite
#print axioms PG.SmallSix.not_semigroup_countable_finite
#print axioms PG.WhichSix.condition_of_meets
#print axioms PG.WhichSix.meets_of_condition
#print axioms PG.WhichSix.which_groups
#print axioms PG.WhichSix.consequences
#print axioms PG.WhichSix.continuum_le_closure_prime
#print axioms PG.WhichSix.exists_dense_character
#print axioms PG.WhichSix.closure_countable_le
#print axioms PG.WhichSix.card_le_closure
#print axioms PG.WhichSix.card_le_of_meets
#print axioms PG.WhichSix.torsion_finite
#print axioms PG.WhichSix.meets_general

#print axioms PG.NormedGroupSix.group_vicinity_not_neighbourhood
#print axioms PG.CrossSix.cross_two
#print axioms PG.CrossSix.one_sided
#print axioms PG.CrossSix.subgroup_add_sparse
#print axioms PG.BlocksSix.lacunary_blocks
#print axioms PG.ThickSix.isVicinityOf_congr
#print axioms PG.ThickSix.thick_blocks
#print axioms PG.GapsSix.gaps_below
#print axioms PG.GapsSix.gaps_above
#print axioms PG.SymmSix.diff_neg_finite
#print axioms PG.LimitsSix.limits_add
#print axioms PG.LimitsSix.limits_sub
#print axioms PG.LimitsSix.odd_obstruction
#print axioms PG.ExamplesSix.density_one
#print axioms PG.ExamplesSix.thue_morse
#print axioms PG.DilationSix.dilation_finite
#print axioms PG.PrimesSix.tpgen
#print axioms PG.PrimesSix.tpmod3
#print axioms PG.PrimesSix.prime_dvd_pow_add
#print axioms PG.PrimesSix.prime_dvd_sq_add_three_sq
#print axioms PG.PrimesSix.tpquad
#print axioms PG.PrimesSix.isSquare_of_dvd_sq_add
