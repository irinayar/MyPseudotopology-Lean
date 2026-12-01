import LeanCheck.PGFiveBelow
import LeanCheck.PGFiveTall
import LeanCheck.PGFiveQuot
import LeanCheck.PGFiveStrict
import LeanCheck.PGFiveNonMetric
import LeanCheck.PGFiveReflect
import LeanCheck.PGFiveBohr
import LeanCheck.PGFiveOneBohr
import LeanCheck.PGFiveDense
import LeanCheck.PGFiveRankTwo
import LeanCheck.PGFiveRankOne
import LeanCheck.PGFiveAdherence
import LeanCheck.PGFiveElementary
import LeanCheck.PGFiveUnbounded
import LeanCheck.PGFiveBounded

/-! Axioms used by the PGfive modules. -/

#print axioms PG.BelowFive.tendsto_lam
#print axioms PG.BelowFive.lam_eq
#print axioms PG.BelowFive.lam_pure
#print axioms PG.BelowFive.lam_neg
#print axioms PG.BelowFive.lam_sum
#print axioms PG.BelowFive.exists_lam
#print axioms PG.BelowFive.beta_group
#print axioms PG.BelowFive.beta_nhds
#print axioms PG.BelowFive.le_beta_iff
#print axioms PG.BelowFive.le_sum_of_lam
#print axioms PG.BelowFive.Cm_nullFamily
#print axioms PG.BelowFive.pure_mem_iff
#print axioms PG.BelowFive.beta_null
#print axioms PG.BelowFive.classify
#print axioms PG.BelowFive.mem_limits_Cm
#print axioms PG.BelowFive.quo_group
#print axioms PG.BelowFive.le_quo_nhds_iff
#print axioms PG.BelowFive.core_closed
#print axioms PG.BelowFive.le_of_ultra
#print axioms PG.BelowFive.le_quo_core
#print axioms PG.BelowFive.quo_mono
#print axioms PG.BelowFive.core_quo
#print axioms PG.BelowFive.kmem_iff_core
#print axioms PG.BelowFive.kmem_iff_le
#print axioms PG.BelowFive.hasCoref_iff_largest
#print axioms PG.BelowFive.receives_iff
#print axioms PG.BelowFive.finite_of_countable_closed
#print axioms PG.BelowFive.hasCoref_countable
#print axioms PG.BelowFive.hasCoref_fg
#print axioms PG.BelowFive.lam_sig
#print axioms PG.BelowFive.hasCoref_generated
#print axioms PG.TallFive.vicinity_eq_iff_tall
#print axioms PG.TallFive.open_iff
#print axioms PG.TallFive.receives_iff
#print axioms PG.TallFive.pretop_iff
#print axioms PG.TallFive.discrete_of_countable_lc
#print axioms PG.TallFive.no_compact_nhds
#print axioms PG.TallFive.compact_admissible
#print axioms PG.TallFive.compact_tall
#print axioms PG.TallFive.compact_not_pretop
#print axioms PG.TallFive.closed_half
#print axioms PG.TallFive.sm_add
#print axioms PG.TallFive.compact_discrete
#print axioms PG.QuotFive.eq_of_precompact
#print axioms PG.QuotFive.Metric.admissible
#print axioms PG.QuotFive.Metric.differ
#print axioms PG.QuotFive.Metric.lifts
#print axioms PG.QuotFive.Metric.not_small_univ
#print axioms PG.QuotFive.Bohr.admissible
#print axioms PG.QuotFive.Bohr.countably_generated
#print axioms PG.QuotFive.Bohr.differ
#print axioms PG.QuotFive.Bohr.eventually_zero
#print axioms PG.QuotFive.Bohr.lifts
#print axioms PG.QuotFive.Metric.N_closed
#print axioms PG.QuotFive.Bohr.N_closed
#print axioms PG.StrictFive.mem_vicinity
#print axioms PG.StrictFive.seq_to
#print axioms PG.StrictFive.null_seq
#print axioms PG.StrictFive.second_strict
#print axioms PG.StrictFive.first_strict
#print axioms PG.StrictFive.not_pretopological
#print axioms PG.NonMetricFive.second_strict_nonopen
#print axioms PG.NonMetricFive.first_strict_kernel
#print axioms PG.ReflectFive.exists_quotient
#print axioms PG.ReflectFive.second_strict_firstCountable
#print axioms PG.BohrFive.noSeq_of_characters
#print axioms PG.BohrFive.noSeq_bohr
#print axioms PG.BohrFive.exists_closed_discrete
#print axioms PG.BohrFive.compact_finite
#print axioms PG.BohrFive.eventually_const
#print axioms PG.BohrFive.not_countably_generated_nhds
#print axioms PG.BohrFive.not_countably_generated_vicinity
#print axioms PG.OneBohrFive.kronecker
#print axioms PG.OneBohrFive.dense_e
#print axioms PG.OneBohrFive.exists_a
#print axioms PG.OneBohrFive.one_bohr
#print axioms PG.DenseFive.coeffs
#print axioms PG.DenseFive.left_inverse
#print axioms PG.DenseFive.dense_data
#print axioms PG.DenseFive.D_coord
#print axioms PG.DenseFive.three_filters
#print axioms PG.DenseFive.exists_cycle
#print axioms PG.RankTwoFive.left_inverse
#print axioms PG.RankTwoFive.dense_data
#print axioms PG.RankTwoFive.D_line
#print axioms PG.RankTwoFive.mem_D_even
#print axioms PG.RankTwoFive.three_filters
#print axioms PG.RankOneFive.interp
#print axioms PG.RankOneFive.indep
#print axioms PG.RankOneFive.kap_irr
#print axioms PG.RankOneFive.exists_h
#print axioms PG.RankOneFive.rank_one
#print axioms PG.RankOneFive.adherence
#print axioms PG.RankOneFive.tree
#print axioms PG.RankOneFive.long_chains
#print axioms PG.ElementaryFive.elementary
#print axioms PG.ElementaryFive.elementary_long_chains
#print axioms PG.ElementaryFive.sum_adherence
#print axioms PG.ElementaryFive.second_strict
#print axioms PG.UnboundedFive.dense_of_ann
#print axioms PG.UnboundedFive.indep
#print axioms PG.UnboundedFive.formula
#print axioms PG.UnboundedFive.data_infinite
#print axioms PG.UnboundedFive.data_torsion
#print axioms PG.UnboundedFive.unbounded
#print axioms PG.UnboundedFive.unbounded_long_chains
#print axioms PG.BoundedFive.nodense
#print axioms PG.BoundedFive.exists_independent
#print axioms PG.BoundedFive.exists_embedding
#print axioms PG.BoundedFive.baer_sum
#print axioms PG.BoundedFive.indepN
#print axioms PG.BoundedFive.core
#print axioms PG.BoundedFive.bounded
#print axioms PG.BoundedFive.chains_of_formula
#print axioms PG.BoundedFive.strong_of_condition
#print axioms PG.BoundedFive.classification
