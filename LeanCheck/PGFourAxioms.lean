import LeanCheck.PGFourGroupwise
import LeanCheck.PGFourCover
import LeanCheck.PGFourSums
import LeanCheck.PGFourClassify
import LeanCheck.PGFourFinite
import LeanCheck.PGFourVicinity
import LeanCheck.PGFourPretop
import LeanCheck.PGFourPretopEx
import LeanCheck.PGFourVicSeq
import LeanCheck.PGFourContinuum
import LeanCheck.PGFourQuotient
import LeanCheck.PGFourCoreflection
import LeanCheck.PGFourOrder
import LeanCheck.PGFourAllGroups
import LeanCheck.PGFourQuotSeq
import LeanCheck.PGFourDirected
import LeanCheck.PGFourSubgroupIdeal
import LeanCheck.PGFourMixed
import LeanCheck.PGFourSection
import LeanCheck.PGFourBohr
import LeanCheck.PGFourStrict
import LeanCheck.PGFourBalls
import LeanCheck.PGFourDense
import LeanCheck.PGFourCoref
import LeanCheck.PGFourMinimax
import LeanCheck.PGFourTop
import LeanCheck.PGFourWords
import LeanCheck.PGFourBohrSub
import LeanCheck.PGFourUncount
import LeanCheck.PGFourSmall
import LeanCheck.PGFourNormed

#print axioms PG.Groupwise.nxt_spec
#print axioms PG.Groupwise.nxt_mono
#print axioms PG.Groupwise.above_dense
#print axioms PG.Groupwise.above_cofinal
#print axioms PG.Groupwise.no_injection_of_groupwise
#print axioms PG.Groupwise.common_pfilter_of_groupwise
#print axioms PG.Groupwise.pfilter_modification_of_groupwise
#print axioms PG.Groupwise.exists_open_not_nhds_of_copies
#print axioms PG.Cover.notFinDom_iff
#print axioms PG.Cover.notFinDom_below
#print axioms PG.Cover.uncovered_of_meets
#print axioms PG.Cover.uncovered_of_bounded
#print axioms PG.Cover.exists_above
#print axioms PG.Cover.no_injection_of_uncovered
#print axioms PG.Cover.common_pfilter_of_uncovered
#print axioms PG.Cover.pfilter_modification_of_uncovered
#print axioms PG.Sums.terms_mem
#print axioms PG.Sums.exists_terms
#print axioms PG.Sums.vector_of_sum
#print axioms PG.Sums.few_small
#print axioms PG.Sums.exists_open_not_nhds
#print axioms PG.Sums.not_isGroupTopology
#print axioms PG.Classify.H_mem
#print axioms PG.Classify.diff_mem
#print axioms PG.Classify.diff_small
#print axioms PG.Classify.exists_disjoint_members
#print axioms PG.Classify.not_group_of_sep
#print axioms PG.Classify.sumL_mem_of_base
#print axioms PG.Classify.total_mem
#print axioms PG.Classify.genFam_eq_of_one
#print axioms PG.Classify.classification
#print axioms PG.FiniteFam.diff_small_family
#print axioms PG.FiniteFam.not_group_of_sep_family
#print axioms PG.FiniteFam.lattice_mem
#print axioms PG.FiniteFam.classification_family
#print axioms PG.Vicinity.sparse_strict

#print axioms PG.open_subset_of_pretopological
#print axioms PG.sparse_of_not_pretopological
#print axioms PG.pretopological_iff_open_base
#print axioms PG.PretopEx.exists_countable_closed
#print axioms PG.PretopEx.Countably.admissible
#print axioms PG.PretopEx.Countably.vicinity_le_nhds
#print axioms PG.PretopEx.Countably.not_pretopological
#print axioms PG.PretopEx.Countably.tight
#print axioms PG.PretopEx.Bounded.admissible
#print axioms PG.PretopEx.Bounded.cofinal
#print axioms PG.PretopEx.Bounded.vicinity_le_nhds
#print axioms PG.PretopEx.Bounded.not_pretopological
#print axioms PG.VicSeq.exists_disjoint
#print axioms PG.VicSeq.no_vicinity_sequence
#print axioms PG.Continuum.vicinity_no_sequence
#print axioms PG.Continuum.bound_sharp
#print axioms PG.Quot.quot_subset
#print axioms PG.Quot.quotient_eq_iff
#print axioms PG.Quot.quotient_eq_of_compact_add
#print axioms PG.QuotEx.admissible
#print axioms PG.QuotEx.equal
#print axioms PG.QuotEx.no_single
#print axioms PG.NoCore.admissible
#print axioms PG.NoCore.adic_t2
#print axioms PG.NoCore.col_converges
#print axioms PG.NoCore.few_terms
#print axioms PG.NoCore.no_coarsest
#print axioms PG.Order.psum_eq
#print axioms PG.Order.classification_psum
#print axioms PG.Order.classification_family_psum
#print axioms PG.NoCoreAll.exists_sparse
#print axioms PG.NoCoreAll.admissible
#print axioms PG.NoCoreAll.top_t2
#print axioms PG.NoCoreAll.no_coarsest
#print axioms PG.NoCoreAll.every_infinite_group
#print axioms PG.NoCoreAll.no_ideal_of_finite
#print axioms PG.Quot.quotient_eq_iff_seq
#print axioms PG.NoCoreAll.directed
#print axioms PG.NoCoreAll.no_minimal
#print axioms PG.NoCoreAll.chain
#print axioms PG.SubIdeal.opening_inK
#print axioms PG.SubIdeal.coarsest_iff
#print axioms PG.SubIdeal.RatEx.admissible
#print axioms PG.SubIdeal.RatEx.adic_t2
#print axioms PG.SubIdeal.RatEx.generated
#print axioms PG.SubIdeal.RatEx.no_coarsest
#print axioms PG.Mixed.conv_iff
#print axioms PG.Mixed.le_gammaTop_iff
#print axioms PG.Mixed.gamma_finest
#print axioms PG.Mixed.coarsest_of_multiples
#print axioms PG.Mixed.bdd_adm
#print axioms PG.Mixed.norm_below
#print axioms PG.Mixed.norm_coarsest
#print axioms PG.Mixed.norm_pretop_iff
#print axioms PG.Mixed.xi_eq_norm
#print axioms PG.Mixed.eq_normTop
#print axioms PG.Section4.lifted_no_coreflection
#print axioms PG.Section4.chart
#print axioms PG.Section4.bog_rank
#print axioms PG.Section4.finite_rank_of_no_indep
#print axioms PG.Section4.case_quot
#print axioms PG.Section4.no_coreflection_of_quotient
#print axioms PG.Section4.no_coreflection_rat
#print axioms PG.Section4Bohr.additive_of_mem_K
#print axioms PG.Section4Bohr.K_torsionfree
#print axioms PG.Section4Bohr.bohr_null
#print axioms PG.Section4Bohr.bohr_coarsest
#print axioms PG.Section4Bohr.bog_of_dense
#print axioms PG.Section4Bohr.bohr_coarsest_int
#print axioms PG.Section4Bohr.indiscrete_not_pretopological
#print axioms PG.Strict.null_iff_genFam
#print axioms PG.Strict.isOpenMod'_iff
#print axioms PG.Strict.strict_of_escape
#print axioms PG.Strict.escape_of_ppoints
#print axioms PG.Strict.strict_of_ppoints
#print axioms PG.Strict.strict_of_length
#print axioms PG.Strict.strict_of_balls
#print axioms PG.Strict.pretop_of_uniform
#print axioms PG.Dense.strict_of_family
#print axioms PG.Dense.escape_iff
#print axioms PG.Dense.small_nbhd
#print axioms PG.Dense.countable_limits
#print axioms PG.Dense.strict_of_large
#print axioms PG.Dense.strict_of_dense_int
#print axioms PG.CorefFour.hasCoref_iff
#print axioms PG.CorefFour.kmem_meet
#print axioms PG.CorefFour.coarsest_of_minimal
#print axioms PG.CorefFour.no_minimal_of_no_coreflection
#print axioms PG.CorefFour.kmem_pair
#print axioms PG.CorefFour.every_infinite_group_no_coreflection
#print axioms PG.CorefFour.nocoref_generated
#print axioms PG.MinimaxFour.artinian_of_socle
#print axioms PG.MinimaxFour.artinian_of_torsion
#print axioms PG.MinimaxFour.exists_indep_quotient
#print axioms PG.MinimaxFour.nonminimax_no_coreflection
#print axioms PG.TopFour.reindex
#print axioms PG.TopFour.ppoint_map_iff
#print axioms PG.TopFour.genFam_neg
#print axioms PG.TopFour.distinct_tops
#print axioms PG.WordsFour.unique_limits
#print axioms PG.WordsFour.coreflection_discrete
#print axioms PG.WordsFour.strict
#print axioms PG.WordsFour.private_set
#print axioms PG.WordsFour.ppoint_group
#print axioms PG.WordsFour.not_ppoint_not_group
#print axioms PG.WordsFour.exists_not_ppoint
#print axioms PG.WordsFour.exists_three_filters
#print axioms PG.BohrSub.bohr_group
#print axioms PG.BohrSub.open_in_iff
#print axioms PG.BohrSub.coarsest_iff
#print axioms PG.BohrSub.opening_coarsest
#print axioms PG.BohrSub.Jfg_adm
#print axioms PG.BohrSub.fg_coarsest_iff
#print axioms PG.BohrSub.torsion_iff_rank
#print axioms PG.BohrSub.rat_coarsest
#print axioms PG.BohrSub.rat_strict
#print axioms PG.UncountFour.sig_map
#print axioms PG.UncountFour.vic_iff
#print axioms PG.UncountFour.open_iff
#print axioms PG.UncountFour.extend
#print axioms PG.UncountFour.ppoint_group_all
#print axioms PG.UncountFour.three_of_data
#print axioms PG.UncountFour.three_of
#print axioms PG.UncountFour.many_free
#print axioms PG.UncountFour.many_not_ppoint
#print axioms PG.UncountFour.continuum_many
#print axioms PG.SmallFour.not_nhds_of_escape
#print axioms PG.SmallFour.strict_of_large'
#print axioms PG.SmallFour.no_seq
#print axioms PG.SmallFour.no_countable_base
#print axioms PG.SmallFour.strict_of_seq
#print axioms PG.SmallFour.length_example
#print axioms PG.SmallFour.not_countably_generated
#print axioms PG.SmallFour.not_countably_tight
#print axioms PG.SmallFour.nocore_countably_generated
#print axioms PG.SmallFour.nocore_countable_base
#print axioms PG.SmallFour.allgroups_countably_generated
#print axioms PG.SmallFour.allgroups_countable_base
#print axioms PG.SmallFour.nocore_no_minimal
#print axioms PG.SmallFour.bot_group
#print axioms PG.SmallFour.bot_inK
#print axioms PG.SmallFour.eq_bot_of_zero
#print axioms PG.SmallFour.discrete_of_finite_subgroups
#print axioms PG.SmallFour.rational_usual
#print axioms PG.SmallFour.mem_zmultiples_of_order
#print axioms PG.SmallFour.prufer_proper_finite
#print axioms PG.SmallFour.bohr_induced
#print axioms PG.NormedFour.balls_gens
#print axioms PG.NormedFour.balls_bdd
#print axioms PG.NormedFour.balls_cofinal
#print axioms PG.NormedFour.mixed_base
#print axioms PG.NormedFour.wstar_group
#print axioms PG.NormedFour.wstar_t2
#print axioms PG.NormedFour.wstar_smul
#print axioms PG.NormedFour.norm_le_wstar
#print axioms PG.NormedFour.wstar_tight
#print axioms PG.NormedFour.wstar_ne_norm
#print axioms PG.NormedFour.weakstar
#print axioms PG.NormedFour.weakstar_not_nbhd
