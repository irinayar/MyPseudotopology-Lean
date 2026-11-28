import LeanCheck.PVGThreeConstructionComparisons
import LeanCheck.PVGThreeConstructionChoices
import LeanCheck.PVGThreeLqcStrict
import LeanCheck.PVGThreeShadowRate
import LeanCheck.PVGThreeLevelLayout
import LeanCheck.PVGThreeLevelCoverStatement

/-! Axiom and explicit-statement checks for the nine November 28 PVG requests. -/

#print axioms PVG.Three.Construction.theorem_4_19
#print axioms PVG.Three.Construction.growing_blocks_iff
#print axioms PVG.Three.Construction.choices_nonempty
#print axioms PVG.Three.not_finest_lqc_of_dominated
#print axioms PVG.Three.strict_lqc_refinement_of_dominated
#print axioms PVG.Three.one_class_hypotheses_of_window_avoidance
#print axioms PVG.Three.integer_dyadic_coeff_of_window_avoidance
#print axioms PVG.Three.Construction.not_window_avoidance_const
#print axioms PVG.Three.EnumerationRate.tendsto_gap_div_index_sq
#print axioms PVG.Three.EnumerationRate.tendsto_positive_full_enumeration
#print axioms PVG.Three.Shadow.tendsto_D_div_index_sq
#print axioms PVG.Three.rig_of_levels
#print axioms PVG.Three.not_rig_of_level_covers
#print axioms PVG.Three.theorem_4_21
#print axioms PVG.Three.LevelExample.BlockLayout.theorem_4_22
#print axioms PVG.Three.LevelExample.exists_rigid_dim_one_without_fixed_classes
#print axioms PVG.Three.squeeze_sufficient
#print axioms PVG.Three.squeeze_necessary
#print axioms PVG.Three.kGood_zero_of_fine

set_option pp.explicit true in
#check PVG.Three.uniform_cover_nhds
set_option pp.explicit true in
#check PVG.Three.gam_not_le_of_far
set_option pp.explicit true in
#check PVG.Three.not_finest_lqc_of_dominated
set_option pp.explicit true in
#check PVG.Three.strict_lqc_refinement_of_dominated
set_option pp.explicit true in
#check PVG.Three.Construction.theorem_4_19
set_option pp.explicit true in
#check PVG.Three.LevelExample.BlockLayout.theorem_4_22
set_option pp.explicit true in
#check PVG.Three.squeeze_sufficient
set_option pp.explicit true in
#check PVG.Three.squeeze_necessary
