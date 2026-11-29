import LeanCheck.ThreePrimesIndepM20

/-! Axiom check for the counting modules M18, M19 and M20. -/

#print axioms ThreePrimesCountsM18.tight
#print axioms ThreePrimesCountsM18.levels
#print axioms ThreePrimesCountsM18.ray_bound
#print axioms ThreePrimesLinesM19.line_bound
#print axioms ThreePrimesLinesM19.planar_count
#print axioms ThreePrimesLinesM19.cross_bounds
#print axioms ThreePrimesIndepM20.block_bound
#print axioms ThreePrimesIndepM20.prefix_bound
#print axioms ThreePrimesIndepM20.cutoffs
#print axioms ThreePrimesIndepM20.indep_count
#print axioms ThreePrimesIndepM20.three_chains

#check @ThreePrimesCountsM18.ray_bound
#check @ThreePrimesIndepM20.prefix_bound
#check @ThreePrimesIndepM20.indep_count
