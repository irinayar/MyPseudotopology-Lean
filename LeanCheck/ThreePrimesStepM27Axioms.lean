import LeanCheck.ThreePrimesStepM27

/-! Axiom check for M26 and M27 (Section 6.5 and the counting relation). -/

#print axioms ThreePrimesLossM26.line_lemma
#print axioms ThreePrimesLossM26.share_eq
#print axioms ThreePrimesStepM27.step_bound
#print axioms ThreePrimesStepM27.exists_env
#print axioms ThreePrimesStepM27.loss_theorem
#print axioms ThreePrimesStepM27.realised_count
#print axioms ThreePrimesStepM27.count_relation

#print ThreePrimesLossM26.SepG
#check @ThreePrimesStepM27.loss_theorem
#check @ThreePrimesStepM27.realised_count
#check @ThreePrimesStepM27.count_relation
