import LeanCheck.TwoPrimesBlocksValue

#print axioms TwoPrimesFlag.blocks_value_nonpos

-- non-vacuity: S = {0} with lam = 1, r = 1.5, G = {0} with M = 2, Rs = 2
example : ((1 : ℝ) - 1.5) - 2 + 2 ≤ 0 := by norm_num
