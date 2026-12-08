import LeanCheck.TwoPrimesCircuit

#print axioms TwoPrimesFlag.odd_steps
#print axioms TwoPrimesFlag.odd_steps_fin
#print axioms TwoPrimesFlag.circuit_equation
#print axioms TwoPrimesFlag.circuit_odd
#print axioms TwoPrimesFlag.circuit_dvd
#print axioms TwoPrimesFlag.circuit_le
#print axioms TwoPrimesFlag.circuit_ratio_bound
#print axioms TwoPrimesFlag.odd_steps_minus
#print axioms TwoPrimesFlag.circuit_equation_minus
#print axioms TwoPrimesFlag.circuit_dvd_minus

example : (1 : ℤ) * (2 ^ (1 + 1) - 3 ^ 1) = 3 ^ 1 - 2 ^ 1 := by norm_num

example : (5 : ℤ) * (3 ^ 2 - 2 ^ (2 + 1)) = 3 ^ 2 - 2 ^ 2 := by norm_num
