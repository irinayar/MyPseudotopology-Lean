import LeanCheck.TwoPrimesCircuit

#print axioms TwoPrimesFlag.odd_steps
#print axioms TwoPrimesFlag.odd_steps_fin
#print axioms TwoPrimesFlag.circuit_equation
#print axioms TwoPrimesFlag.circuit_odd
#print axioms TwoPrimesFlag.circuit_dvd
#print axioms TwoPrimesFlag.circuit_le

example : (1 : ℤ) * (2 ^ (1 + 1) - 3 ^ 1) = 3 ^ 1 - 2 ^ 1 := by norm_num
