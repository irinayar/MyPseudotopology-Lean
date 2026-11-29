import LeanCheck.ThreePrimesSupportM24

/-! Axiom check for M22, M23 and M24 (Section 6.3). -/

#print axioms ThreePrimesKernelsM22.conv_basic
#print axioms ThreePrimesKernelsM22.conv_tail
#print axioms ThreePrimesKernelsM22.rep_kernel
#print axioms ThreePrimesShiftsM23.transfer
#print axioms ThreePrimesShiftsM23.mass_lower
#print axioms ThreePrimesShiftsM23.exists_buffered
#print axioms ThreePrimesSupportM24.fejer
#print axioms ThreePrimesSupportM24.support_theorem
#print axioms ThreePrimesSupportM24.V0_eq_Vf

#check @ThreePrimesShiftsM23.exists_buffered
#check @ThreePrimesSupportM24.support_theorem
