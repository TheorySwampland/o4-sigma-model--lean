import O4.Gamma.Correction

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false

#print HasPoleNumerator
#print RayWedge.boundary
#print verticalCap
#print oddCut
#print gammaMoment
#print gammaMomentMass
#print gammaMomentIntegral
#check @HasPoleNumerator.remove
#print axioms HasPoleNumerator.remove
#check @analytic_subtract_poles
#print axioms analytic_subtract_poles
#check @gammaRatio_hasPoleNumerator
#print axioms gammaRatio_hasPoleNumerator
#check @diagonal_hasPoleNumerator
#print axioms diagonal_hasPoleNumerator
#check @exists_right_tangent_ball
#print axioms exists_right_tangent_ball
#check @RayWedge.boundary_principal
#print axioms RayWedge.boundary_principal
#check @RayWedge.boundary_eq_sum
#print axioms RayWedge.boundary_eq_sum
#check @cappedJump
#print axioms cappedJump
#check @upperLowerJump
#print axioms upperLowerJump
#check @norm_gammaRatio_oddCut
#print axioms norm_gammaRatio_oddCut
#check @verticalCap_near
#print axioms verticalCap_near
#check @verticalCap_far
#print axioms verticalCap_far
#check @gammaMoment_source
#print axioms gammaMoment_source
#check @gammaMoment_even
#print axioms gammaMoment_even
#check @gammaMoment_far
#print axioms gammaMoment_far
#check @gammaMoment_jump
#print axioms gammaMoment_jump
#check @gammaMomentIntegral_jump
#print axioms gammaMomentIntegral_jump
#check @hankelJump
#print axioms hankelJump
#check @sourceJump
#print axioms sourceJump
#check @diagonalJump
#print axioms diagonalJump
#check @gammaMomentIntegral_damping
#print axioms gammaMomentIntegral_damping
#check @gammaMomentIntegral_source
#print axioms gammaMomentIntegral_source
#check @gammaMomentIntegral_scalar
#print axioms gammaMomentIntegral_scalar
