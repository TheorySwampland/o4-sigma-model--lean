import O4.Gamma.Phase
import O4.Gamma.HalfPlane
import O4.Gamma.Correction

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false

#check @kernelCoeff_geometric
#print axioms kernelCoeff_geometric
#check @whH_sq_quadrant
#print axioms whH_sq_quadrant
#check @gammaRatio_quadrant
#print axioms gammaRatio_quadrant
#check @norm_gammaRatio_sub_center_le
#print axioms norm_gammaRatio_sub_center_le
#check @halfGammaBalance_sector
#print axioms halfGammaBalance_sector
#check @gammaRatio_bound_upper
#print axioms gammaRatio_bound_upper
#check @complexKernelGerm_remainder_upper
#print axioms complexKernelGerm_remainder_upper
#check @analyticAt_whGPlus_I_mul
#print axioms analyticAt_whGPlus_I_mul
#check @whGPlus_I_mul_norm_bound
#print axioms whGPlus_I_mul_norm_bound
#check @whGPlus_I_mul_inv_norm_le
#print axioms whGPlus_I_mul_inv_norm_le
#check @analytic_subtract_poles
#print axioms analytic_subtract_poles
#check @RayWedge.boundary_eq_sum
#print axioms RayWedge.boundary_eq_sum
#check @upperLowerJump
#print axioms upperLowerJump
#check @norm_gammaRatio_oddCut
#print axioms norm_gammaRatio_oddCut
#check @gammaMoment_source
#print axioms gammaMoment_source
#check @integrable_gammaMoment
#print axioms integrable_gammaMoment
#check @summable_gammaMomentMass
#print axioms summable_gammaMomentMass
#check @gammaMomentIntegral_jump
#print axioms gammaMomentIntegral_jump
#check @gammaMomentIntegral_damping
#print axioms gammaMomentIntegral_damping
#check @gammaMomentIntegral_source
#print axioms gammaMomentIntegral_source
#check @gammaMomentIntegral_scalar
#print axioms gammaMomentIntegral_scalar
