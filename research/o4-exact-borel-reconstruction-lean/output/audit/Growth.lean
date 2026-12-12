import O4.Bethe.Exterior
import O4.Carleman.AnalyticLp
import O4.Carleman.Damping
import O4.Gamma.Phase
import O4.Gamma.HalfPlane

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false
#check @whH_sq_quadrant
#print axioms whH_sq_quadrant
#check @gammaRatio_quadrant
#print axioms gammaRatio_quadrant
#check @norm_gammaRatio_sub_center_le
#print axioms norm_gammaRatio_sub_center_le
#check @Complex.mul_norm_add_le_norm_add_ofReal_of_abs_arg_le
#print axioms Complex.mul_norm_add_le_norm_add_ofReal_of_abs_arg_le
#check @gammaSeq_balance
#print axioms gammaSeq_balance
#check @halfGammaBalance_sector
#print axioms halfGammaBalance_sector
#check @gammaRatio_bound_upper
#print axioms gammaRatio_bound_upper
#check @complexKernelGerm_bound_upper
#print axioms complexKernelGerm_bound_upper
#check @complexKernelGerm_remainder_upper
#print axioms complexKernelGerm_remainder_upper
#check @whGPlus_I_mul_norm_bound
#print axioms whGPlus_I_mul_norm_bound
#check @whReciprocal_diffContOnCl
#print axioms whReciprocal_diffContOnCl
#check @whGPlus_I_mul_inv_norm_le
#print axioms whGPlus_I_mul_inv_norm_le
#check @whGPlus_inv_norm_le_upper
#print axioms whGPlus_inv_norm_le_upper
#check @whGMinus_inv_norm_le_lower
#print axioms whGMinus_inv_norm_le_lower
#check @Carleman.schwarz_remainder
#print axioms Carleman.schwarz_remainder
#check @Carleman.analyticAt_lp_of_bound
#print axioms Carleman.analyticAt_lp_of_bound
#check @Carleman.swap_inverse
#print axioms Carleman.swap_inverse
#check @Carleman.damped_inverse_bound
#print axioms Carleman.damped_inverse_bound
#check @Carleman.rotated_inverse_bound
#print axioms Carleman.rotated_inverse_bound
#check @Bethe.full_equation
#print axioms Bethe.full_equation
#check @Bethe.integral_exterior
#print axioms Bethe.integral_exterior
#check @Bethe.zero_frequency
#print axioms Bethe.zero_frequency
#check @Bethe.bracket_zero
#print axioms Bethe.bracket_zero
#check @Bethe.angular_equation
#print axioms Bethe.angular_equation
#check @Bethe.regularPart_decay
#print axioms Bethe.regularPart_decay
#check @Bethe.projector_observable
#print axioms Bethe.projector_observable
