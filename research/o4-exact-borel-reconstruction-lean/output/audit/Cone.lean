import O4.Carleman.Cone

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false

#print Carleman.rawMoment
#print Carleman.rotatedKernel
#print Carleman.rotatedReadout
#print Carleman.Admissible
#print Carleman.actualEntry
#print Carleman.upperCone
#print HasConeExpansion
#check @Carleman.integral_rawMoment_sq
#print axioms Carleman.integral_rawMoment_sq
#check @Carleman.analyticAt_rawLp
#print axioms Carleman.analyticAt_rawLp
#check @Carleman.rotatedBasis_solves
#print axioms Carleman.rotatedBasis_solves
#check @Carleman.rotatedBasis_unique
#print axioms Carleman.rotatedBasis_unique
#check @Carleman.rotatedBasis_bound
#print axioms Carleman.rotatedBasis_bound
#check @Carleman.analyticAt_rotatedReadout
#print axioms Carleman.analyticAt_rotatedReadout
#check @Carleman.dilation_operator
#print axioms Carleman.dilation_operator
#check @Carleman.eqOn_of_real_scale
#print axioms Carleman.eqOn_of_real_scale
#check @Carleman.rotatedReadout_scale
#print axioms Carleman.rotatedReadout_scale
#check @Carleman.rotatedReadout_eq_coeff
#print axioms Carleman.rotatedReadout_eq_coeff
#check @Carleman.kernel_profile
#print axioms Carleman.kernel_profile
#check @Carleman.source_profile
#print axioms Carleman.source_profile
#check @Carleman.output_profile
#print axioms Carleman.output_profile
#check @Carleman.HasProfile.estimate
#print axioms Carleman.HasProfile.estimate
#check @Carleman.HasProfile.analyticAt_lp
#print axioms Carleman.HasProfile.analyticAt_lp
#check @Carleman.analyticAt_actualEntry
#print axioms Carleman.analyticAt_actualEntry
#check @Carleman.actualEntry_scale
#print axioms Carleman.actualEntry_scale
#check @Carleman.upperCone_window
#print axioms Carleman.upperCone_window
#check @Carleman.HasProfile.expansion_bounds
#print axioms Carleman.HasProfile.expansion_bounds
#check @Carleman.actualOperator_estimate
#print axioms Carleman.actualOperator_estimate
#check @Carleman.actualSource_estimate
#print axioms Carleman.actualSource_estimate
#check @Carleman.actualOutput_estimate
#print axioms Carleman.actualOutput_estimate
#check @Carleman.actualOperator_small
#print axioms Carleman.actualOperator_small
#check @Carleman.actualSolution_uniform
#print axioms Carleman.actualSolution_uniform
#check @Carleman.actualEntry_uniform
#print axioms Carleman.actualEntry_uniform
#check @Carleman.actualEntry_on_cone
#print axioms Carleman.actualEntry_on_cone
#check @Carleman.entry_hasConeExpansion
#print axioms Carleman.entry_hasConeExpansion
