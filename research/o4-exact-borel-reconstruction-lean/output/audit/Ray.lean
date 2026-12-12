import O4.Sector.Scale
import O4.Hankel.Real

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false

#print Sector.rate
#print Sector.mode
#print Sector.synthesis
#print Sector.poleVector
#print Sector.contourEntry
#print Sector.weightedLaplace
#print Sector.rayEntry
#print Sector.Scaled
#print Hankel.realOperator
#check @Sector.mode_gram
#print axioms Sector.mode_gram
#check @Sector.mode_norm_sq
#print axioms Sector.mode_norm_sq
#check @Sector.synthesis_unit
#print axioms Sector.synthesis_unit
#check @Sector.synthesis_adjoint
#print axioms Sector.synthesis_adjoint
#check @Sector.poleVector_apply
#print axioms Sector.poleVector_apply
#check @Sector.weight_sq
#print axioms Sector.weight_sq
#check @Sector.scalarCorrection_eq
#print axioms Sector.scalarCorrection_eq
#check @Sector.dampingKernel_apply
#print axioms Sector.dampingKernel_apply
#check @Sector.swapped_inverse
#print axioms Sector.swapped_inverse
#check @Sector.contourEntry_eq_hankelEntry
#print axioms Sector.contourEntry_eq_hankelEntry
#check @Sector.contourEntry_analyticAt
#print axioms Sector.contourEntry_analyticAt
#check @Sector.kernel_identity
#print axioms Sector.kernel_identity
#check @Sector.source_identity
#print axioms Sector.source_identity
#check @Sector.output_identity
#print axioms Sector.output_identity
#check @Sector.boundary_reconstruction
#print axioms Sector.boundary_reconstruction
#check @Sector.norm_tiltedLaplace
#print axioms Sector.norm_tiltedLaplace
#check @Sector.tiltedLaplace_pairing
#print axioms Sector.tiltedLaplace_pairing
#check @Sector.tiltedLaplace_cauchy
#print axioms Sector.tiltedLaplace_cauchy
#check @Sector.tiltedLaplace_mode
#print axioms Sector.tiltedLaplace_mode
#check @Sector.horizontal_mem
#print axioms Sector.horizontal_mem
#check @Sector.rayEntry_eq
#print axioms Sector.rayEntry_eq
#check @Sector.analyticAt_rayEntry
#print axioms Sector.analyticAt_rayEntry
#check @Sector.rayOperator_unit
#print axioms Sector.rayOperator_unit
#check @Sector.ray_reconstruction
#print axioms Sector.ray_reconstruction
#check @Sector.Scaled.unit_iff
#print axioms Sector.Scaled.unit_iff
#check @Sector.Scaled.entry
#print axioms Sector.Scaled.entry
#check @Hankel.realOperator_kernel
#print axioms Hankel.realOperator_kernel
