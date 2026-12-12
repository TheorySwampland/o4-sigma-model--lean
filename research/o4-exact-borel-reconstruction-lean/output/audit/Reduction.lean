import O4.Borel.Angle
import O4.Hankel.Projection

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false

#check @Angle.match_on_overlap
#print axioms Angle.match_on_overlap
#check @Angle.glue
#print axioms Angle.glue
#check @Angle.two_scales
#print axioms Angle.two_scales
#check @HasConeExpansion.upper
#print axioms HasConeExpansion.upper
#check @Sector.entries_bound
#print axioms Sector.entries_bound
#check @Sector.physical_sum_of_solution
#print axioms Sector.physical_sum_of_solution
#check @Sector.evalSector_flip
#print axioms Sector.evalSector_flip
#check @Sector.eliminate
#print axioms Sector.eliminate
#check @Sector.reconstruction
#print axioms Sector.reconstruction
#check @Hankel.block_selfAdjoint
#print axioms Hankel.block_selfAdjoint
#check @Hankel.projected_equation
#print axioms Hankel.projected_equation
#check @Hankel.projected_energy
#print axioms Hankel.projected_energy
#print Hankel.Model.Valid
#print Hankel.Model.Matches
#print Hankel.Model.edge
#check @Hankel.Model.Valid.series
#print axioms Hankel.Model.Valid.series
#check @Hankel.Model.Valid.observed
#print axioms Hankel.Model.Valid.observed
#check @reconstruction_of_model
#print axioms reconstruction_of_model
#check @Bethe.continuous_fourier
#print axioms Bethe.continuous_fourier
#check @Bethe.lp_norm_sq_eq_integral
#print axioms Bethe.lp_norm_sq_eq_integral
