import O4.Hankel.Energy

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false

#print Hankel.center
#print Hankel.centralSide
#print Hankel.D
#print Sector.HasGap
#print Sector.compressed
#check @Carleman.norm_complexLaplace
#print axioms Carleman.norm_complexLaplace
#check @Carleman.complexLaplace_symmetric
#print axioms Carleman.complexLaplace_symmetric
#check @Carleman.complexOperator_apply
#print axioms Carleman.complexOperator_apply
#check @Carleman.complexOperator_embed
#print axioms Carleman.complexOperator_embed
#check @Carleman.leading_complex_bound
#print axioms Carleman.leading_complex_bound
#check @Carleman.leading_complex_unit
#print axioms Carleman.leading_complex_unit
#check @Contour.horizontal_shift
#print axioms Contour.horizontal_shift
#check @Contour.directed_to_axis
#print axioms Contour.directed_to_axis
#check @Hankel.test_operator_ext
#print axioms Hankel.test_operator_ext
#check @Hankel.pairing_at_axis
#print axioms Hankel.pairing_at_axis
#check @Hankel.pairing_on_ray
#print axioms Hankel.pairing_on_ray
#check @Hankel.side_sub_center
#print axioms Hankel.side_sub_center
#check @Hankel.J_sub_reference
#print axioms Hankel.J_sub_reference
#check @Hankel.X₀_eq
#print axioms Hankel.X₀_eq
#check @Hankel.X₀_positive
#print axioms Hankel.X₀_positive
#check @Hankel.X_distance
#print axioms Hankel.X_distance
#check @Hankel.X_gap
#print axioms Hankel.X_gap
#check @Hankel.X_inverse_bound
#print axioms Hankel.X_inverse_bound
#check @Hankel.X_solvable
#print axioms Hankel.X_solvable
#check @Hankel.energy_exact
#print axioms Hankel.energy_exact
#check @Hankel.energy_identity
#print axioms Hankel.energy_identity
