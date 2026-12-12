import O4.Hankel.Match

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false
#print Hankel.N
#print Hankel.pole
#print Hankel.symbol
#print Hankel.X
#print Hankel.W
#print Hankel.direct
#check @Complex.ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero
#print axioms Complex.ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero
#check @Complex.paleyWiener_converse
#print axioms Complex.paleyWiener_converse
#check @Hankel.N_inner
#print axioms Hankel.N_inner
#check @Hankel.N_orthogonal
#print axioms Hankel.N_orthogonal
#check @Hankel.N_of_hardy
#print axioms Hankel.N_of_hardy
#check @Hankel.test_ext
#print axioms Hankel.test_ext
#check @Hankel.N_test
#print axioms Hankel.N_test
#check @Hankel.pole_mass
#print axioms Hankel.pole_mass
#check @Hankel.pole_eval
#print axioms Hankel.pole_eval
#check @Hankel.J_selfAdjoint
#print axioms Hankel.J_selfAdjoint
#check @Hankel.X_selfAdjoint
#print axioms Hankel.X_selfAdjoint
#check @Hankel.X_contracts
#print axioms Hankel.X_contracts
#check @Hankel.physical_trace
#print axioms Hankel.physical_trace
#check @Hankel.physical_projected
#print axioms Hankel.physical_projected
#check @Hankel.energy_compressed
#print axioms Hankel.energy_compressed
