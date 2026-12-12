import Solution

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false
#print IsUpperSum
#print IsPerturbativeBasis
#print IsRapidityDensity
#print Sector.fixedEntry
#print physicalEdge
#print physicalSector
#print physicalModel
#check @Sector.Represents.entry
#print axioms Sector.Represents.entry
#check @Sector.analyticAt_fixedEntry
#print axioms Sector.analyticAt_fixedEntry
#check @Sector.fixed_reconstruction
#print axioms Sector.fixed_reconstruction
#check @Sector.physicalEntry_eq_actual
#print axioms Sector.physicalEntry_eq_actual
#check @Sector.fixedEntry_eq_actual_initial
#print axioms Sector.fixedEntry_eq_actual_initial
#check @Hankel.operator_eq
#print axioms Hankel.operator_eq
#check @Hankel.forcing_eq
#print axioms Hankel.forcing_eq
#check @Hankel.direct_eq
#print axioms Hankel.direct_eq
#check @Hankel.represents
#print axioms Hankel.represents
#check @Hankel.X_gap
#print axioms Hankel.X_gap
#check @Hankel.energy_compressed
#print axioms Hankel.energy_compressed
#check @Carleman.actualEntry_on_cone
#print axioms Carleman.actualEntry_on_cone
#check @physicalEdge_analytic
#print axioms physicalEdge_analytic
#check @physicalEdge_cone
#print axioms physicalEdge_cone
#check @physicalEdge_upper
#print axioms physicalEdge_upper
#check @physicalSector_upper
#print axioms physicalSector_upper
#check @physicalSector_energy
#print axioms physicalSector_energy
#check @physicalModel_valid
#print axioms physicalModel_valid
#check @physicalModel_matches
#print axioms physicalModel_matches
#check @physicalModel_edge
#print axioms physicalModel_edge
#check @exact_borel_reconstruction
#print axioms exact_borel_reconstruction
