import O4.Carleman.Basis
import O4.Bethe.Density
import O4.Gamma.Factor
import O4.Gamma.Weight
import O4.Gevrey.Equation
import O4.Sector.Decay

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false
#check @existsUnique_perturbativeBasis
#print axioms existsUnique_perturbativeBasis
#check @Carleman.isBasis
#print axioms Carleman.isBasis
#check @Carleman.operator_positive
#print axioms Carleman.operator_positive
#check @Carleman.norm_operator
#print axioms Carleman.norm_operator
#check @Bethe.fourier_symbol
#print axioms Bethe.fourier_symbol
#check @Bethe.kernelMap_norm_lt_one
#print axioms Bethe.kernelMap_norm_lt_one
#check @Bethe.existsUnique_source
#print axioms Bethe.existsUnique_source
#check @existsUnique_rapidityDensity
#print axioms existsUnique_rapidityDensity
#check @whGPlus_I_sq
#print axioms whGPlus_I_sq
#check @whGPlus_mul_whGMinus_inv
#print axioms whGPlus_mul_whGMinus_inv
#check @whGPlus_div_whGMinus_pos
#print axioms whGPlus_div_whGMinus_pos
#check @norm_residue_le_one
#print axioms norm_residue_le_one
#check @residueWeight_sq
#print axioms residueWeight_sq
#check @Sector.sum_of_transfer
#print axioms Sector.sum_of_transfer
#check @Sector.sum_of_solution
#print axioms Sector.sum_of_solution
#check @O4.Gevrey.Solves.coeff_bound
#print axioms O4.Gevrey.Solves.coeff_bound
#check @O4.Gevrey.Solves.remainder_bound
#print axioms O4.Gevrey.Solves.remainder_bound
