import O4.Borel.Laplace
import O4.Gamma.Diagonal
import O4.Gamma.Pole
import O4.Gevrey.Bound

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false
#check @IsBorelBranch.eq_on_ray
#print axioms IsBorelBranch.eq_on_ray
#check @IsUpperSum.eq_on_physical
#print axioms IsUpperSum.eq_on_physical
#check @IsUpperSum.eq_at_coupling
#print axioms IsUpperSum.eq_at_coupling
#check @tendsto_ray_integral
#print axioms tendsto_ray_integral
#check @kernelCoeff_eq_complex
#print axioms kernelCoeff_eq_complex
#check @hasSum_complexKernelGerm
#print axioms hasSum_complexKernelGerm
#check @gammaRatio_pole
#print axioms gammaRatio_pole
#check @tendsto_gammaRatio_residue
#print axioms tendsto_gammaRatio_residue
#check @hasDerivAt_gammaRatio_one
#print axioms hasDerivAt_gammaRatio_one
#check @diagonal_bulk
#print axioms diagonal_bulk
#check @O4.Gevrey.bound_conv
#print axioms O4.Gevrey.bound_conv
