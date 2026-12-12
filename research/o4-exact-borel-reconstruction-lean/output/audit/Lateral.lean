import O4.Borel.Upper
import O4.Borel.Coefficient
import O4.Sector.Gap
import O4.Hankel.Compression
import O4.Carleman.Entry
import O4.Bethe.Decay
import PaperLib.Analysis.Complex.HardySpace.PaleyWiener

open ResearchAtlas.Atlas0062O4ExactBorelReconstruction
set_option pp.fullNames true
set_option pp.proofs false
#check @Asymptotics.exists_borelTransform_of_hasUniformGevrey1On_borelDisc
#print axioms Asymptotics.exists_borelTransform_of_hasUniformGevrey1On_borelDisc
#check @Asymptotics.IsGevreySeries.cauchy_mul
#print axioms Asymptotics.IsGevreySeries.cauchy_mul
#check @Complex.integral_inv_sub_smul_imagAxisMeasure
#print axioms Complex.integral_inv_sub_smul_imagAxisMeasure
#check @Complex.integral_Ioi_norm_halfPlaneLaplace_sq_le
#print axioms Complex.integral_Ioi_norm_halfPlaneLaplace_sq_le
#check @O4.Gevrey.Solves.uniform_disc
#print axioms O4.Gevrey.Solves.uniform_disc
#check @O4.Gevrey.bilinear
#print axioms O4.Gevrey.bilinear
#check @HasFactorialBound.germ
#print axioms HasFactorialBound.germ
#check @HasUpperGevrey.isUpperSum
#print axioms HasUpperGevrey.isUpperSum
#check @HasUpperGevrey.mul
#print axioms HasUpperGevrey.mul
#check @sector_isUpperSum
#print axioms sector_isUpperSum
#check @Carleman.basisEntry_succ
#print axioms Carleman.basisEntry_succ
#check @Carleman.basisEntry_succ_complex
#print axioms Carleman.basisEntry_succ_complex
#check @Bethe.kernel_bounds
#print axioms Bethe.kernel_bounds
#check @Bethe.integral_kernel
#print axioms Bethe.integral_kernel
#check @Hankel.Extends.minus_one
#print axioms Hankel.Extends.minus_one
#check @Sector.gap_of_compact_difference
#print axioms Sector.gap_of_compact_difference
#check @Sector.transfer_pythagoras
#print axioms Sector.transfer_pythagoras
#check @Sector.transfer_norm_lt_one
#print axioms Sector.transfer_norm_lt_one
#check @kernelCoeff_geometric
#print axioms kernelCoeff_geometric
#check @Carleman.basis_bound
#print axioms Carleman.basis_bound
#check @Carleman.basisEntry_bound_succ
#print axioms Carleman.basisEntry_bound_succ
#check @factorialBound_basisEntry
#print axioms factorialBound_basisEntry
#check @factorialBound_pathProduct
#print axioms factorialBound_pathProduct
#check @factorialBound_sector
#print axioms factorialBound_sector
#check @sector_borel_germ
#print axioms sector_borel_germ
