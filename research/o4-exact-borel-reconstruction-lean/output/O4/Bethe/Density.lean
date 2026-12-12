module

public import O4.Bethe.Gap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The independent finite-rapidity observable

The interval restriction of the Bethe operator is a strict contraction. The
inverse obtained by a norm-convergent geometric series works for arbitrary
square-integrable sources. The theorem `existsUnique_rapidityDensity` uses the
original Atlas predicate with the physical source `cosh`.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open MeasureTheory Set

noncomputable section

namespace Bethe

variable {B : ℝ}

theorem convolution_add (χ ψ : RapiditySpace B) (x : ℝ) :
    convolution (χ + ψ) x = convolution χ x + convolution ψ x := by
  have h := convolution_sub (χ + ψ) ψ x
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem convolution_smul (c : ℝ) (χ : RapiditySpace B) (x : ℝ) :
    convolution (c • χ) x = c * convolution χ x := by
  unfold convolution
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c χ] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Compress to the interval after taking the entire convolution. -/
def compress (χ : RapiditySpace B) : RapiditySpace B :=
  ((memLp_convolution χ).restrict (Icc (-B) B)).toLp _

theorem coe_compress (χ : RapiditySpace B) :
    ⇑(compress χ) =ᵐ[volume.restrict (Icc (-B) B)] convolution χ :=
  ((memLp_convolution χ).restrict (Icc (-B) B)).coeFn_toLp

theorem norm_compress_le (hB : 0 < B) (χ : RapiditySpace B) :
    ‖compress χ‖ ≤ Real.sqrt (factorSq B) * ‖χ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (factorSq_pos B).le, norm_sq_rapidity]
  calc
    _ = ∫ x in Icc (-B) B, ‖convolution χ x‖ ^ 2 :=
      integral_congr_ae ((coe_compress χ).mono fun x hx => by dsimp; rw [hx])
    _ ≤ ∫ x, ‖convolution χ x‖ ^ 2 :=
      setIntegral_le_integral (memLp_convolution χ).norm.integrable_sq
        (.of_forall fun x => sq_nonneg _)
    _ ≤ _ := integral_norm_sq_convolution_le hB χ

/-- The finite-rapidity kernel as a bounded linear operator. -/
def kernelMap (hB : 0 < B) : RapiditySpace B →L[ℝ] RapiditySpace B :=
  LinearMap.mkContinuous
    { toFun := compress
      map_add' := by
        intro χ ψ
        refine Lp.ext ?_
        filter_upwards [coe_compress (χ + ψ), Lp.coeFn_add (compress χ) (compress ψ),
          coe_compress χ, coe_compress ψ] with x h₁ h₂ h₃ h₄
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, convolution_add]
      map_smul' := by
        intro c χ
        change compress (c • χ) = c • compress χ
        refine Lp.ext ?_
        filter_upwards [coe_compress (c • χ), Lp.coeFn_smul c (compress χ), coe_compress χ]
          with x h₁ h₂ h₃
        rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, convolution_smul] }
    (Real.sqrt (factorSq B)) (norm_compress_le hB)

theorem kernelMap_norm_lt_one (hB : 0 < B) : ‖kernelMap hB‖ < 1 := by
  refine lt_of_le_of_lt ((kernelMap hB).opNorm_le_bound (Real.sqrt_nonneg _) (norm_compress_le hB)) ?_
  simpa using (Real.sqrt_lt_sqrt (factorSq_pos B).le (factorSq_lt_one hB))

theorem isUnit_one_sub_kernelMap (hB : 0 < B) : IsUnit (1 - kernelMap hB) :=
  isUnit_one_sub_of_norm_lt_one (kernelMap_norm_lt_one hB)

theorem coe_equation (hB : 0 < B) (χ : RapiditySpace B) :
    ⇑((1 - kernelMap hB) χ) =ᵐ[volume.restrict (Icc (-B) B)]
      fun x => χ x - convolution χ x := by
  change ⇑(χ - compress χ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_sub χ (compress χ), coe_compress χ] with x h₁ h₂
  rw [h₁, Pi.sub_apply, h₂]

theorem existsUnique_source (hB : 0 < B) (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Icc (-B) B))) :
    ∃! χ : RapiditySpace B, ∀ᵐ x ∂volume.restrict (Icc (-B) B),
      χ x - convolution χ x = g x := by
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_kernelMap hB)
  obtain ⟨χ, hχ, hu⟩ := hbij.existsUnique (hg.toLp g)
  refine ⟨χ, (coe_equation hB χ).symm.trans ?_, fun ψ hψ => hu ψ (Lp.ext ?_)⟩
  · rw [hχ]
    exact hg.coeFn_toLp
  · have hψ' : (fun x => ψ x - convolution ψ x) =ᵐ[volume.restrict (Icc (-B) B)] g := hψ
    exact (coe_equation hB ψ).trans (hψ'.trans hg.coeFn_toLp.symm)

theorem memLp_cosh (B : ℝ) : MemLp Real.cosh 2 (volume.restrict (Icc (-B) B)) := by
  apply (memLp_two_iff_integrable_sq Real.continuous_cosh.aestronglyMeasurable).mpr
  exact (Real.continuous_cosh.pow 2).integrableOn_Icc

end Bethe

/-- The Atlas Bethe equation has a unique real L² solution at every positive rapidity. -/
theorem existsUnique_rapidityDensity {B : ℝ} (hB : 0 < B) :
    ∃! χ : RapiditySpace B, IsRapidityDensity B χ :=
  Bethe.existsUnique_source hB Real.cosh (Bethe.memLp_cosh B)

theorem IsRapidityDensity.unique {B : ℝ} {χ ψ : RapiditySpace B} (hχ : IsRapidityDensity B χ)
    (hψ : IsRapidityDensity B ψ) (hB : 0 < B) : χ = ψ :=
  (existsUnique_rapidityDensity hB).unique hχ hψ

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
