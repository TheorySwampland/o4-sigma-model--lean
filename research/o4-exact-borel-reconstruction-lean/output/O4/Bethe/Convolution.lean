module

public import O4.Bethe.Kernel
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Fourier representation of the independently specified Bethe operator

We zero-extend only the density. The convolution itself is defined on the entire line.
No support is imposed on its exterior tails.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory FourierTransform Set
open scoped Real RealInnerProductSpace

noncomputable section

variable {B : ℝ}

/-- The density extended by zero off the physical interval. -/
def extend (χ : RapiditySpace B) : ℝ → ℂ :=
  (Icc (-B) B).indicator fun x => (χ x : ℂ)

/-- The full-line convolution of the kernel with a density of compact support. -/
def convolution (χ : RapiditySpace B) (x : ℝ) : ℝ :=
  ∫ y in Icc (-B) B, betheKernel (x - y) * χ y

/-- The multiplier applied to the Fourier integral of the physical density. -/
def filtered (χ : RapiditySpace B) (ξ : ℝ) : ℂ :=
  symbol ξ * 𝓕 (extend χ) ξ

theorem integrable_rapidity (χ : RapiditySpace B) : IntegrableOn χ (Icc (-B) B) :=
  (Lp.memLp χ).integrable (by norm_num)

theorem integrable_extend (χ : RapiditySpace B) : Integrable (extend χ) := by
  rw [extend, integrable_indicator_iff measurableSet_Icc]
  exact (integrable_rapidity χ).ofReal

theorem memLp_extend (χ : RapiditySpace B) : MemLp (extend χ) 2 := by
  rw [extend, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  exact (Lp.memLp χ).ofReal

theorem memLp_fourier_extend (χ : RapiditySpace B) : MemLp (𝓕 (extend χ)) 2 :=
  memLp_fourier_two (integrable_extend χ) (memLp_extend χ)

theorem integrable_filtered (χ : RapiditySpace B) : Integrable (filtered χ) :=
  integrable_symbol.mul_bdd (continuous_fourier (integrable_extend χ)).aestronglyMeasurable
    (.of_forall (Real.norm_fourier_le_integral_norm (extend χ)))

theorem memLp_filtered (χ : RapiditySpace B) : MemLp (filtered χ) 2 := by
  refine (memLp_fourier_extend χ).of_le (integrable_filtered χ).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [filtered, norm_mul, norm_symbol]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one ξ)

theorem integrable_convolution_integrand (χ : RapiditySpace B) (x : ℝ) :
    IntegrableOn (fun y => betheKernel (x - y) * χ y) (Icc (-B) B) :=
  (integrable_rapidity χ).bdd_mul
    (continuous_kernel.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (.of_forall fun y => kernel_abs_le (x - y))

theorem convolution_sub (χ ψ : RapiditySpace B) (x : ℝ) :
    convolution (χ - ψ) x = convolution χ x - convolution ψ x := by
  unfold convolution
  rw [← integral_sub (integrable_convolution_integrand χ x) (integrable_convolution_integrand ψ x)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub χ ψ] with y hy
  rw [hy, Pi.sub_apply, mul_sub]

/-- The multiplication formula, with one factor modulated by the evaluation point. -/
private theorem fourierInv_mul_fourier {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (x : ℝ) : 𝓕⁻ (fun ξ => g ξ * 𝓕 f ξ) x = ∫ y, f y * 𝓕 g (y - x) := by
  let φ := fun ξ : ℝ => Complex.exp (↑(-2 * π * ξ * -x) * Complex.I) * g ξ
  have hφ : Integrable φ := by
    refine hg.bdd_mul (c := 1) (by fun_prop) (.of_forall fun ξ => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hφF (y : ℝ) : 𝓕 φ y = 𝓕 g (y - x) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only [φ, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hL : Continuous fun p : ℝ × ℝ => (innerₗ ℝ) p.1 p.2 := by
    simp only [innerₗ_apply_apply]
    fun_prop
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar
    hL hf hφ
  rw [flip_innerₗ] at h
  change (∫ ξ, 𝓕 f ξ * φ ξ) = ∫ y, f y * 𝓕 φ y at h
  simp_rw [hφF] at h
  rw [← h, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only [φ, smul_eq_mul]
  ring

/-- A pointwise formula on all of `ℝ`, including the two exterior regions. -/
theorem fourierInv_filtered (χ : RapiditySpace B) (x : ℝ) :
    𝓕⁻ (filtered χ) x = (convolution χ x : ℂ) := by
  unfold filtered
  rw [fourierInv_mul_fourier (integrable_extend χ) integrable_symbol, convolution,
    ← integral_complex_ofReal, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [fourier_symbol, show y - x = -(x - y) by ring, kernel_neg, extend]
  by_cases hy : y ∈ Icc (-B) B
  · simp [hy, mul_comm]
  · simp [hy]

theorem continuous_convolution (χ : RapiditySpace B) : Continuous (convolution χ) := by
  have hc : Continuous (𝓕⁻ (filtered χ)) := by
    simp_rw [← show (fun x : ℝ => 𝓕 (filtered χ) (-x)) = 𝓕⁻ (filtered χ) from
      funext fun x => (Real.fourierInv_eq_fourier_neg _ x).symm]
    exact (continuous_fourier (integrable_filtered χ)).comp continuous_neg
  simpa only [show 𝓕⁻ (filtered χ) = fun x => (convolution χ x : ℂ) from
    funext (fourierInv_filtered χ), Complex.ofReal_re] using (show Continuous (fun x => (𝓕⁻ (filtered χ) x).re) from Complex.continuous_re.comp hc)

theorem memLp_convolution (χ : RapiditySpace B) : MemLp (convolution χ) 2 := by
  have h := memLp_fourierInv_two (integrable_filtered χ) (memLp_filtered χ)
  rw [show 𝓕⁻ (filtered χ) = fun x => (convolution χ x : ℂ) from
    funext (fourierInv_filtered χ)] at h
  exact h.re

theorem integral_norm_sq_convolution (χ : RapiditySpace B) :
    (∫ x, ‖convolution χ x‖ ^ 2) = ∫ ξ, ‖filtered χ ξ‖ ^ 2 := by
  have h := integral_norm_sq_fourierInv (integrable_filtered χ) (memLp_filtered χ)
  simpa only [fourierInv_filtered, Complex.norm_real] using h

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
