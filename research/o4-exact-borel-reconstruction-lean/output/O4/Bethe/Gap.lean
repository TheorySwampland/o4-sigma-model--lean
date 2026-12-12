module

public import O4.Bethe.Convolution

/-!
# A quantitative gap for every finite positive rapidity

On `[-1/(8B), 1/(8B)]` the L¹ Fourier bound and Cauchy–Schwarz allow at most
half the L² mass. Off that interval the multiplier has a uniform strict bound.
This avoids compactness and gives a contraction even before restricting the
output of the convolution to the physical interval.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory FourierTransform Set
open scoped RealInnerProductSpace

noncomputable section

variable {B : ℝ}

theorem norm_sq_rapidity (χ : RapiditySpace B) :
    ‖χ‖ ^ 2 = ∫ x in Icc (-B) B, ‖χ x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => real_inner_self_eq_norm_sq (χ x))

theorem integral_norm_sq_extend (χ : RapiditySpace B) :
    (∫ x, ‖extend χ x‖ ^ 2) = ‖χ‖ ^ 2 := by
  rw [norm_sq_rapidity, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Icc (-B) B <;> simp [extend, hx]

theorem integral_norm_sq_fourier_extend (χ : RapiditySpace B) :
    (∫ ξ, ‖𝓕 (extend χ) ξ‖ ^ 2) = ‖χ‖ ^ 2 := by
  rw [integral_norm_sq_fourier (integrable_extend χ) (memLp_extend χ), integral_norm_sq_extend]

theorem norm_sq_fourier_extend_le (hB : 0 < B) (χ : RapiditySpace B) (ξ : ℝ) :
    ‖𝓕 (extend χ) ξ‖ ^ 2 ≤ 2 * B * ‖χ‖ ^ 2 := by
  have h₁ : (∫ x, ‖extend χ x‖) = ∫ x in Icc (-B) B, ‖χ x‖ := by
    simp_rw [extend, norm_indicator_eq_indicator_norm, Complex.norm_real]
    rw [integral_indicator measurableSet_Icc]
  have hχ : MemLp χ (ENNReal.ofReal 2) (volume.restrict (Icc (-B) B)) := by
    simpa using Lp.memLp χ
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_const (1 : ℝ)) hχ
  simp only [norm_one, one_mul, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow,
    ← norm_sq_rapidity, setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -B ≤ B),
    smul_eq_mul, mul_one] at h
  have hf := Real.norm_fourier_le_integral_norm (extend χ) ξ
  rw [h₁] at hf
  refine (pow_le_pow_left₀ (norm_nonneg _) (hf.trans h) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ B - -B), Real.sq_sqrt (sq_nonneg _)]
  exact le_of_eq (by ring)

/-- Squared contraction factor. It depends on the positive rapidity. -/
def factorSq (B : ℝ) : ℝ := (1 + weight (1 / (8 * B)) ^ 2) / 2

theorem factorSq_pos (B : ℝ) : 0 < factorSq B := by
  unfold factorSq
  positivity

theorem factorSq_lt_one (hB : 0 < B) : factorSq B < 1 := by
  have h := weight_lt_one (show 1 / (8 * B) ≠ 0 by positivity)
  unfold factorSq
  nlinarith [weight_pos (1 / (8 * B))]

private theorem filtered_sq_le (hB : 0 < B) (χ : RapiditySpace B) {δ : ℝ} (hδ : 0 < δ)
    (ξ : ℝ) :
    ‖filtered χ ξ‖ ^ 2 ≤
      weight δ ^ 2 * ‖𝓕 (extend χ) ξ‖ ^ 2 +
      (Icc (-δ) δ).indicator (fun _ => (1 - weight δ ^ 2) * (2 * B * ‖χ‖ ^ 2)) ξ := by
  rw [filtered, norm_mul, norm_symbol, mul_pow]
  by_cases h : ξ ∈ Icc (-δ) δ
  · rw [indicator_of_mem h]
    have hw : weight ξ ^ 2 ≤ 1 := by nlinarith [weight_pos ξ, weight_le_one ξ]
    have hδ' : 0 ≤ 1 - weight δ ^ 2 := by nlinarith [weight_pos δ, weight_le_one δ]
    calc
      _ ≤ 1 * ‖𝓕 (extend χ) ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = weight δ ^ 2 * ‖𝓕 (extend χ) ξ‖ ^ 2 +
          (1 - weight δ ^ 2) * ‖𝓕 (extend χ) ξ‖ ^ 2 := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (norm_sq_fourier_extend_le hB χ ξ) hδ')
  · rw [indicator_of_notMem h, add_zero]
    have hle : |δ| ≤ |ξ| := by
      rw [abs_of_pos hδ]
      exact le_of_not_ge fun hξ => h (abs_le.mp hξ)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (weight_pos ξ).le (weight_anti hle) 2) (sq_nonneg _)

/-- The full-line output has norm at most `sqrt (factorSq B)` times the input norm. -/
theorem integral_norm_sq_convolution_le (hB : 0 < B) (χ : RapiditySpace B) :
    (∫ x, ‖convolution χ x‖ ^ 2) ≤ factorSq B * ‖χ‖ ^ 2 := by
  let δ := 1 / (8 * B)
  have hδ : 0 < δ := by unfold δ; positivity
  let c := (1 - weight δ ^ 2) * (2 * B * ‖χ‖ ^ 2)
  have h₁ := (memLp_fourier_extend χ).norm.integrable_sq.const_mul (weight δ ^ 2)
  have h₂ : Integrable ((Icc (-δ) δ).indicator fun _ => c) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_ne_top
  rw [integral_norm_sq_convolution]
  calc
    _ ≤ _ := integral_mono (memLp_filtered χ).norm.integrable_sq (h₁.add h₂)
      (filtered_sq_le hB χ hδ)
    _ = weight δ ^ 2 * ‖χ‖ ^ 2 + (δ - -δ) * c := by
      simp only [Pi.add_apply]
      rw [integral_add h₁ h₂, integral_const_mul, integral_norm_sq_fourier_extend,
        integral_indicator_const _ measurableSet_Icc,
        Real.volume_real_Icc_of_le (by linarith : -δ ≤ δ), smul_eq_mul]
    _ = factorSq B * ‖χ‖ ^ 2 := by
      unfold c δ factorSq
      field_simp
      ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
