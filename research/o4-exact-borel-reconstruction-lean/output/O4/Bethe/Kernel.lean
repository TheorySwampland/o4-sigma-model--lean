module

public import ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Definition
public import O4.Bethe.Plancherel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The O(4) Bethe multiplier in ordinary frequency

In Mathlib's convention, angular frequency is `ω = 2πξ`. The change of variables
cancels the normalization outside the integral in `betheKernel`. The multiplier
equals one only at zero. No invertible factor at that point is assumed.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory FourierTransform Set
open scoped Real

noncomputable section

/-- The multiplier at ordinary frequency `ξ`. -/
def weight (ξ : ℝ) : ℝ := 2 / (1 + Real.exp (π * |2 * π * ξ|))

/-- The same multiplier acting on a complex-valued transform. -/
def symbol (ξ : ℝ) : ℂ := weight ξ

@[simp] theorem weight_zero : weight 0 = 1 := by norm_num [weight]

@[simp] theorem weight_neg (ξ : ℝ) : weight (-ξ) = weight ξ := by
  simp [weight]

@[simp] theorem symbol_zero : symbol 0 = 1 := by simp [symbol]

@[simp] theorem symbol_neg (ξ : ℝ) : symbol (-ξ) = symbol ξ := by simp [symbol]

theorem weight_pos (ξ : ℝ) : 0 < weight ξ := by
  unfold weight
  positivity

theorem weight_le_one (ξ : ℝ) : weight ξ ≤ 1 := by
  rw [weight, div_le_one (by positivity)]
  linarith [Real.one_le_exp (show 0 ≤ π * |2 * π * ξ| by positivity)]

theorem weight_lt_one {ξ : ℝ} (hξ : ξ ≠ 0) : weight ξ < 1 := by
  rw [weight, div_lt_one (by positivity)]
  linarith [Real.one_lt_exp_iff.mpr (show 0 < π * |2 * π * ξ| by positivity)]

theorem weight_anti {η ξ : ℝ} (h : |η| ≤ |ξ|) : weight ξ ≤ weight η := by
  unfold weight
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [abs_mul, abs_mul (2 * π) ξ]
  exact add_le_add_right (Real.exp_le_exp.mpr (by gcongr)) _

theorem norm_symbol (ξ : ℝ) : ‖symbol ξ‖ = weight ξ :=
  Complex.norm_of_nonneg (weight_pos ξ).le

theorem continuous_weight : Continuous weight := by
  unfold weight
  exact continuous_const.div (by fun_prop) (fun x => by positivity)

theorem continuous_symbol : Continuous symbol := Complex.continuous_ofReal.comp continuous_weight

theorem integrable_weight : Integrable weight := by
  let a := π * (2 * π)
  have ha : 0 < a := by unfold a; positivity
  have h : Integrable (fun ξ : ℝ => Real.exp (-(a * |ξ|))) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    apply IntegrableOn.union
    · refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
      intro ξ hξ
      simp [abs_of_nonpos (mem_Iic.mp hξ)]
    · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun ?_ measurableSet_Ioi
      intro ξ hξ
      simp [abs_of_pos (mem_Ioi.mp hξ)]
  refine (h.const_mul 2).mono' continuous_weight.aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (weight_pos ξ).le, weight, abs_mul, abs_of_pos
    (show 0 < 2 * π by positivity), ← mul_assoc, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_add_of_nonneg_left zero_le_one)

theorem integrable_symbol : Integrable symbol := integrable_weight.ofReal

private theorem integrable_phase (x : ℝ) :
    Integrable (fun ξ : ℝ => Complex.exp (↑(-2 * π * ξ * x) * Complex.I) • symbol ξ) := by
  simp only [smul_eq_mul]
  refine integrable_symbol.bdd_mul (c := 1) (by fun_prop) (.of_forall fun ξ => ?_)
  exact (Complex.norm_exp_ofReal_mul_I _).le

/-- The real part of the Fourier transform includes the prescribed factor `1/(2π)`. -/
theorem fourier_symbol_re (x : ℝ) : (𝓕 symbol x).re = betheKernel x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  change RCLike.re (∫ ξ : ℝ, Complex.exp (↑(-2 * π * ξ * x) * Complex.I) • symbol ξ) = _
  rw [← integral_re (integrable_phase x)]
  let g := fun ω : ℝ => 2 * Real.cos (ω * x) / (1 + Real.exp (π * |ω|))
  calc
    _ = ∫ ξ : ℝ, g ((2 * π) * ξ) := by
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      change (Complex.exp (↑(-2 * π * ξ * x) * Complex.I) * (weight ξ : ℂ)).re = _
      rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, neg_mul, neg_mul,
        neg_mul, Real.cos_neg]
      dsimp [weight, g]
      ring
    _ = betheKernel x := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity : 0 < (2 * π)⁻¹),
        smul_eq_mul, mul_comm, ← div_eq_mul_inv]
      rfl

theorem fourier_symbol (x : ℝ) : 𝓕 symbol x = (betheKernel x : ℂ) := by
  apply Complex.ext
  · exact fourier_symbol_re x
  · rw [Complex.ofReal_im, Real.fourier_real_eq_integral_exp_smul]
    change RCLike.im (∫ ξ : ℝ, Complex.exp (↑(-2 * π * ξ * x) * Complex.I) • symbol ξ) = _
    rw [← integral_im (integrable_phase x)]
    let g := fun ξ : ℝ => Real.sin (-2 * π * ξ * x) * weight ξ
    have heq : (fun ξ : ℝ => RCLike.im
        (Complex.exp (↑(-2 * π * ξ * x) * Complex.I) • symbol ξ)) = g := by
      funext ξ
      change (Complex.exp (↑(-2 * π * ξ * x) * Complex.I) * (weight ξ : ℂ)).im = _
      rw [Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
    rw [heq]
    have hodd : (fun ξ : ℝ => g (-ξ)) = fun ξ => -g ξ := by
      funext ξ
      dsimp [g]
      rw [weight_neg, mul_neg, neg_mul, Real.sin_neg, neg_mul]
    have h := integral_neg_eq_self g volume
    rw [hodd, integral_neg] at h
    linarith

theorem continuous_kernel : Continuous betheKernel := by
  rw [show betheKernel = fun x => (𝓕 symbol x).re from funext fun x => (fourier_symbol_re x).symm]
  exact Complex.continuous_re.comp (continuous_fourier integrable_symbol)

theorem kernel_neg (x : ℝ) : betheKernel (-x) = betheKernel x := by
  simp [betheKernel]

theorem kernel_abs_le (x : ℝ) : |betheKernel x| ≤ ∫ ξ, ‖symbol ξ‖ := by
  have h := Real.norm_fourier_le_integral_norm symbol x
  rwa [fourier_symbol, Complex.norm_real, Real.norm_eq_abs] at h

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
