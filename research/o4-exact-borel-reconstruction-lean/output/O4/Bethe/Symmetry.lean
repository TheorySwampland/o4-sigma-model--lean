module

public import O4.Bethe.Density

/-!
# Reflection, a continuous representative and the energy moment

The canonical representative `profile χ` agrees with a solution on the physical
interval. Reflection is applied to this representative, never pointwise to
an arbitrary L² equivalence class.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Set

noncomputable section

variable {B : ℝ}

/-- A continuous extension of the on-interval representative.
The full-line density itself must be cut off to `[-B,B]`. -/
def profile (χ : RapiditySpace B) (x : ℝ) := Real.cosh x + convolution χ x

theorem continuous_profile (χ : RapiditySpace B) : Continuous (profile χ) :=
  Real.continuous_cosh.add (continuous_convolution χ)

theorem ae_eq_profile {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    ⇑χ =ᵐ[volume.restrict (Icc (-B) B)] profile χ := by
  filter_upwards [hχ] with x hx using sub_eq_iff_eq_add.mp hx

theorem neg_mem_interval (B x : ℝ) : -x ∈ Icc (-B) B ↔ x ∈ Icc (-B) B := by
  rw [mem_Icc, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem integral_reflect (B : ℝ) (g : ℝ → ℝ) :
    (∫ x in Icc (-B) B, g (-x)) = ∫ x in Icc (-B) B, g x := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_neg_eq_self ((Icc (-B) B).indicator g) volume]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [indicator, neg_mem_interval]

private theorem convolution_reflect {χ ψ : RapiditySpace B} (hχ : IsRapidityDensity B χ)
    (hψ : ⇑ψ =ᵐ[volume.restrict (Icc (-B) B)] fun x => profile χ (-x)) (x : ℝ) :
    convolution ψ x = convolution χ (-x) := by
  unfold convolution
  calc
    _ = ∫ y in Icc (-B) B, betheKernel (x - y) * profile χ (-y) :=
      integral_congr_ae (hψ.mono fun y hy => by dsimp only at *; rw [hy])
    _ = ∫ y in Icc (-B) B, betheKernel (x - -y) * profile χ (- -y) :=
      (integral_reflect B (fun y => betheKernel (x - y) * profile χ (-y))).symm
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_eq_profile hχ] with y hy
      rw [neg_neg, show x - -y = -(-x - y) by ring, kernel_neg, hy]

theorem even_convolution (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    Function.Even (convolution χ) := by
  let g : ℝ → ℝ := fun x => profile χ (-x)
  have hg : Continuous g := (continuous_profile χ).comp continuous_neg
  have h₂ : MemLp g 2 (volume.restrict (Icc (-B) B)) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr (hg.pow 2).integrableOn_Icc
  let ψ : RapiditySpace B := h₂.toLp g
  have hψ : ⇑ψ =ᵐ[volume.restrict (Icc (-B) B)] fun x => profile χ (-x) := h₂.coeFn_toLp
  have hψ' : IsRapidityDensity B ψ := by
    filter_upwards [hψ] with x hx
    change ψ x - convolution ψ x = Real.cosh x
    rw [hx, convolution_reflect hχ hψ, profile, add_sub_cancel_right, Real.cosh_neg]
  intro x
  exact (convolution_reflect hχ hψ x).symm.trans (congrArg (fun f => convolution f x)
    (hψ'.unique hχ hB))

theorem even_profile (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    Function.Even (profile χ) := by
  intro x
  rw [profile, profile, Real.cosh_neg, even_convolution hB hχ x]

theorem moment_reflect (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ)
    (g : ℝ → ℝ) : (∫ x in Icc (-B) B, χ x * g (-x)) = ∫ x in Icc (-B) B, χ x * g x := by
  calc
    _ = ∫ x in Icc (-B) B, profile χ (-x) * g (-x) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_eq_profile hχ] with x hx
      rw [even_profile hB hχ x, hx]
    _ = ∫ x in Icc (-B) B, profile χ x * g x := integral_reflect B (fun x => profile χ x * g x)
    _ = _ := integral_congr_ae ((ae_eq_profile hχ).symm.mono fun x hx => by dsimp only; rw [hx])

/-- The even Bethe moment evaluated at the imaginary spectral label `i`. -/
theorem energy_exp_moment (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    energy B χ = 16 * Real.exp (-2 * B) *
      (∫ x in Icc (-B) B, χ x * Real.exp (-x)) / (2 * Real.pi) := by
  have hi (g : ℝ → ℝ) (hg : Continuous g) :
      IntegrableOn (fun x => χ x * g x) (Icc (-B) B) := by
    have h₂ : MemLp g 2 (volume.restrict (Icc (-B) B)) :=
      (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr (hg.pow 2).integrableOn_Icc
    exact (Lp.memLp χ).integrable_mul h₂
  have heq : (∫ x in Icc (-B) B, χ x * Real.cosh x) =
      ∫ x in Icc (-B) B, χ x * Real.exp (-x) := by
    simp_rw [Real.cosh_eq, ← mul_div_assoc, mul_add]
    rw [integral_div, integral_add (hi _ Real.continuous_exp) (hi (fun x => Real.exp (-x))
      (Real.continuous_exp.comp continuous_neg)), moment_reflect hB hχ Real.exp]
    ring
  exact congrArg (fun z => 16 * Real.exp (-2 * B) * z / (2 * Real.pi)) heq

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
