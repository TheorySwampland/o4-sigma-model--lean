module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.RpowLaplace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The positive-axis Laplace transform on real \(L^2\)

The weight \(w(x)=x^{-1/2}\) is an eigenfunction of the integral kernel,
with eigenvalue \(\sqrt{\pi}\), even though it does not belong to \(L^2\).
TauCeti's Gamma-mixture product lemma supplies the joint integrability needed
in Schur's test. No endpoint cutoff is needed.
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- The measure used in the BBV weighted equation. -/
abbrev μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- The real Hilbert space of the weighted coefficient functions. -/
abbrev H := Lp ℝ 2 μ

theorem ae_pos : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi

/-- Real Laplace transform of a representative. -/
def transform (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x, exp (-(x * s)) * f x ∂μ

theorem memLp_exponential {s : ℝ} (hs : 0 < s) :
    MemLp (fun x : ℝ => exp (-(x * s))) 2 μ := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine (integrableOn_exp_mul_Ioi (a := -2 * s) (by linarith) 0).congr_fun
    (fun x _ => ?_) measurableSet_Ioi
  change exp (-2 * s * x) = exp (-(x*s)) ^ 2
  rw [sq, ← Real.exp_add, show -2 * s * x = -(x * s) + -(x * s) by ring]

theorem integrable_transform {f : ℝ → ℝ} (hf : MemLp f 2 μ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ => exp (-(x * s)) * f x) μ :=
  (memLp_exponential hs).integrable_mul hf

theorem transform_measurable {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    AEStronglyMeasurable (transform f) μ := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => exp (-(p.2 * p.1)) * f p.2)
      (μ.prod μ) := by
    exact ((by fun_prop : Measurable (fun p : ℝ × ℝ => exp (-(p.2 * p.1)))).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_snd
  exact hm.integral_prod_right'

private def weight (x : ℝ) := x ^ (-(1 / 2 : ℝ))

private theorem weight_pos {x : ℝ} (hx : 0 < x) : 0 < weight x := Real.rpow_pos_of_pos hx _

private theorem weight_integral {s : ℝ} (hs : 0 < s) :
    (∫ x, weight x * exp (-(x * s)) ∂μ) = weight s * √π := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hs
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, one_div s, Real.inv_rpow hs.le,
    ← Real.rpow_neg hs.le, Real.Gamma_one_half_eq] at h
  exact (integral_congr_ae (ae_of_all μ (fun x => by
    dsimp [weight]; rw [mul_comm x s]))).trans h

private theorem weight_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => weight x * exp (-(x * s))) μ :=
  Integrable.of_integral_ne_zero (by
    rw [weight_integral hs]
    exact (mul_pos (weight_pos hs) (Real.sqrt_pos.2 Real.pi_pos)).ne')

/-- Schur majorant on the product. -/
private def majorant (f : ℝ → ℝ) (x s : ℝ) :=
  (weight s * exp (-(x * s))) * (f x ^ 2 / weight x)

private theorem integrable_majorant {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    Integrable (Function.uncurry (majorant f)) (μ.prod μ) := by
  refine TauCeti.integrable_rpow_mul_exp_neg_mul_smul_prod
    (α := -(1 / 2 : ℝ)) (g := fun x => f x ^ 2 / weight x) (by norm_num) ?_
  refine hf.integrable_sq.congr ?_
  filter_upwards [ae_pos] with x hx
  rw [smul_eq_mul, show -(-(1 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) by norm_num]
  exact (mul_div_cancel₀ _ (weight_pos hx).ne').symm

private theorem integral_majorant {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    (∫ s, ∫ x, majorant f x s ∂μ ∂μ) = √π * ∫ x, f x ^ 2 ∂μ := by
  rw [← integral_integral_swap (integrable_majorant hf), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos] with x hx
  unfold majorant
  simp_rw [mul_comm x _]
  rw [integral_mul_const, weight_integral hx]
  have hw := weight_pos hx
  field_simp

private theorem pointwise_schur {x s C : ℝ} (hx : 0 < x) (hs : 0 < s) (hC : 0 < C)
    (u : ℝ) (f : ℝ → ℝ) :
    2 * u * (exp (-(x * s)) * f x) ≤
      (weight x * exp (-(x * s))) * (u ^ 2 / (weight s * C)) +
        C * majorant f x s := by
  have h := sq_nonneg (weight x * u - weight s * C * f x)
  have hwx := weight_pos hx
  have hws := weight_pos hs
  unfold majorant
  field_simp
  linarith only [h]

private theorem transform_sq_le {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    ∀ᵐ s ∂μ, (transform f s) ^ 2 ≤ √π * ∫ x, majorant f x s ∂μ := by
  filter_upwards [ae_pos, (integrable_majorant hf).prod_left_ae] with s hs hmaj
  have hC := Real.sqrt_pos.2 Real.pi_pos
  have hw := weight_pos hs
  let u := transform f s
  have hA := (weight_integrable hs).mul_const (u ^ 2 / (weight s * √π))
  have hB : Integrable (fun x => √π * majorant f x s) μ := hmaj.const_mul _
  have h := integral_mono_ae ((integrable_transform hf hs).const_mul (2 * u)) (hA.add hB)
    (ae_pos.mono fun x hx => pointwise_schur hx hs hC u f)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hA hB, integral_mul_const, weight_integral hs,
    integral_const_mul] at h
  change 2 * u * u ≤ weight s * √π * (u ^ 2 / (weight s * √π)) +
    √π * ∫ x, majorant f x s ∂μ at h
  rw [mul_div_cancel₀ _ (mul_pos hw hC).ne'] at h
  change u ^ 2 ≤ _
  linarith only [h]

/-- The Laplace transform on the positive half-line sends \(L^2\) to \(L^2\). -/
theorem memLp_transform {f : ℝ → ℝ} (hf : MemLp f 2 μ) : MemLp (transform f) 2 μ := by
  refine (memLp_two_iff_integrable_sq (transform_measurable hf)).2 ?_
  refine ((integrable_majorant hf).integral_prod_right.const_mul (√π)).mono' ?_ ?_
  · simp_rw [sq]
    exact (transform_measurable hf).mul (transform_measurable hf)
  filter_upwards [transform_sq_le hf] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hs

/-- Schur's estimate with the Gamma normalization after squaring. -/
theorem integral_transform_sq_le {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    (∫ s, transform f s ^ 2 ∂μ) ≤ π * ∫ x, f x ^ 2 ∂μ := by
  have hI : Integrable (fun s => √π * ∫ x, majorant f x s ∂μ) μ :=
    (integrable_majorant hf).integral_prod_right.const_mul _
  refine (integral_mono_ae (memLp_transform hf).integrable_sq hI (transform_sq_le hf)).trans_eq ?_
  rw [integral_const_mul, integral_majorant hf, ← mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
