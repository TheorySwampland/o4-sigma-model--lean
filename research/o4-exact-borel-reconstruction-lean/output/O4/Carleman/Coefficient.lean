module

public import ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Definition
public import O4.Carleman.Laplace
public import O4.Carleman.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded coefficients of the weighted BBV equation

This is the real operator equation in the “Weighted equation” and
“Leading inverse” parts of the manuscript's Borel identification.
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- The coefficient of order \(j\) of the integral term in BBV (57). -/
def coefficient (j : ℕ) : H →L[ℝ] H :=
  kernelCoeff j • (damp 0).comp (operator.comp (damp j))

/-- Right side of the order-\(m\) equation for label \(a\). -/
def source (a m : ℕ) : H :=
  (index a ^ (m + 1))⁻¹ • vector m

theorem source_apply (a m : ℕ) :
    ∀ᵐ x ∂μ, source a m x = Real.exp (-x / 2) * x ^ m / index a ^ (m + 1) := by
  unfold source
  filter_upwards [Lp.coeFn_smul (index a ^ (m + 1))⁻¹ (vector m), vector_apply m] with x hx hm
  rw [hx, Pi.smul_apply, smul_eq_mul, hm, moment, div_eq_mul_inv _ (index a ^ (m + 1)), mul_comm]

theorem integrable_coefficient (j : ℕ) (f : H) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y => Real.exp (-(x + y) / 2) * kernelCoeff j * y ^ j * f y /
      (Real.pi * (x + y))) μ := by
  refine ((integrable_cauchy (Lp.memLp (damp j f)) hx).const_mul
    (kernelCoeff j * Real.exp (-x / 2) / π)).congr ?_
  filter_upwards [damp_apply j f] with y hy
  rw [hy, moment, show -(x + y) / 2 = -x / 2 + -y / 2 by ring, Real.exp_add, add_comm y x]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem coefficient_apply (j : ℕ) (f : H) :
    ∀ᵐ x ∂μ, coefficient j f x =
      ∫ y in Ioi (0 : ℝ), Real.exp (-(x + y) / 2) * kernelCoeff j * y ^ j * f y /
        (Real.pi * (x + y)) := by
  filter_upwards [Lp.coeFn_smul (kernelCoeff j) (damp 0 (operator (damp j f))),
    damp_apply 0 (operator (damp j f)), operator_apply (damp j f)] with x hsm hw hop
  change (kernelCoeff j • damp 0 (operator (damp j f)) : H) x = _
  rw [hsm, Pi.smul_apply, smul_eq_mul, hw, hop, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [damp_apply j f] with y hy
  rw [hy, moment, moment, pow_zero, show -(x + y) / 2 = -x / 2 + -y / 2 by ring, Real.exp_add]
  ring

theorem coefficient_bound (j : ℕ) (f : H) :
    ‖coefficient j f‖ ≤ (|kernelCoeff j| * (2 ^ j * j.factorial)) * ‖f‖ := by
  change ‖kernelCoeff j • damp 0 (operator (damp j f))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((damp_zero_bound _).trans
    ((operator_bound _).trans (damp_bound _ _))) (abs_nonneg _)

theorem norm_coefficient (j : ℕ) :
    ‖coefficient j‖ ≤ |kernelCoeff j| * (2 ^ j * j.factorial) :=
  (coefficient j).opNorm_le_bound (by positivity) (coefficient_bound j)

theorem one_le_abs_index (a : ℕ) : 1 ≤ |index a| := by
  by_cases ha : a = 0
  · simp [ha, index]
  have h : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  rw [index, ite_eq_right ha, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ (a : ℝ))]
  linarith

theorem source_bound (a m : ℕ) : ‖source a m‖ ≤ 2 ^ m * m.factorial := by
  rw [source, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (one_le_pow₀ (one_le_abs_index a)))) (vector_bound m)

private theorem kernelCoeff_zero : kernelCoeff 0 = 1 := by
  have h : Real.Gamma ((2 : ℝ)⁻¹) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  simp [kernelCoeff, kernelGerm, h]

theorem coefficient_zero (f : H) : coefficient 0 f = damp 0 (operator (damp 0 f)) := by
  simp [coefficient, kernelCoeff_zero]

theorem coefficient_zero_pair (f g : H) :
    ⟪coefficient 0 f, g⟫ = π⁻¹ * ⟪laplace (damp 0 f), laplace (damp 0 g)⟫ := by
  rw [coefficient_zero, damp_symmetric, operator_pair]

theorem coefficient_zero_positive : (coefficient 0).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).2 ⟨?_, ?_⟩
  · intro f g
    change ⟪coefficient 0 f, g⟫ = ⟪f, coefficient 0 g⟫
    rw [real_inner_comm (coefficient 0 g) f, coefficient_zero_pair, coefficient_zero_pair,
      real_inner_comm]
  · intro f
    rw [coefficient_zero_pair, real_inner_self_eq_norm_sq]
    positivity

theorem leading_lower (f : H) :
    ‖f‖ ^ 2 ≤ ⟪f + coefficient 0 f, f⟫ := by
  rw [inner_add_left, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (coefficient_zero_positive.inner_nonneg_left _)

theorem leading_unit : IsUnit (1 + coefficient 0) := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := 1) zero_lt_one
  intro f
  rw [Real.norm_eq_abs, NNReal.coe_one, mul_one]
  exact (leading_lower f).trans (le_abs_self _)

/-- The actual bounded linear equivalence on \(L^2\), common to every label and degree. -/
def leading : H ≃L[ℝ] H := ContinuousLinearEquiv.ofUnit leading_unit.unit

theorem leading_apply (f : H) : leading f = f + coefficient 0 f := rfl

theorem leading_norm_ge (f : H) : ‖f‖ ≤ ‖leading f‖ := by
  by_cases h : f = 0
  · simp [h]
  refine (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h)).mp ?_
  rw [← sq]
  exact (leading_lower _).trans (real_inner_le_norm _ _)

theorem inverse_bound (f : H) : ‖leading.symm f‖ ≤ ‖f‖ := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using leading_norm_ge (leading.symm f)

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
