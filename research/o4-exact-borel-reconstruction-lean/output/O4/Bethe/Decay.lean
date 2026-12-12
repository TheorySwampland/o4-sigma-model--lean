module

public import O4.Bethe.Kernel
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Integral.RpowLaplace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Positivity, decay and mass of the O(4) kernel

On the positive frequency half-line the multiplier is convex. Combining two
integrations by parts into one primitive gives a positive integrand and a sharp
enough bound `x² K(x) ≤ 1`. In particular Fourier inversion at zero is justified
in L¹, including when the data in the Bethe equation have either sign.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory FourierTransform Filter Set
open scoped Real Topology

noncomputable section

private def q (t : ℝ) := Real.exp (-π * t)
private def u (t : ℝ) := 2 * q t / (1 + q t)
private def v (t : ℝ) := -2 * π * q t / (1 + q t) ^ 2
private def w (t : ℝ) := 2 * π ^ 2 * q t * (1 - q t) / (1 + q t) ^ 3

private theorem q_pos (t : ℝ) : 0 < q t := Real.exp_pos _

private theorem q_deriv (t : ℝ) : HasDerivAt q (q t * -π) t := by
  unfold q
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-π)).exp

private theorem u_deriv (t : ℝ) : HasDerivAt u (v t) t := by
  have hp := q_pos t
  have h := ((q_deriv t).const_mul 2).div ((q_deriv t).const_add 1)
    (show 1 + q t ≠ 0 by positivity)
  convert h using 1
  · rfl
  unfold v
  ring

private theorem v_deriv (t : ℝ) : HasDerivAt v (w t) t := by
  have hp := q_pos t
  have h := ((q_deriv t).const_mul (-2 * π)).div (((q_deriv t).const_add 1).pow 2)
    (show (1 + q t) ^ 2 ≠ 0 by positivity)
  convert h using 1
  · rfl
  simp only [w, Pi.pow_apply]
  field_simp
  ring

private theorem w_nonneg (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ w t := by
  have hp := q_pos t
  have hq : 0 ≤ 1 - q t := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (mem_Ioi.mp ht).le))
  unfold w
  positivity

private theorem q_tendsto : Tendsto q atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))

private theorem u_tendsto : Tendsto u atTop (𝓝 0) := by
  simpa only [mul_zero, zero_div] using! (q_tendsto.const_mul 2).div (q_tendsto.const_add 1)
    (by norm_num : (1 : ℝ) + 0 ≠ 0)

private theorem v_tendsto : Tendsto v atTop (𝓝 0) := by
  simpa only [mul_zero, zero_div] using! (q_tendsto.const_mul (-2 * π)).div ((q_tendsto.const_add 1).pow 2)
    (by norm_num : ((1 : ℝ) + 0) ^ 2 ≠ 0)

private theorem w_integrable : IntegrableOn w (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => v_deriv t) w_nonneg v_tendsto

private theorem w_integral : (∫ t in Ioi 0, w t) = π / 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => v_deriv t) w_nonneg v_tendsto]
  simp [v, q]
  ring

private theorem u_integrable : IntegrableOn u (Ioi 0) := by
  have hq : IntegrableOn q (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos) 0
  refine (hq.const_mul 2).mono' (Continuous.aestronglyMeasurable ?_) ?_
  · exact continuous_iff_continuousAt.mpr fun t => (u_deriv t).continuousAt
  · filter_upwards with t
    have hp := q_pos t
    rw [Real.norm_of_nonneg (show 0 ≤ u t by unfold u; positivity)]
    exact div_le_self (by positivity) (le_add_of_nonneg_right hp.le)

private def primitive (x t : ℝ) :=
  u t * (x * Real.sin (t * x)) + v t * (Real.cos (t * x) - 1)

private theorem primitive_deriv (x t : ℝ) :
    HasDerivAt (primitive x)
      (x ^ 2 * (u t * Real.cos (t * x)) - w t * (1 - Real.cos (t * x))) t := by
  have hx := (hasDerivAt_id' t).mul_const x
  have h := ((u_deriv t).mul (hx.sin.const_mul x)).add ((v_deriv t).mul (hx.cos.sub_const 1))
  convert h using 1
  · rfl
  ring

private theorem primitive_tendsto (x : ℝ) : Tendsto (primitive x) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t => u t * (x * Real.sin (t * x))) atTop (𝓝 0) := by
    apply u_tendsto.zero_mul_isBoundedUnder_le
    refine ⟨‖x‖, ?_⟩
    rw [eventually_map]
    filter_upwards with t
    change ‖x * Real.sin (t * x)‖ ≤ ‖x‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  have h₂ : Tendsto (fun t => v t * (Real.cos (t * x) - 1)) atTop (𝓝 0) := by
    apply v_tendsto.zero_mul_isBoundedUnder_le
    refine ⟨2, ?_⟩
    rw [eventually_map]
    filter_upwards with t
    change ‖Real.cos (t * x) - 1‖ ≤ 2
    exact (norm_sub_le _ _).trans (by
      rw [norm_one, Real.norm_eq_abs]
      linarith [Real.abs_cos_le_one (t * x)])
  simpa only [zero_add] using! h₁.add h₂

private theorem w_cos_integrable (x : ℝ) :
    IntegrableOn (fun t => w t * (1 - Real.cos (t * x))) (Ioi 0) :=
  w_integrable.mul_bdd (c := 2) (by fun_prop) (.of_forall fun t =>
    (norm_sub_le _ _).trans (by
      rw [norm_one, Real.norm_eq_abs]
      linarith [Real.abs_cos_le_one (t * x)]))

private theorem cos_integral (x : ℝ) :
    x ^ 2 * (∫ t in Ioi 0, u t * Real.cos (t * x)) =
    ∫ t in Ioi 0, w t * (1 - Real.cos (t * x)) := by
  have h₁ : IntegrableOn (fun t => x ^ 2 * (u t * Real.cos (t * x))) (Ioi 0) :=
    (u_integrable.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun t => Real.abs_cos_le_one (t * x))).const_mul _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => primitive_deriv x t)
    (h₁.sub (w_cos_integrable x)) (primitive_tendsto x)
  rw [integral_sub h₁ (w_cos_integrable x), integral_const_mul,
    show primitive x 0 = 0 by simp [primitive], sub_zero] at h
  exact sub_eq_zero.mp h

private theorem kernel_cos (x : ℝ) :
    betheKernel x = (∫ t in Ioi 0, u t * Real.cos (t * x)) / π := by
  have heq : (fun t : ℝ => 2 * Real.cos (t * x) / (1 + Real.exp (π * |t|))) =
      fun t => u |t| * Real.cos (|t| * x) := by
    funext t
    have h : Real.cos (|t| * x) = Real.cos (t * x) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, neg_mul, Real.cos_neg]
    rw [h, u, q, neg_mul, Real.exp_neg]
    have := Real.exp_pos (π * |t|)
    field_simp
    ring
  rw [betheKernel, heq, integral_comp_abs (f := fun t => u t * Real.cos (t * x))]
  ring

private theorem tq_integrable : IntegrableOn (fun t => t * q t) (Ioi 0) := by
  simpa [q, neg_mul, show (2 : ℝ) - 1 = 1 by norm_num] using TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := 2) (by norm_num) Real.pi_pos

private theorem tu_integrable : IntegrableOn (fun t => t * u t) (Ioi 0) := by
  refine (tq_integrable.const_mul 2).mono'
    (aestronglyMeasurable_id.mul u_integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hp := q_pos t
  have hu : 0 ≤ u t := by unfold u; positivity
  rw [Real.norm_of_nonneg (mul_nonneg ht.le hu), mul_left_comm 2 t]
  exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) (le_add_of_nonneg_right hp.le)) ht.le

private theorem tw_integrable : IntegrableOn (fun t => t * w t) (Ioi 0) := by
  refine (tq_integrable.const_mul (2 * π ^ 2)).mono'
    (aestronglyMeasurable_id.mul w_integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hp := q_pos t
  have hq : 0 ≤ 1 - q t := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ht.le))
  rw [Real.norm_of_nonneg (mul_nonneg ht.le (w_nonneg t ht)), mul_left_comm (2 * π ^ 2) t]
  apply mul_le_mul_of_nonneg_left _ ht.le
  unfold w
  exact (div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right hp.le))).trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ hp.le))

/-- Two cosine representations with a finite first moment. Differentiating the
second one will also give an integrable derivative of the Bethe kernel. -/
theorem kernel_cosine_representation :
    ∃ f g : ℝ → ℝ, IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioi 0) ∧
      IntegrableOn (fun t => t * f t) (Ioi 0) ∧ IntegrableOn (fun t => t * g t) (Ioi 0) ∧
      (∀ x : ℝ, betheKernel x = (∫ t in Ioi 0, f t * Real.cos (t * x)) / π) ∧
      (∀ x : ℝ, x ^ 2 * betheKernel x =
        ((π / 2) - ∫ t in Ioi 0, g t * Real.cos (t * x)) / π) := by
  refine ⟨u, w, u_integrable, w_integrable, tu_integrable, tw_integrable, kernel_cos, fun x => ?_⟩
  have h : IntegrableOn (fun t => w t * Real.cos (t * x)) (Ioi 0) :=
    w_integrable.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t => Real.abs_cos_le_one _)
  rw [kernel_cos, ← mul_div_assoc, cos_integral]
  simp_rw [mul_sub, mul_one]
  rw [integral_sub w_integrable h, w_integral]

theorem kernel_bounds (x : ℝ) : 0 ≤ betheKernel x ∧ x ^ 2 * betheKernel x ≤ 1 := by
  have h₁ : 0 ≤ ∫ t in Ioi 0, w t * (1 - Real.cos (t * x)) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (w_nonneg t ht) (sub_nonneg.mpr (Real.cos_le_one _))
  have h₂ : (∫ t in Ioi 0, w t * (1 - Real.cos (t * x))) ≤ π := by
    calc
      _ ≤ ∫ t in Ioi 0, w t * 2 :=
        setIntegral_mono_on (w_cos_integrable x) (w_integrable.mul_const 2) measurableSet_Ioi
          fun t ht => mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos (t * x)])
            (w_nonneg t ht)
      _ = π := by rw [integral_mul_const, w_integral]; ring
  constructor
  · by_cases hx : x = 0
    · subst x
      rw [betheKernel]
      refine div_nonneg (integral_nonneg fun t => ?_) (by positivity)
      simp only [mul_zero, Real.cos_zero, mul_one]
      positivity
    · rw [kernel_cos]
      apply div_nonneg _ Real.pi_pos.le
      rw [← cos_integral] at h₁
      exact nonneg_of_mul_nonneg_right h₁ (sq_pos_of_ne_zero hx)
  · rw [kernel_cos, ← mul_div_assoc, cos_integral, div_le_one Real.pi_pos]
    exact h₂

theorem integrable_kernel : Integrable betheKernel := by
  let C := (∫ ξ, ‖symbol ξ‖) + 1
  refine (integrable_inv_one_add_sq.const_mul C).mono' continuous_kernel.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (kernel_bounds x).1, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  unfold C
  nlinarith [(kernel_bounds x).2, (le_abs_self _).trans (kernel_abs_le x)]

theorem fourierInv_kernel : 𝓕⁻ (fun x => (betheKernel x : ℂ)) = symbol := by
  have h : 𝓕 symbol = fun x => (betheKernel x : ℂ) := funext fourier_symbol
  rw [← h]
  exact continuous_symbol.fourierInv_fourier_eq integrable_symbol (by rw [h]; exact integrable_kernel.ofReal)

theorem integral_kernel : (∫ x, betheKernel x) = 1 := by
  have h := congrFun fourierInv_kernel 0
  apply Complex.ofReal_injective
  simpa [Real.fourierInv_eq', integral_complex_ofReal] using h

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
