module

public import O4.Contour.Rotate
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rotating an absolutely integrable test form to the imaginary axis

The two test factors give quadratic decay even on the imaginary axis.
No decay of an undamped Fourier kernel is assumed there.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Contour
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section

/-- A coefficient, including its complex tangent. The parameter v need
not be a unit vector. -/
def directed (f : ℂ → ℂ) (v : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), v * f (v * t)

theorem directed_eq {v : ℂ} (hv : v ≠ 0) (f : ℂ → ℂ) : directed f v = radial f v.arg := by
  have hn := norm_pos_iff.mpr hv
  have h := integral_comp_mul_left_Ioi' (along f v.arg) 0 hn
  rw [mul_zero, ← integral_smul] at h
  unfold directed radial
  refine Eq.trans ?_ h
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  rw [real_smul, along, ray_tangent, ray_eq, ofReal_mul, ← mul_assoc,
    norm_mul_exp_arg_mul_I, mul_right_comm, norm_mul_exp_arg_mul_I]

theorem ray_arg {θ t : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) (ht : 0 < t) :
    (ray θ t).arg = θ := by
  rw [ray, mul_comm I, arg_mul_ofReal _ ht, exp_mul_I]
  exact arg_cos_add_sin_mul_I hθ

theorem exp_eq_ray (z : ℂ) : exp z = ray z.im (Real.exp z.re) := by
  rw [ray_eq, ofReal_exp, ← exp_add, re_add_im]

theorem bound_arc {a b : ℝ} (hab : a ≤ b) {f : ℂ → ℂ} {l : Filter ℝ}
    {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0))
    (h : ∀ x y, y ∈ Icc a b → ‖lift f ((x : ℂ) + y * I)‖ ≤ c x) :
    Tendsto (fun x : ℝ ↦ ∫ y in a..b, lift f ((x : ℂ) + y * I)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh := hc.mul_const |b - a|
  rw [zero_mul] at hh
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _))
    (Eventually.of_forall fun x ↦ ?_) hh
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [uIoc_of_le hab] at hy
  exact h x y ⟨hy.1.le, hy.2⟩

theorem radial_of_decay {a b C : ℝ} {f : ℂ → ℂ} (hab : a ≤ b) (hc : 0 ≤ C)
    (hf : ∀ θ ∈ Icc a b, ∀ r : ℝ, 0 < r → DifferentiableAt ℂ f (ray θ r))
    (hbound : ∀ θ ∈ Icc a b, ∀ r : ℝ, 0 < r → ‖f (ray θ r)‖ ≤ C / (1 + r ^ 2)) :
    radial f a = radial f b := by
  have hd : ∀ z : ℂ, z.im ∈ Icc a b → DifferentiableAt ℂ (lift f) z := by
    intro z hz
    have hdz : DifferentiableAt ℂ f (exp z) := by
      rw [exp_eq_ray z]
      exact hf _ hz _ (Real.exp_pos _)
    exact (differentiableAt_exp).mul (hdz.comp z differentiableAt_exp)
  have hint (θ : ℝ) (hθ : θ ∈ Icc a b) : IntegrableOn (along f θ) (Ioi 0) := by
    have hco : ContinuousOn (along f θ) (Ioi 0) := by
      intro r hr
      exact (continuousAt_const.mul ((hf θ hθ r hr).continuousAt.comp
        (continuous_const.mul Complex.continuous_ofReal).continuousAt)).continuousWithinAt
    refine (integrable_inv_one_add_sq.integrableOn.const_mul C).mono'
      (hco.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [along, norm_mul, ray_norm zero_le_one, one_mul, ← div_eq_mul_inv]
    exact hbound θ hθ r hr
  have hb (x y : ℝ) (hy : y ∈ Icc a b) :
      ‖lift f ((x : ℂ) + y * I)‖ ≤ Real.exp x * (C / (1 + Real.exp x ^ 2)) := by
    rw [lift, norm_mul, exp_add, ← ofReal_exp, norm_mul, norm_exp_ofReal_mul_I, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_one, ← ray_eq]
    exact mul_le_mul_of_nonneg_left (hbound y hy _ (Real.exp_pos x)) (Real.exp_pos _).le
  refine radial_eq_of_lift hab (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hd z (Ioo_subset_Icc_self hz)) (hint _ ⟨le_rfl,hab⟩) (hint _ ⟨hab,le_rfl⟩) ?_ ?_
  · have ht : Tendsto (fun x : ℝ ↦ Real.exp (-x) * C) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const C
    refine bound_arc hab ht fun x y hy ↦ (hb x y hy).trans ?_
    rw [Real.exp_neg, inv_mul_eq_div, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    nlinarith [show Real.exp x * C * Real.exp x = C * Real.exp x ^ 2 by ring]
  · have ht : Tendsto (fun x : ℝ ↦ Real.exp x * C) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.mul_const C
    refine bound_arc hab ht fun x y hy ↦ (hb x y hy).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_self hc (le_add_of_nonneg_right (sq_nonneg _)))
      (Real.exp_pos _).le

theorem directed_to_axis {v : ℂ} (hv : v ≠ 0) (hθ : v.arg ≤ Real.pi / 2)
    {C : ℝ} {f : ℂ → ℂ} (hc : 0 ≤ C)
    (hf : ∀ θ ∈ Icc v.arg (Real.pi/2), ∀ r : ℝ, 0 < r → DifferentiableAt ℂ f (ray θ r))
    (hbound : ∀ θ ∈ Icc v.arg (Real.pi/2), ∀ r : ℝ, 0 < r →
      ‖f (ray θ r)‖ ≤ C / (1 + r ^ 2)) :
    directed f v = directed f I := by
  rw [directed_eq hv, directed_eq I_ne_zero, arg_I]
  exact radial_of_decay hθ hc hf hbound

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Contour
