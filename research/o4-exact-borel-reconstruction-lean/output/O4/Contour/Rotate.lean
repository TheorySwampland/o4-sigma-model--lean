module

public import O4.Borel.Laplace
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotation within a nonsingular sector up to its boundary

The exponential change of variables makes an annular sector a rectangle.
The rectangular Cauchy theorem only requires continuity on the boundary.
In particular a boundary value on the imaginary axis may be used without
assuming any analytic continuation across that axis or through the origin.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Contour
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section

/-- Oriented radial integrand. -/
def along (f : ℂ → ℂ) (θ t : ℝ) : ℂ := ray θ 1 * f (ray θ t)

/-- The transformed one-form in logarithmic coordinates. -/
def lift (f : ℂ → ℂ) (z : ℂ) : ℂ := exp z * f (exp z)

def radial (f : ℂ → ℂ) (θ : ℝ) : ℂ := ∫ t in Ioi (0 : ℝ), along f θ t

theorem lift_eq (f : ℂ → ℂ) (θ t : ℝ) :
    lift f ((t : ℂ) + θ * I) = Real.exp t • along f θ (Real.exp t) := by
  unfold lift along
  rw [exp_add, ← ofReal_exp, ray_tangent, ray_eq, real_smul, mul_assoc]

theorem radial_eq (f : ℂ → ℂ) (θ : ℝ) :
    (∫ x : ℝ, lift f ((x : ℂ) + θ * I)) = radial f θ := by
  simp only [lift_eq, integral_comp_exp, radial]

theorem integrable_lift_iff (f : ℂ → ℂ) (θ : ℝ) :
    Integrable (fun x : ℝ ↦ lift f ((x : ℂ) + θ * I)) ↔
      IntegrableOn (along f θ) (Ioi (0 : ℝ)) := by
  simp only [lift_eq, integrable_comp_exp]

/-- Horizontal shift between arbitrary lines. There is no pole in the open strip. -/
theorem horizontal_shift {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g {z | z.im ∈ Icc a b})
    (hd : ∀ z : ℂ, z.im ∈ Ioo a b → DifferentiableAt ℂ g z)
    (ha : Integrable (fun x : ℝ ↦ g ((x : ℂ) + a * I)))
    (hb : Integrable (fun x : ℝ ↦ g ((x : ℂ) + b * I)))
    (hR : Tendsto (fun R : ℝ ↦ ∫ y in a..b, g ((R : ℂ) + y * I)) atTop (𝓝 0))
    (hL : Tendsto (fun R : ℝ ↦ ∫ y in a..b, g ((R : ℂ) + y * I)) atBot (𝓝 0)) :
    (∫ x : ℝ, g ((x : ℂ) + a * I)) = ∫ x : ℝ, g ((x : ℂ) + b * I) := by
  have hrect (R : ℝ) :
      (∫ x in (-R)..R, g ((x : ℂ) + a * I)) -
        (∫ x in (-R)..R, g ((x : ℂ) + b * I)) +
        I * (∫ y in a..b, g ((R : ℂ) + y * I)) -
        I * (∫ y in a..b, g (((-R : ℝ) : ℂ) + y * I)) = 0 := by
    refine integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g
      ⟨-R, a⟩ ⟨R, b⟩ ∅ countable_empty (hc.mono ?_) ?_
    · intro z hz
      change z.im ∈ Icc a b
      exact (uIcc_of_le hab) ▸ (show z.im ∈ uIcc a b from hz.2)
    · intro z hz
      apply hd z
      simpa only [min_eq_left hab, max_eq_right hab] using
        (show z.im ∈ Ioo (min a b) (max a b) from hz.1.2)
  have h := (((intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id)).add
    (hR.const_mul I)).sub ((hL.comp tendsto_neg_atTop_atBot).const_mul I)
  have h0 := tendsto_nhds_unique h
    ((tendsto_const_nhds (x := (0 : ℂ))).congr (fun R ↦ (hrect R).symm))
  simpa only [mul_zero, add_zero, sub_zero, sub_eq_zero] using h0

theorem radial_eq_of_lift {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (lift f) {z | z.im ∈ Icc a b})
    (hd : ∀ z : ℂ, z.im ∈ Ioo a b → DifferentiableAt ℂ (lift f) z)
    (ha : IntegrableOn (along f a) (Ioi 0)) (hb : IntegrableOn (along f b) (Ioi 0))
    (hR : Tendsto (fun R : ℝ ↦ ∫ y in a..b, lift f ((R : ℂ) + y * I)) atTop (𝓝 0))
    (hL : Tendsto (fun R : ℝ ↦ ∫ y in a..b, lift f ((R : ℂ) + y * I)) atBot (𝓝 0)) :
    radial f a = radial f b := by
  rw [← radial_eq, ← radial_eq]
  exact horizontal_shift hab hc hd ((integrable_lift_iff f a).mpr ha)
    ((integrable_lift_iff f b).mpr hb) hR hL

/-! ## Test forms with quadratic decay -/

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
  change v * f (v * t) = ‖v‖ • along f v.arg (‖v‖ * t)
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
    (h : ∀ x y : ℝ, y ∈ Icc a b → ‖lift f ((x : ℂ) + y * I)‖ ≤ c x) :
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
        (f := ray θ) (x := r) (by unfold ray; fun_prop))).continuousWithinAt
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
