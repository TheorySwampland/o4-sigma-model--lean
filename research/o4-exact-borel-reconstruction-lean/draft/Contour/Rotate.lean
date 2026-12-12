module

public import O4.Borel.Laplace
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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

/-- Angular endpoint estimates need only pointwise decay away from the two
end directions and a uniform bound over the closed angular interval. -/
theorem vertical_vanish {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g {z | z.im ∈ Icc a b}) {l : Filter ℝ} [l.IsCountablyGenerated]
    {M : ℝ} (hbound : ∀ᶠ x in l, ∀ y ∈ Icc a b, ‖g ((x : ℂ) + y * I)‖ ≤ M)
    (hlim : ∀ y ∈ Ioo a b, Tendsto (fun x : ℝ ↦ g ((x : ℂ) + y * I)) l (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∫ y in a..b, g ((x : ℂ) + y * I)) l (𝓝 0) := by
  have hmeas (x : ℝ) :
      AEStronglyMeasurable (fun y : ℝ ↦ g ((x : ℂ) + y * I)) (volume.restrict (Ι a b)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    refine hc.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
    intro y hy
    rw [uIoc_of_le hab] at hy
    change (((x : ℂ) + y * I)).im ∈ Icc a b
    simpa using (show y ∈ Icc a b from ⟨hy.1.le, hy.2⟩)
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (f := fun _ ↦ (0 : ℂ)) (l := l) (fun _ ↦ M)
    (Eventually.of_forall hmeas) (hbound.mono fun x hx ↦ ae_of_all _ fun y hy ↦
      hx y (by rw [uIoc_of_le hab] at hy; exact ⟨hy.1.le, hy.2⟩))
    intervalIntegrable_const (by
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) b] with y hy h
      rw [uIoc_of_le hab] at h
      exact hlim y ⟨h.1, lt_of_le_of_ne h.2 hy⟩)
  simpa using h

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

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Contour
