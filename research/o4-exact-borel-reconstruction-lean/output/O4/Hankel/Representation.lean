module

public import O4.Hankel.Real
public import O4.Hankel.Rotate
public import O4.Sector.Physical
import Mathlib.Tactic.Ring

/-!
# Real parts of the three moments

Exponential probes give an absolutely convergent comparison with the
imaginary axis. Uniqueness of the Laplace transform then gives the
operator, the vector and the scalar separately. No pole is crossed in
this comparison. The residues enter later when the two sides of the
positive real axis are compared.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open MeasureTheory Complex Set Carleman Sector Contour
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {ρ : ℂ} {B : ℝ}

/-- A test at any positive rate, including noninteger rates. -/
theorem tilted_test (hr : 0 < ρ.re) (a : Rate) :
    ⇑(tiltedLaplace hr (test a.property)) =ᵐ[μ]
      fun s ↦ rational (some a) (ρ * (s : ℂ)) := by
  filter_upwards [tiltedLaplace_apply hr (test a.property), ae_pos] with s he hs
  have hz : 0 < ((a.val : ℂ) + ρ * s).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    exact add_pos a.property (mem_openRightHalfPlane_iff.mp (ray_point hr hs))
  rw [he, tiltedTransform_eq, rational, ← rayExp_integral hz]
  refine integral_congr_ae ?_
  filter_upwards [test_ae a.property] with t ht
  rw [ht, rayExp, ← Complex.exp_add]
  congr 1
  ring

theorem test_pairing {a : ℝ} (ha : 0 < a) (x : HalfLine) :
    ⟪test ha,x⟫_ℂ = pairing (test ha) x := by
  rw [test_inner, halfPlaneLaplace_def, pairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [test_ae ha] with t ht
  rw [ht,mul_comm]

def probeOnRay (hr : 0 < ρ.re) (hi : 0 < ρ.im) : Probe → HalfLine
  | none => raySource hi 0
  | some a => tiltedLaplace hr (test a.property)

theorem probeOnRay_ae (hr : 0 < ρ.re) (hi : 0 < ρ.im) (a : Probe) :
    ⇑(probeOnRay hr hi a) =ᵐ[μ] fun s ↦ rational a (ρ * (s : ℂ)) := by
  cases a with
  | none =>
    filter_upwards [raySource_apply hi 0] with s hs
    simp [probeOnRay, hs, rayPole, index, rational]
  | some a => exact tilted_test hr a

theorem tilted_form (hB : 0 < B) (hr : 0 < ρ.re) (hi : 0 < ρ.im) (a b : Probe) :
    pairing (probeOnRay hr hi a) (multiply (physical_mem hr hi hB) (probeOnRay hr hi b)) =
      directed (form B gammaRatio a b) ρ / (Real.pi : ℂ) := by
  rw [pairing_apply, directed, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [probeOnRay_ae hr hi a, probeOnRay_ae hr hi b,
    multiply_apply (physical_mem hr hi hB) (probeOnRay hr hi b)] with s ha hb hm
  rw [hm, ha, hb, physicalWeight, form]
  have he : -(2 * ((B : ℂ) * ρ)) * (s : ℂ) = -(2 * (B : ℂ)) * (ρ * (s : ℂ)) := by ring
  rw [he]
  ring

theorem pairing_as_real (hB : 0 < B) (hr : 0 < ρ.re) (hi : 0 < ρ.im) (a b : Probe) :
    ⟪vector a, J B (vector b)⟫_ℂ =
      ((pairing (probeOnRay hr hi a)
        (multiply (physical_mem hr hi hB) (probeOnRay hr hi b))).re : ℂ) := by
  rw [tilted_form hB hr hi, pairing_on_ray hB hr hi]

theorem operator_eq (hB : 0 < B) (hr : 0 < ρ.re) (hi : 0 < ρ.im) :
    X B = realOperator (weightedLaplace hr (physical_mem hr hi hB) ∘L tiltedLaplace hr) := by
  apply test_operator_ext
  intro a b
  rw [test_realOperator, X, inner_block, test_pairing, ContinuousLinearMap.comp_apply,
    weightedLaplace, ContinuousLinearMap.comp_apply, ← tiltedLaplace_pairing]
  exact pairing_as_real hB hr hi (some a) (some b)

theorem forcing_eq (hB : 0 < B) (hr : 0 < ρ.re) (hi : 0 < ρ.im) :
    W B = realVector (weightedLaplace hr (physical_mem hr hi hB) (raySource hi 0)) := by
  apply test_ext
  intro a ha
  rw [test_realVector, W, inner_forcing, test_pairing, weightedLaplace,
    ContinuousLinearMap.comp_apply, ← tiltedLaplace_pairing]
  exact pairing_as_real hB hr hi (some ⟨a,ha⟩) none

theorem direct_eq (hB : 0 < B) (hr : 0 < ρ.re) (hi : 0 < ρ.im) :
    direct B = realMoment ρ B 2 0 := by
  have h := pairing_on_ray hB hr hi none none
  change direct B = _ at h
  have hform : form B gammaRatio none none = gammaMoment (2*B) 2 := by
    funext z
    simp only [form, rational, gammaMoment, ofReal_mul, ofReal_ofNat, div_eq_mul_inv, ← inv_pow]
    ring
  rw [h, hform, realMoment, add_zero]
  rfl

theorem represents (hB : 0 < B) (hr : 0 < ρ.re) (hi : 0 < ρ.im) :
    Sector.Represents ρ B (X B) (W B) (direct B) := by
  have hw := physical_mem hr hi hB
  refine ⟨?_,?_,direct_eq hB hr hi⟩
  · rw [operator_eq hB hr hi]
    have h := realOperator_kernel (weightedLaplace_kernel hr hw)
      (fun _ ht ↦ rayKernel_mem hr hw ht)
    simp only [physicalKernel_eq] at h
    exact h
  · rw [forcing_eq hB hr hi]
    filter_upwards [realVector_ae (weightedLaplace hr hw (raySource hi 0)),
      weightedLaplace_source hr hi hw 0] with t h h'
    rw [h, h', physicalSource_eq, realMoment]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
