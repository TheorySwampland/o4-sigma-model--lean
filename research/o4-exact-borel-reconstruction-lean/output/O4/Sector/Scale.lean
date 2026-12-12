module

public import O4.Sector.Ray
public import O4.Carleman.ComplexLaplace
import Mathlib.Tactic.Ring

/-!
# Scaling to the weighted Carleman equation

Split a tilted contour weight into its ray Jacobian, a bounded multiplier
`W` and the exponential half-weight. The original integral operator becomes
`C W D` and the analytically normalized equation has operator `1 + D C W`.
No inverse of the damping multiplier is needed.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open MeasureTheory Filter Set Carleman
open scoped Real InnerProductSpace ENNReal
noncomputable section

variable {ρ z : ℂ} {w f : ℝ → ℂ} {W : HC →L[ℂ] HC}

/-- The normalization includes the Jacobian of the ray. -/
def Scaled (ρ z : ℂ) (w f : ℝ → ℂ) (W : HC →L[ℂ] HC) : Prop :=
  (∀ x : HC, ∀ᵐ s ∂μ, W x s = f s * x s) ∧
  (∀ᵐ s ∂μ, w s = (ρ / (π : ℂ)) * f s * attenuation z s)

theorem Scaled.operator (h : Scaled ρ z w f W)
    (hr : 0 < ρ.re) (hz : 0 < z.re) (hw : MemLp w ∞ μ) :
    rayOperator hr hw = complexOperator * W * complexDamp z := by
  have hρ : ρ ≠ 0 := by intro he; rw [he, Complex.zero_re] at hr; exact lt_irrefl _ hr
  apply ContinuousLinearMap.ext
  intro x
  change rayOperator hr hw x = complexOperator (W (complexDamp z x))
  apply Lp.ext
  filter_upwards [rayOperator_apply hr hw x,
    complexOperator_apply (W (complexDamp z x))] with t hray hcar
  rw [hray, hcar]
  refine integral_congr_ae ?_
  filter_upwards [h.1 (complexDamp z x), complexDamp_apply hz x, h.2] with s hW hD hs
  rw [hs, hW, hD, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  calc
    _ = (ρ⁻¹ * ρ) * (f s * (attenuation z s * x s) *
        ((π : ℂ)⁻¹ * ((t : ℂ) + (s : ℂ))⁻¹)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hρ, one_mul]

theorem Scaled.test (h : Scaled ρ z w f W)
    (hi : 0 < ρ.im) (hz : 0 < z.re) (hw : MemLp w ∞ μ) (b : ℕ) (x : HC) :
    rayTest hi hw b x = (ρ / (π : ℂ)) *
      pairing (W (raySource hi b)) (complexDamp z x) := by
  rw [rayTest_apply, pairing_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h.1 (raySource hi b), raySource_apply hi b, complexDamp_apply hz x, h.2]
    with s hW hv hD hs
  rw [hW, hv, hD, hs]
  ring

theorem Scaled.unit_iff (h : Scaled ρ z w f W) (hr : 0 < ρ.re) (hz : 0 < z.re)
    (hw : MemLp w ∞ μ) :
    IsUnit (1 + rayOperator hr hw) ↔
      IsUnit (1 + complexDamp z * complexOperator * W) := by
  rw [h.operator hr hz hw, mul_assoc (complexDamp z)]
  exact swapped_unit_iff (U := complexOperator * W) (Z := complexDamp z)

theorem Scaled.solution (h : Scaled ρ z w f W)
    (hr : 0 < ρ.re) (hz : 0 < z.re) (hw : MemLp w ∞ μ)
    (hu : IsUnit (1 + rayOperator hr hw)) (x : HC) :
    complexDamp z (Ring.inverse (1 + rayOperator hr hw) x) =
      Ring.inverse (1 + complexDamp z * complexOperator * W) (complexDamp z x) := by
  rw [h.operator hr hz hw] at hu ⊢
  rw [mul_assoc (complexDamp z)]
  exact (swapped_push (U := complexDamp z) (Z := complexOperator * W) hu x).symm

/-- Every entry is the damped resolvent pairing, with the original constant term. -/
theorem Scaled.entry (h : Scaled ρ z w f W)
    (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hz : 0 < z.re) (hw : MemLp w ∞ μ)
    (hu : IsUnit (1 + rayOperator hr hw)) (a b : ℕ) :
    rayEntry hr hi hw a b =
      constantEdge a b + (ρ / (π : ℂ)) * pairing (W (raySource hi b))
        (Ring.inverse (1 + complexDamp z * complexOperator * W)
          (complexDamp z (raySource hi a))) := by
  rw [rayEntry, h.test hi hz hw, h.solution hr hz hw hu]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
