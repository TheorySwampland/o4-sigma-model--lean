module

public import O4.Sector.Tilted
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The ray equation at every original index

The scalar Cauchy kernel estimate is the horizontal-line counterpart of
PaperLib's private `inv_sq_vertical_eq` and `integrable_inv_sq_vertical` in
`Analysis/Complex/HardySpace/HalfPlane.lean`, lines 517–529, commit
6fbdced1be1cb1154052f19f5ca64052e32dc819. See license/PaperLib.txt.

The test vectors, output maps and operator are all given by their original
ray formulas. The equations retain the real index `1` and every negative
even index separately.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open MeasureTheory Filter Set Carleman
open scoped Real InnerProductSpace ComplexConjugate ENNReal
noncomputable section

theorem horizontal_mem {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (fun t : ℝ => (z - (t : ℂ))⁻¹) 2 μ := by
  have he : (fun t : ℝ => ‖(z - (t : ℂ))⁻¹‖ ^ 2) =
      fun t : ℝ => (z.im ^ 2)⁻¹ * (1 + ((t - z.re) / z.im) ^ 2)⁻¹ := by
    ext t
    have hnorm : ‖z - (t : ℂ)‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      ring
    rw [norm_inv, inv_pow, hnorm, ← mul_inv]
    congr 1
    field_simp [hz]
    ring
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop), he]
  exact (((integrable_inv_one_add_sq.comp_div hz).comp_sub_right z.re).const_mul _).integrableOn

/-- Original scalar source on the straight ray. -/
def rayPole (ρ : ℂ) (a : ℕ) (s : ℝ) := ((index a : ℂ) - ρ * s)⁻¹

variable {ρ : ℂ} {w : ℝ → ℂ}

theorem index_nonzero (a : ℕ) : index a ≠ 0 := by
  cases a with
  | zero => simp [index]
  | succ j => rw [index_succ_rate]; exact neg_ne_zero.mpr (rate_pos j).ne'

theorem rayPole_mem (hi : 0 < ρ.im) (a : ℕ) : MemLp (rayPole ρ a) 2 μ := by
  have hn : ρ ≠ 0 := by intro he; rw [he, Complex.zero_im] at hi; exact lt_irrefl _ hi
  have hz : ((index a : ℂ) / ρ).im ≠ 0 := by
    rw [Complex.div_im, Complex.ofReal_im, zero_mul, zero_div, zero_sub, Complex.ofReal_re]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (index_nonzero a) hi.ne')
      (Complex.normSq_pos.mpr hn).ne')
  refine ((horizontal_mem hz).const_mul ρ⁻¹).ae_eq ?_
  filter_upwards with t
  rw [rayPole, ← mul_inv, mul_sub, mul_div_cancel₀ _ hn]

/-- Contour source in the Hilbert space. -/
def raySource (hi : 0 < ρ.im) (a : ℕ) : Continuum := (rayPole_mem hi a).toLp _

theorem raySource_apply (hi : 0 < ρ.im) (a : ℕ) :
    ⇑(raySource hi a) =ᵐ[μ] rayPole ρ a := (rayPole_mem hi a).coeFn_toLp

theorem contourSource_eq (hr : 0 < ρ.re) (hi : 0 < ρ.im) (a : ℕ) :
    contourSource (tiltedLaplace hr) (raySource hi 0) a = raySource hi a := by
  cases a with
  | zero => rfl
  | succ j =>
    rw [contourSource]
    apply Lp.ext
    filter_upwards [Lp.coeFn_neg (tiltedLaplace hr (mode j)), tiltedLaplace_mode hr j,
      raySource_apply hi (j+1)] with t hn hm hs
    rw [hn, Pi.neg_apply, hm, hs, rayPole, index_succ_rate, Complex.ofReal_neg,
      sub_eq_add_neg, ← neg_add, inv_neg]

/-- Test functional with the multiplier and one Cauchy denominator. -/
def rayTest (hi : 0 < ρ.im) (hw : MemLp w ∞ μ) (a : ℕ) : Continuum →L[ℂ] ℂ :=
  pairing (multiply hw (raySource hi a))

theorem rayTest_apply (hi : 0 < ρ.im) (hw : MemLp w ∞ μ) (a : ℕ) (x : Continuum) :
    rayTest hi hw a x = ∫ s, w s * rayPole ρ a s * x s ∂μ := by
  rw [rayTest, pairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [multiply_apply hw (raySource hi a), raySource_apply hi a] with t hm hs
  rw [hm, hs]

theorem pairing_multiply (hw : MemLp w ∞ μ) (f g : Continuum) :
    pairing f (multiply hw g) = pairing (multiply hw f) g := by
  rw [pairing_apply, pairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [multiply_apply hw g, multiply_apply hw f] with s hg hf
  rw [hg, hf]
  ring

theorem mode_pairing (j : ℕ) (x : Continuum) : ⟪mode j, x⟫_ℂ = pairing (mode j) x := by
  rw [mode_inner, pairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [mode_apply j] with t ht
  rw [ht]

theorem contourTest_eq (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hw : MemLp w ∞ μ) (a : ℕ) :
    contourTest (weightedLaplace hr hw) (rayTest hi hw 0) a = rayTest hi hw a := by
  cases a with
  | zero => rfl
  | succ j =>
    apply ContinuousLinearMap.ext
    intro x
    change -⟪mode j, tiltedLaplace hr (multiply hw x)⟫_ℂ =
      pairing (multiply hw (raySource hi (j+1))) x
    rw [mode_pairing, ← tiltedLaplace_pairing, pairing_multiply,
      ← contourSource_eq hr hi (j+1), contourSource, map_neg, map_neg,
      _root_.neg_apply]

theorem rayTest_laplace (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hw : MemLp w ∞ μ)
    (a : ℕ) (x : Continuum) :
    rayTest hi hw a (tiltedLaplace hr x) =
      ∫ t, weightedLaplace hr hw (raySource hi a) t * x t ∂μ := by
  rw [rayTest, ← tiltedLaplace_pairing, pairing_apply]
  rfl

/-- Kernel factorization using the original Cauchy denominator. -/
def rayOperator (hr : 0 < ρ.re) (hw : MemLp w ∞ μ) : Continuum →L[ℂ] Continuum :=
  tiltedLaplace hr ∘L weightedLaplace hr hw

theorem rayOperator_apply (hr : 0 < ρ.re) (hw : MemLp w ∞ μ) (x : Continuum) :
    ⇑(rayOperator hr hw x) =ᵐ[μ]
      fun t => ∫ s, (ρ * ((t : ℂ) + s))⁻¹ * (w s * x s) ∂μ :=
  tiltedLaplace_cauchy hr hw x

/-- Entries of the bounded ray resolvent, retaining the original constant term. -/
def rayEntry (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hw : MemLp w ∞ μ) (a b : ℕ) : ℂ :=
  constantEdge a b + rayTest hi hw b (Ring.inverse (1 + rayOperator hr hw) (raySource hi a))

theorem rayEntry_eq (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hw : MemLp w ∞ μ) :
    rayEntry hr hi hw = contourEntry (tiltedLaplace hr) (weightedLaplace hr hw)
      (raySource hi 0) (rayTest hi hw 0) := by
  funext a b
  rw [rayEntry, contourEntry, contourSource_eq, contourTest_eq]
  rfl

/-- The same ray entry with the multiplier as a free Banach-space parameter. -/
def multiplierEntry (hr : 0 < ρ.re) (hi : 0 < ρ.im) (v : Lp ℂ ∞ μ) : ℕ → ℕ → ℂ :=
  contourEntry (tiltedLaplace hr) (tiltedLaplace hr ∘L multiplication v)
    (raySource hi 0) (pairing (multiplication v (raySource hi 0)))

theorem multiplierEntry_eq (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hw : MemLp w ∞ μ) :
    multiplierEntry hr hi (hw.toLp w) = rayEntry hr hi hw := (rayEntry_eq hr hi hw).symm

set_option maxHeartbeats 550000 in
theorem analyticAt_multiplierEntry (hr : 0 < ρ.re) (hi : 0 < ρ.im)
    {v : Lp ℂ ∞ μ}
    (hu : IsUnit (1 + tiltedLaplace hr ∘L (tiltedLaplace hr ∘L multiplication v))) (a b : ℕ) :
    AnalyticAt ℂ (fun u => multiplierEntry hr hi u a b) v := by
  have hM : AnalyticAt ℂ (fun u : Lp ℂ ∞ μ => multiplication u) v :=
    (multiplication (𝕜 := ℂ)).analyticAt v
  refine contourEntry_analyticAt (F := Continuum) (z := v)
    (U := fun _ => tiltedLaplace hr) (Z := fun m => tiltedLaplace hr ∘L multiplication m)
    (u := fun _ => raySource hi 0) (l := fun m => pairing (multiplication m (raySource hi 0)))
    analyticAt_const ?_ analyticAt_const ?_ ?_ a b
  · exact analytic_operator_comp (analyticAt_const (v := tiltedLaplace hr)) hM
  · exact ((pairing (𝕜 := ℂ)).analyticAt _).comp_of_eq (analytic_operator_apply hM
      (analyticAt_const (v := raySource hi 0))) rfl
  · exact swapped_unit (Z := tiltedLaplace hr) (U := tiltedLaplace hr ∘L multiplication v) hu

theorem analyticAt_rayEntry (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hw : MemLp w ∞ μ)
    (hu : IsUnit (1 + rayOperator hr hw)) (a b : ℕ) :
    AnalyticAt ℂ (fun u => multiplierEntry hr hi u a b) (hw.toLp w) :=
  analyticAt_multiplierEntry hr hi hu a b

/-- Each of the first two scalar boundary terms is itself a Laplace transform. -/
theorem weightedLaplace_source (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hw : MemLp w ∞ μ) (a : ℕ) :
    ⇑(weightedLaplace hr hw (raySource hi a)) =ᵐ[μ]
      rayKernel ρ (fun s => w s * rayPole ρ a s) := by
  filter_upwards [weightedLaplace_apply hr hw (raySource hi a)] with t ht
  rw [ht, rayKernel, rayKernel]
  refine integral_congr_ae ?_
  filter_upwards [raySource_apply hi a] with s hs
  rw [hs]

theorem rayTest_source (hi : 0 < ρ.im) (hw : MemLp w ∞ μ) (a : ℕ) :
    rayTest hi hw a (raySource hi a) = ∫ s, w s * rayPole ρ a s ^ 2 ∂μ := by
  rw [rayTest_apply]
  refine integral_congr_ae ?_
  filter_upwards [raySource_apply hi a] with s hs
  rw [hs, mul_assoc, sq]

variable {B δ : ℝ} {X : Continuum →L[ℂ] Continuum} {W : Continuum}
  {J : ℂ} {k : ℝ → ℂ}

theorem real_kernel_mem (hB : 0 < B) (hr : 0 < ρ.re) (hw : MemLp w ∞ μ)
    (hb : ∀ t > (0 : ℝ), rayKernel ρ w t = k t - Complex.I * dampingKernel B t)
    (t : ℝ) (ht : 0 < t) : MemLp (fun s => k (t + s)) 2 μ := by
  refine ((rayKernel_mem hr hw ht).add
    ((damping_section hB ht.le).const_mul Complex.I)).ae_eq ?_
  filter_upwards [ae_pos] with s hs
  change rayKernel ρ w (t+s) + Complex.I * dampingKernel B (t+s) = k (t+s)
  rw [hb _ (add_pos ht hs), sub_add_cancel]

/-- Pointwise invertibility on the contour-side Hilbert space. -/
theorem rayOperator_unit (hB : 0 < B) (hr : 0 < ρ.re) (hw : MemLp w ∞ μ)
    (hA : HasGap (1 + X) δ) (hX : HasHankelKernel X k)
    (hb : ∀ t > (0 : ℝ), rayKernel ρ w t = k t - Complex.I * dampingKernel B t) :
    IsUnit (1 + rayOperator hr hw) := by
  unfold rayOperator
  apply swapped_unit
  rw [kernel_identity hB hX (weightedLaplace_kernel hr hw) (real_kernel_mem hB hr hw hb) hb]
  exact (hA.damped (synthesis B)).isUnit

/-- Exact summation from the three scalar deformation identities. -/
theorem ray_reconstruction (hB : 0 < B) (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hw : MemLp w ∞ μ)
    (hA : HasGap (1 + X) δ) (hs : IsSelfAdjoint X) (hX : HasHankelKernel X k)
    (hb : ∀ t > (0 : ℝ), rayKernel ρ w t = k t - Complex.I * dampingKernel B t)
    (hg : ∀ᵐ t ∂μ, rayKernel ρ (fun s => w s * rayPole ρ 0 s) t =
      W t - Complex.I * sourceCorrection B t)
    (hreal : ∀ᵐ t ∂μ, conj (W t) = W t)
    (hJ : J = (∫ s, w s * rayPole ρ 0 s ^ 2 ∂μ) +
      Complex.I * scalarCorrection B - Complex.I * (nu B : ℂ)) :
    Summable (fun n => nu B ^ (2 * n) * ‖evalSector (rayEntry hr hi hw) n‖) ∧
      compressed (1 + X) W J = -2 * Complex.I * (nu B : ℂ) +
        ∑' n, (nu B : ℂ) ^ (2 * n) * evalSector (rayEntry hr hi hw) n := by
  rw [rayEntry_eq hr hi hw]
  refine boundary_reconstruction hB hA hs hX (weightedLaplace_kernel hr hw)
    (real_kernel_mem hB hr hw hb) hb ?_ hreal (rayTest_laplace hr hi hw 0) ?_
  · filter_upwards [weightedLaplace_source hr hi hw 0, hg] with t ht he
    exact ht.trans he
  · rw [rayTest_source, hJ]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
