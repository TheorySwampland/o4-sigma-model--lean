module

public import O4.Sector.Ray
public import O4.Gamma.Correction
public import O4.Borel.Uniqueness
import O4.Carleman.AnalyticLp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical ray, real Hankel moments and analytic continuation

On a fixed upper ray the whole rapidity dependence of the operator is carried
by an `L∞` multiplier. The real Hankel moments are independent inputs to the
comparison with the frequency-space compression. The three signed corrections
come from the actual Gamma quotient and its poles.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open MeasureTheory Filter Set Carleman Metric
open scoped Real InnerProductSpace ComplexConjugate ENNReal
noncomputable section

/-- The parameter β complexifies the rapidity B on the fixed ray ρ. -/
def physicalWeight (ρ β : ℂ) (s : ℝ) : ℂ :=
  (ρ / (π : ℂ)) * Complex.exp (-(2 * (β * ρ)) * (s : ℂ)) * gammaRatio (ρ * s)

variable {ρ β : ℂ} {B δ : ℝ}

theorem physicalWeight_bound (hi : 0 < ρ.im) :
    ∃ M : ℝ, ∀ s > (0 : ℝ), ∀ β : ℂ, 0 < (β * ρ).re → ‖physicalWeight ρ β s‖ ≤ M := by
  obtain ⟨δ, hδ, hπ, hs⟩ := exists_ray_sector hi
  obtain ⟨C, _, hC⟩ := gammaRatio_bound_upper hδ hπ
  refine ⟨‖ρ / (π : ℂ)‖ * C, fun s hpos β hβ => ?_⟩
  have he : ‖Complex.exp (-(2 * (β * ρ)) * (s : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Real.exp_le_one_iff,
      two_mul, Complex.add_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_pos hβ hβ).le) hpos.le
  rw [physicalWeight, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) he) (hC _ (hs s hpos))
    (norm_nonneg _) (norm_nonneg _)

theorem physicalWeight_mem (hi : 0 < ρ.im) (hβ : 0 < (β * ρ).re) :
    MemLp (physicalWeight ρ β) ∞ μ := by
  obtain ⟨M, hM⟩ := physicalWeight_bound hi
  refine memLp_top_of_bound ?_ M (ae_pos.mono fun s hs => hM s hs β hβ)
  have hc : ContinuousOn (physicalWeight ρ β) (Ioi (0 : ℝ)) := by
    intro s hs
    have hn : (ρ * (s : ℂ)).im ≠ 0 := by rw [Complex.im_mul_ofReal]; exact (mul_pos hi hs).ne'
    have hg := (analyticAt_gammaRatio_off_real hn).continuousAt.comp
      (f := fun t : ℝ => ρ * (t : ℂ)) (by fun_prop)
    have he : ContinuousAt (fun t : ℝ =>
        (ρ / (π : ℂ)) * Complex.exp (-(2 * (β * ρ)) * (t : ℂ))) s := by fun_prop
    exact (he.mul hg).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioi

/-- Use a total parameterized function into `L∞`. The formulas below use only
the open set where the elementary exponential bound applies. -/
def physicalLp (ρ β : ℂ) : Lp ℂ ∞ μ := by
  classical
  exact if h : MemLp (physicalWeight ρ β) ∞ μ then h.toLp _ else 0

theorem physicalLp_eq (hi : 0 < ρ.im) (hβ : 0 < (β * ρ).re) :
    physicalLp ρ β = (physicalWeight_mem hi hβ).toLp _ := by
  classical
  rw [physicalLp, dite_eq_left (physicalWeight_mem hi hβ)]

theorem analyticAt_physicalLp (hi : 0 < ρ.im) (hβ : 0 < (β * ρ).re) :
    AnalyticAt ℂ (physicalLp ρ) β := by
  have ho : IsOpen {b : ℂ | 0 < (b * ρ).re} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨r, hr, hur⟩ := Metric.isOpen_iff.mp ho β hβ
  obtain ⟨M, hM⟩ := physicalWeight_bound hi
  have hdom : MemLp (fun _ : ℝ => M) ∞ μ :=
    memLp_top_of_bound (by fun_prop) ‖M‖ (ae_of_all μ fun _ => le_rfl)
  refine analyticAt_lp_of_bound (f := physicalWeight ρ) hr hdom ?_ ?_ ?_
  · intro b hb
    rw [physicalLp_eq hi (hur hb)]
    exact (physicalWeight_mem hi (hur hb)).coeFn_toLp
  · filter_upwards with s
    unfold physicalWeight
    fun_prop
  · filter_upwards [ae_pos] with s hs
    exact fun b hb => hM s hs b (hur hb)

theorem physical_pos (hr : 0 < ρ.re) (hB : 0 < B) : 0 < ((B : ℂ) * ρ).re := by
  rw [Complex.re_ofReal_mul]
  exact mul_pos hB hr

theorem physical_mem (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B) :
    MemLp (physicalWeight ρ (B : ℂ)) ∞ μ :=
  physicalWeight_mem hi (physical_pos hr hB)

/-- The actual ray array, with all labels including zero. -/
def physicalEntry (hr : 0 < ρ.re) (hi : 0 < ρ.im) (B : ℝ) : ℕ → ℕ → ℂ :=
  multiplierEntry hr hi (physicalLp ρ (B : ℂ))

theorem physicalEntry_eq (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B) :
    physicalEntry hr hi B = rayEntry hr hi (physical_mem hr hi hB) := by
  rw [physicalEntry, physicalLp_eq hi (physical_pos hr hB), multiplierEntry_eq]

theorem physicalWeight_moment (ρ : ℂ) (B t s : ℝ) (k : ℕ) :
    physicalWeight ρ B s * rayPole ρ 0 s ^ k * rayExp ρ t s =
      ρ * gammaMoment (2 * B + t) k (ρ * (s : ℂ)) / (π : ℂ) := by
  have hexp : Complex.exp (-(((2 * B + t : ℝ) : ℂ)) * (ρ * (s : ℂ))) =
      Complex.exp (-(2 * ((B : ℂ) * ρ)) * (s : ℂ)) * rayExp ρ t s := by
    rw [rayExp, ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring
  have h0 : (index 0 : ℂ) = 1 := by simp [index]
  rw [physicalWeight, rayPole, gammaMoment, hexp, h0, inv_pow]
  simp only [div_eq_mul_inv]
  ring

theorem physicalKernel_eq (ρ : ℂ) (B t : ℝ) :
    rayKernel ρ (physicalWeight ρ B) t = gammaMomentIntegral (2 * B + t) 0 ρ := by
  rw [rayKernel, gammaMomentIntegral, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards with s
  simpa only [pow_zero, mul_one] using physicalWeight_moment ρ B t s 0

theorem physicalSource_eq (ρ : ℂ) (B t : ℝ) :
    rayKernel ρ (fun s => physicalWeight ρ B s * rayPole ρ 0 s) t =
      gammaMomentIntegral (2 * B + t) 1 ρ := by
  rw [rayKernel, gammaMomentIntegral, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards with s
  simpa only [pow_one] using physicalWeight_moment ρ B t s 1

theorem physicalDirect_eq (ρ : ℂ) (B : ℝ) :
    (∫ s, physicalWeight ρ B s * rayPole ρ 0 s ^ 2 ∂μ) =
      gammaMomentIntegral (2 * B) 2 ρ := by
  rw [gammaMomentIntegral, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards with s
  simpa [rayExp] using physicalWeight_moment ρ B 0 s 2

/-- The real boundary moment. Indices `0, 1, 2` give the Hankel kernel, the
single-source kernel and the direct scalar at zero shift respectively. -/
def realMoment (ρ : ℂ) (B : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  (gammaMomentIntegral (2 * B + t) k ρ).re

theorem physicalKernel_jump (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B)
    (t : ℝ) (ht : 0 < t) :
    rayKernel ρ (physicalWeight ρ B) t =
      realMoment ρ B 0 t - Complex.I * dampingKernel B t := by
  rw [physicalKernel_eq]
  exact gammaMomentIntegral_damping hr hi hB ht.le

variable {X : Continuum →L[ℂ] Continuum} {W : Continuum}

theorem physicalOperator_unit (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B)
    (hA : HasGap (1 + X) δ) (hX : HasHankelKernel X (realMoment ρ B 0)) :
    IsUnit (1 + rayOperator hr (physical_mem hr hi hB)) :=
  rayOperator_unit hB hr (physical_mem hr hi hB) hA hX (physicalKernel_jump hr hi hB)

theorem analyticAt_physicalEntry (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B)
    (hA : HasGap (1 + X) δ) (hX : HasHankelKernel X (realMoment ρ B 0)) (a b : ℕ) :
    AnalyticAt ℝ (fun x => physicalEntry hr hi x a b) B := by
  have hM : AnalyticAt ℂ (fun u => multiplierEntry hr hi u a b) (physicalLp ρ B) := by
    rw [physicalLp_eq hi (physical_pos hr hB)]
    exact analyticAt_rayEntry hr hi (physical_mem hr hi hB)
      (physicalOperator_unit hr hi hB hA hX) a b
  exact (hM.comp (analyticAt_physicalLp hi (physical_pos hr hB))).restrictScalars.comp_of_eq
    (Complex.ofRealCLM.analyticAt B) rfl

/-- The exact choice of rapidity inverse used by the statement. -/
theorem analyticAt_physicalEntry_coupling (hr : 0 < ρ.re) (hi : 0 < ρ.im)
    (h : ∀ B : ℝ, 0 < B → ∃ (X : Continuum →L[ℂ] Continuum) (δ : ℝ),
      HasGap (1 + X) δ ∧ HasHankelKernel X (realMoment ρ B 0))
    {v : ℝ} (hv : v ∈ physicalInterval) (a b : ℕ) :
    AnalyticAt ℝ (fun x : ℝ => physicalEntry hr hi (x⁻¹ / 2 - Real.log 2) a b) v := by
  have hp : 0 < v⁻¹ / 2 - Real.log 2 := by
    have hlt : ((2 * Real.log 2)⁻¹)⁻¹ < v⁻¹ := inv_strictAnti₀ hv.1 hv.2
    rw [inv_inv] at hlt
    linarith
  obtain ⟨X, δ, hA, hX⟩ := h _ hp
  have ha : AnalyticAt ℝ (fun x : ℝ => x⁻¹ / 2 - Real.log 2) v := by
    have hn := hv.1.ne'
    fun_prop
  exact (analyticAt_physicalEntry hr hi hp hA hX a b).comp_of_eq ha rfl

/-- Exact reconstruction on the physical ray. The as yet independent inputs
are a real-part kernel with a positive gap and a representative of the forcing. -/
theorem physical_reconstruction (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B)
    (hA : HasGap (1 + X) δ) (hs : IsSelfAdjoint X)
    (hX : HasHankelKernel X (realMoment ρ B 0))
    (hW : ⇑W =ᵐ[μ] realMoment ρ B 1) :
    Summable (fun n => nu B ^ (2 * n) * ‖evalSector (physicalEntry hr hi B) n‖) ∧
      compressed (1 + X) W (realMoment ρ B 2 0) = -2 * Complex.I * (nu B : ℂ) +
        ∑' n, (nu B : ℂ) ^ (2 * n) * evalSector (physicalEntry hr hi B) n := by
  rw [physicalEntry_eq hr hi hB]
  refine ray_reconstruction hB hr hi (physical_mem hr hi hB) hA hs hX
    (physicalKernel_jump hr hi hB) ?_ ?_ ?_
  · filter_upwards [ae_pos, hW] with t ht hw
    rw [physicalSource_eq, hw]
    exact gammaMomentIntegral_source hr hi hB ht.le
  · filter_upwards [hW] with t hw
    rw [hw, realMoment, Complex.conj_ofReal]
  · rw [physicalDirect_eq, realMoment, add_zero]
    exact gammaMomentIntegral_scalar hr hi hB

/-!
## Independence of the upper ray at every pair of labels

The common real data are the Hankel operator, forcing vector and direct
scalar. This comparison takes place before summing a single path.
-/

/-- Match the real-part moments to objects that do not depend on the ray. -/
structure Represents (ρ : ℂ) (B : ℝ) (X : Continuum →L[ℂ] Continuum)
    (W : Continuum) (J : ℂ) : Prop where
  kernel : HasHankelKernel X (realMoment ρ B 0)
  forcing : ⇑W =ᵐ[μ] realMoment ρ B 1
  direct : J = realMoment ρ B 2 0

/-- Dual boundary value in terms of the real forcing. -/
def commonTest (B : ℝ) (W : Continuum) : Continuum →L[ℂ] ℂ :=
  innerSL ℂ W - Complex.I • (innerSL ℂ (poleVector B) ∘L (synthesis B).adjoint)

/-- Entry written entirely in terms of real-part data and the discrete modes. -/
def commonEntry (B : ℝ) (X : Continuum →L[ℂ] Continuum)
    (W : Continuum) (J : ℂ) : ℕ → ℕ → ℂ :=
  hankelEntry (Ring.inverse (dissipative (1 + X) (synthesis B))) mode
    (W - Complex.I • synthesis B (poleVector B)) (commonTest B W)
    (J - Complex.I * scalarCorrection B + Complex.I * (nu B : ℂ))

variable {J ξ : ℂ}

theorem Represents.real (h : Represents ρ B X W J) :
    ∀ᵐ t ∂μ, conj (W t) = W t := by
  filter_upwards [h.forcing] with t ht
  rw [ht, realMoment, Complex.conj_ofReal]

theorem Represents.source (h : Represents ρ B X W J)
    (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B) :
    W = weightedLaplace hr (physical_mem hr hi hB) (raySource hi 0) +
      Complex.I • synthesis B (poleVector B) := by
  apply source_identity hB
  filter_upwards [ae_pos, h.forcing, weightedLaplace_source hr hi (physical_mem hr hi hB) 0]
    with t ht hw he
  rw [he, physicalSource_eq, hw]
  exact gammaMomentIntegral_source hr hi hB ht.le

theorem Represents.test (h : Represents ρ B X W J)
    (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B) :
    rayTest hi (physical_mem hr hi hB) 0 ∘L tiltedLaplace hr = commonTest B W := by
  apply ContinuousLinearMap.ext
  intro x
  change rayTest hi (physical_mem hr hi hB) 0 (tiltedLaplace hr x) =
    ⟪W, x⟫_ℂ - Complex.I * ⟪poleVector B, (synthesis B).adjoint x⟫_ℂ
  rw [rayTest_laplace, output_identity hB (h.source hr hi hB) h.real x, add_sub_cancel_right]

theorem Represents.scalar (h : Represents ρ B X W J)
    (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B) :
    rayTest hi (physical_mem hr hi hB) 0 (raySource hi 0) =
      J - Complex.I * scalarCorrection B + Complex.I * (nu B : ℂ) := by
  rw [rayTest_source, physicalDirect_eq, h.direct, realMoment, add_zero,
    gammaMomentIntegral_scalar hr hi hB]
  ring

theorem Represents.entry (h : Represents ρ B X W J)
    (hr : 0 < ρ.re) (hi : 0 < ρ.im) (hB : 0 < B) (hA : HasGap (1 + X) δ) :
    physicalEntry hr hi B = commonEntry B X W J := by
  let hw := physical_mem hr hi hB
  have hD : 1 + weightedLaplace hr hw ∘L tiltedLaplace hr =
      dissipative (1 + X) (synthesis B) :=
    kernel_identity hB h.kernel (weightedLaplace_kernel hr hw)
      (real_kernel_mem hB hr hw (physicalKernel_jump hr hi hB))
      (physicalKernel_jump hr hi hB)
  have hu : IsUnit (1 + weightedLaplace hr hw ∘L tiltedLaplace hr) := by
    rw [hD]
    exact (hA.damped (synthesis B)).isUnit
  have hg : weightedLaplace hr hw (raySource hi 0) =
      W - Complex.I • synthesis B (poleVector B) := by
    rw [h.source hr hi hB, add_sub_cancel_right]
  rw [physicalEntry_eq hr hi hB, rayEntry_eq, contourEntry_eq_hankelEntry _ _ hu,
    hD, hg, h.test hr hi hB, h.scalar hr hi hB]
  rfl

/-- Independence holds for the array itself, including the two mixed
orientations and every even-even pair. -/
theorem physicalEntry_eq_of_represents (hρ : Represents ρ B X W J)
    (hξ : Represents ξ B X W J) (hr : 0 < ρ.re) (hi : 0 < ρ.im)
    (hr' : 0 < ξ.re) (hi' : 0 < ξ.im) (hB : 0 < B) (hA : HasGap (1 + X) δ) :
    physicalEntry hr hi B = physicalEntry hr' hi' B :=
  (hρ.entry hr hi hB hA).trans (hξ.entry hr' hi' hB hA).symm

def fixedEntry (B : ℝ) : ℕ → ℕ → ℂ :=
  physicalEntry (ρ := 1 + Complex.I) (by simp) (by simp) B

theorem fixedEntry_eq (h : Represents (1 + Complex.I) B X W J)
    (hρ : Represents ρ B X W J) (hr : 0 < ρ.re) (hi : 0 < ρ.im)
    (hB : 0 < B) (hA : HasGap (1 + X) δ) :
    fixedEntry B = physicalEntry hr hi B :=
  physicalEntry_eq_of_represents h hρ (by simp) (by simp) hr hi hB hA

theorem analyticAt_fixedEntry
    (h : ∀ B : ℝ, 0 < B → ∃ (X : Continuum →L[ℂ] Continuum) (δ : ℝ),
      HasGap (1 + X) δ ∧ HasHankelKernel X (realMoment (1 + Complex.I) B 0))
    {v : ℝ} (hv : v ∈ physicalInterval) (a b : ℕ) :
    AnalyticAt ℝ (fun x : ℝ => fixedEntry (x⁻¹ / 2 - Real.log 2) a b) v :=
  analyticAt_physicalEntry_coupling (ρ := 1 + Complex.I) (by simp) (by simp) h hv a b

theorem fixed_reconstruction (h : Represents (1 + Complex.I) B X W J)
    (hB : 0 < B) (hA : HasGap (1 + X) δ) (hs : IsSelfAdjoint X) :
    Summable (fun n => nu B ^ (2 * n) * ‖evalSector (fixedEntry B) n‖) ∧
      compressed (1 + X) W J = -2 * Complex.I * (nu B : ℂ) +
        ∑' n, (nu B : ℂ) ^ (2 * n) * evalSector (fixedEntry B) n := by
  rw [h.direct]
  exact physical_reconstruction (ρ := 1 + Complex.I) (by simp) (by simp) hB hA hs
    h.kernel h.forcing

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
