module

public import Mathlib.Analysis.Calculus.DSlope
public import O4.Bethe.Convolution
public import O4.Bethe.Decay
public import O4.Bethe.Symmetry
public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exterior source and its Hardy projection criteria
-/

@[expose] public section

/-!
## Kernel and convolution derivatives

Both K and x²K have bounded first derivative, from two cosine integrals.
That suffices to differentiate the full-line convolution and integrate the
derivative in absolute value, including on either exterior ray.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Set Filter
open scoped Real Topology

noncomputable section

private def cosine (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in Ioi 0, f t * Real.cos (t * x)

private def cosineSlope (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in Ioi 0, -(t * f t) * Real.sin (t * x)

private theorem cosineSlope_le (f : ℝ → ℝ) (x t : ℝ) :
    ‖-(t * f t) * Real.sin (t * x)‖ ≤ ‖t * f t‖ := by
  rw [norm_mul, norm_neg]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)

private theorem cosine_hasDerivAt {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (h₁ : IntegrableOn (fun t => t * f t) (Ioi 0)) (x : ℝ) :
    HasDerivAt (cosine f) (cosineSlope f x) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t : ℝ => f t * Real.cos (t * x))
    (F' := fun x t : ℝ => -(t * f t) * Real.sin (t * x))
    (bound := fun t => ‖t * f t‖) (μ := volume.restrict (Ioi (0 : ℝ)))
    (univ_mem : univ ∈ 𝓝 x) (.of_forall fun y => hf.aestronglyMeasurable.mul (by fun_prop))
    (hf.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t => Real.abs_cos_le_one _))
    (h₁.aestronglyMeasurable.neg.mul (by fun_prop))
    (.of_forall fun t y _ => cosineSlope_le f y t) h₁.norm
    (.of_forall fun t y _ => ?_)).2
  convert! (((hasDerivAt_id' y).const_mul t).cos.const_mul (f t)) using 1
  ring

private theorem continuous_cosineSlope {f : ℝ → ℝ}
    (h₁ : IntegrableOn (fun t => t * f t) (Ioi 0)) : Continuous (cosineSlope f) :=
  continuous_of_dominated (F := fun x t : ℝ => -(t * f t) * Real.sin (t * x))
    (fun _ => h₁.aestronglyMeasurable.neg.mul (by fun_prop))
    (fun x => .of_forall (cosineSlope_le f x)) h₁.norm (.of_forall fun t => by fun_prop)

private theorem bounded_cosineSlope {f : ℝ → ℝ}
    (h₁ : IntegrableOn (fun t => t * f t) (Ioi 0)) :
    ∃ C : ℝ, ∀ x, |cosineSlope f x / π| ≤ C := by
  refine ⟨(∫ t in Ioi 0, ‖t * f t‖) / π, fun x => ?_⟩
  rw [abs_div, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right
    (norm_integral_le_of_norm_le h₁.norm (.of_forall (cosineSlope_le f x))) Real.pi_pos.le

theorem kernel_deriv_regularity :
    Differentiable ℝ betheKernel ∧ Continuous (deriv betheKernel) ∧
    ∃ C : ℝ, ∀ x, |deriv betheKernel x| * (1 + x ^ 2) ≤ C := by
  obtain ⟨f, g, hf, hg, h₁, h₂, hfK, hgK⟩ := kernel_cosine_representation
  have hk (x : ℝ) : HasDerivAt betheKernel (cosineSlope f x / π) x := by
    rw [show betheKernel = fun y => cosine f y / π from funext hfK]
    exact (cosine_hasDerivAt hf h₁ x).div_const _
  have hk' : deriv betheKernel = fun x => cosineSlope f x / π := funext fun x => (hk x).deriv
  refine ⟨fun x => (hk x).differentiableAt, ?_, ?_⟩
  · rw [hk']
    exact (continuous_cosineSlope h₁).div_const _
  obtain ⟨A, hA⟩ := bounded_cosineSlope h₁
  obtain ⟨D, hD⟩ := bounded_cosineSlope h₂
  let L := ∫ ξ, ‖symbol ξ‖
  refine ⟨A + (D + (L + 1)), fun x => ?_⟩
  have hx : HasDerivAt (fun y => y ^ 2 * betheKernel y)
      (2 * x * betheKernel x + x ^ 2 * (cosineSlope f x / π)) x := by
    simpa using! ((hasDerivAt_id' x).pow 2).mul (hk x)
  have hx' : HasDerivAt (fun y => y ^ 2 * betheKernel y) (-(cosineSlope g x / π)) x := by
    rw [show (fun y => y ^ 2 * betheKernel y) = fun y => (π / 2 - cosine g y) / π from
      funext hgK]
    simpa [neg_div] using! ((cosine_hasDerivAt hg h₂ x).const_sub (π / 2)).div_const π
  have eq := hx.unique hx'
  have ht : |2 * x * betheKernel x| ≤ L + 1 := by
    obtain ⟨h0, h2⟩ := kernel_bounds x
    rw [abs_mul, abs_of_nonneg h0]
    calc
      _ ≤ (1 + x ^ 2) * betheKernel x :=
        mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith [sq_nonneg (x + 1)],
          by nlinarith [sq_nonneg (x - 1)]⟩) h0
      _ ≤ _ := by nlinarith [show betheKernel x ≤ L from
        (le_abs_self _).trans (kernel_abs_le x)]
  rw [hk', mul_add, mul_one, mul_comm _ (x ^ 2), ← abs_of_nonneg (sq_nonneg x),
    ← abs_mul]
  apply add_le_add (hA x)
  rw [show x ^ 2 * (cosineSlope f x / π) = -(cosineSlope g x / π) - 2 * x * betheKernel x by
    linarith]
  exact (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact hD x) ht)

theorem integrable_kernel_deriv : Integrable (deriv betheKernel) := by
  obtain ⟨_, hc, C, hC⟩ := kernel_deriv_regularity
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact hC x

variable {B : ℝ}

private def convolutionSlope (χ : RapiditySpace B) (x : ℝ) :=
  ∫ y in Icc (-B) B, deriv betheKernel (x - y) * χ y

theorem convolution_deriv_regularity (χ : RapiditySpace B) :
    Differentiable ℝ (convolution χ) ∧ Continuous (deriv (convolution χ)) ∧
      Integrable (deriv (convolution χ)) := by
  obtain ⟨hk, hc, C, hC⟩ := kernel_deriv_regularity
  have hχ := integrable_rapidity χ
  have h₀ (x y : ℝ) : ‖deriv betheKernel (x - y) * χ y‖ ≤ C * ‖χ y‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
      (hC (x - y))
  have h₁ (x : ℝ) : AEStronglyMeasurable (fun y => deriv betheKernel (x - y) * χ y)
      (volume.restrict (Icc (-B) B)) :=
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hχ.aestronglyMeasurable
  have hd (x : ℝ) : HasDerivAt (convolution χ) (convolutionSlope χ x) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x y => betheKernel (x - y) * χ y)
      (F' := fun x y => deriv betheKernel (x - y) * χ y)
      (bound := fun y => C * ‖χ y‖) (μ := volume.restrict (Icc (-B) B))
      (univ_mem : univ ∈ 𝓝 x)
      (.of_forall fun u => (integrable_convolution_integrand χ u).aestronglyMeasurable)
      (integrable_convolution_integrand χ x) (h₁ x)
      (.of_forall fun y z _ => h₀ z y) (hχ.norm.const_mul C)
      (.of_forall fun y z _ => ?_)).2
    simpa using! (((hk (z - y)).hasDerivAt.comp z ((hasDerivAt_id' z).sub_const y)).mul_const (χ y))
  have heq : deriv (convolution χ) = convolutionSlope χ := funext fun x => (hd x).deriv
  rw [heq]
  refine ⟨fun x => (hd x).differentiableAt, ?_, ?_⟩
  · exact continuous_of_dominated (F := fun x y => deriv betheKernel (x - y) * χ y) h₁
      (fun x => .of_forall (h₀ x)) (hχ.norm.const_mul C) (.of_forall fun y =>
        (hc.comp (continuous_id.sub continuous_const)).mul continuous_const)
  · have h := (hχ.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      integrable_kernel_deriv).integral_prod_left
    exact h.congr (.of_forall fun x => integral_congr_ae
      (.of_forall fun y => mul_comm (χ y) (deriv betheKernel (x - y))))

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## The exact exterior source and its zero-frequency cancellation

Here `source` is the first half of BBV's modified source for α = 1, and
`exterior` is their right-hand exterior correction. The mass of this correction
is fixed by the full-line Bethe equation. In particular it cannot be chosen
to fit a trans-series.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory FourierTransform Set

noncomputable section

variable {B : ℝ}

/-- The compactly supported physical density, using its continuous interior values. -/
def density (χ : RapiditySpace B) : ℝ → ℝ := (Icc (-B) B).indicator (profile χ)

/-- The decaying left piece of the modified right-hand side. -/
def source (B : ℝ) : ℝ → ℝ := (Iic B).indicator (fun x => Real.exp x / 2)

/-- BBV's right exterior source, supported on x > B. -/
def exterior (χ : RapiditySpace B) : ℝ → ℝ :=
  (Ioi B).indicator fun x => -convolution χ x - Real.exp (-x) / 2

theorem integrable_density (χ : RapiditySpace B) : Integrable (density χ) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (continuous_profile χ).integrableOn_Icc

theorem integrable_source (B : ℝ) : Integrable (source B) :=
  (integrable_indicator_iff measurableSet_Iic).mpr ((integrableOn_exp_Iic B).div_const 2)

theorem integral_source (B : ℝ) : (∫ x, source B x) = Real.exp B / 2 := by
  unfold source
  rw [integral_indicator measurableSet_Iic, integral_div, integral_exp_Iic]

private theorem convolution_as_integral (χ : RapiditySpace B) :
    convolution χ = MeasureTheory.convolution (⇑χ) betheKernel
      (ContinuousLinearMap.mul ℝ ℝ) (volume.restrict (Icc (-B) B)) := by
  funext x
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact mul_comm (betheKernel (x - y)) (χ y)

theorem integrable_convolution (χ : RapiditySpace B) : Integrable (convolution χ) := by
  rw [convolution_as_integral]
  exact ((integrable_rapidity χ).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    integrable_kernel).integral_prod_left

theorem integral_convolution_eq (χ : RapiditySpace B) :
    (∫ x, convolution χ x) = ∫ x in Icc (-B) B, χ x := by
  rw [convolution_as_integral, MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_rapidity χ) integrable_kernel, integral_kernel]
  exact mul_one _

theorem fourier_convolution (χ : RapiditySpace B) :
    𝓕 (fun x => (convolution χ x : ℂ)) = filtered χ := by
  have heq : 𝓕⁻ (filtered χ) = fun x => (convolution χ x : ℂ) := funext (fourierInv_filtered χ)
  have hc : Continuous (filtered χ) :=
    continuous_symbol.mul (continuous_fourier (integrable_extend χ))
  rw [← heq]
  have hi : Integrable (𝓕⁻ (filtered χ)) := by
    rw [heq]
    exact (integrable_convolution χ).ofReal
  apply hc.fourier_fourierInv_eq (integrable_filtered χ)
  rw [show 𝓕 (filtered χ) = fun x => 𝓕⁻ (filtered χ) (-x) by
    funext x
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]]
  exact hi.comp_neg

theorem integrable_exterior (χ : RapiditySpace B) : Integrable (exterior χ) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrable_convolution χ).neg.integrableOn.sub ((integrableOn_exp_neg_Ioi B).div_const 2))

theorem integral_density {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    (∫ x, density χ x) = ∫ x in Icc (-B) B, χ x := by
  unfold density
  rw [integral_indicator measurableSet_Icc]
  exact integral_congr_ae (ae_eq_profile hχ).symm

theorem density_ae_extend {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    (fun x => (density χ x : ℂ)) =ᵐ[volume] extend χ := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (ae_eq_profile hχ)
  filter_upwards [h] with x hx
  by_cases ht : x ∈ Icc (-B) B
  · simp [density, extend, ht, hx ht]
  · simp [density, extend, ht]

/-- The whole-line equation before Fourier transformation, including both tails. -/
theorem full_equation (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ)
    (x : ℝ) :
    density χ x - convolution χ x =
      (source B x + exterior χ x) + (source B (-x) + exterior χ (-x)) := by
  rcases lt_or_ge x (-B) with hx | hx
  · have hx' : x ≤ B := by linarith
    have hn : B < -x := by linarith
    simp [density, source, exterior, hx.not_ge, hx', hx'.not_gt, hn, hn.not_ge,
      even_convolution hB hχ x]
  · rcases le_or_gt x B with hx' | hx'
    · have hn : -x ≤ B := by linarith
      simp [density, source, exterior, hx, hx', hx'.not_gt, hn, hn.not_gt, profile, Real.cosh_eq]
      ring
    · have hn : -x ≤ B := by linarith
      simp [density, source, exterior, hx'.not_ge, hx', hn, hn.not_gt]

/-- The mass of the right exterior source is fixed even though the Wiener–Hopf
symbol vanishes at zero. -/
theorem integral_exterior (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    (∫ x, exterior χ x) = -Real.exp B / 2 := by
  let f := fun x => source B x + exterior χ x
  have hf : Integrable f := (integrable_source B).add (integrable_exterior χ)
  have h : (∫ x, density χ x - convolution χ x) = ∫ x, f x + f (-x) :=
    integral_congr_ae (.of_forall (full_equation hB hχ))
  rw [integral_sub (integrable_density χ) (integrable_convolution χ), integral_density hχ,
    integral_convolution_eq, integral_add hf hf.comp_neg, integral_neg_eq_self f volume] at h
  unfold f at h
  rw [integral_add (integrable_source B) (integrable_exterior χ), integral_source] at h
  linarith

/-- The precise cancellation in the square bracket of the physical X-transform at
frequency zero, before multiplication by the singular factor G₊. -/
theorem zero_frequency (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    2 * (Real.exp (-B) : ℂ) * 𝓕⁻ (fun x => (exterior χ x : ℂ)) 0 + 1 = 0 := by
  have h : 𝓕⁻ (fun x => (exterior χ x : ℂ)) 0 = ((-Real.exp B / 2 : ℝ) : ℂ) := by
    simp [Real.fourierInv_eq', integral_complex_ofReal, integral_exterior hB hχ]
  rw [h, Real.exp_neg]
  push_cast
  have hn : (Real.exp B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## BBV's real-frequency Fourier equation

The Fourier sign is positive and frequency is angular. The equation holds also
at zero. No division by the vanishing Bethe symbol occurs in this module.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory FourierTransform Set
open scoped Real

noncomputable section

variable {B : ℝ}

/-- BBV's Fourier transform of an integrable real function. -/
def angular (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * x) * (f x : ℂ)

theorem angular_integrable {f : ℝ → ℝ} (hf : Integrable f) (ω : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (Complex.I * (ω : ℂ) * x) * (f x : ℂ)) := by
  refine hf.ofReal.bdd_mul (c := 1) (by fun_prop) (.of_forall fun x => ?_)
  simp [Complex.norm_exp]

theorem angular_fourier (f : ℝ → ℝ) (ω : ℝ) :
    angular f ω = 𝓕 (fun t => (f t : ℂ)) (-(ω / (2 * π))) := by
  rw [angular, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only [smul_eq_mul]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  congr 2
  push_cast
  field_simp

theorem angular_fourierInv (f : ℝ → ℝ) (ω : ℝ) :
    angular f ω = 𝓕⁻ (fun t => (f t : ℂ)) (ω / (2 * π)) := by
  rw [Real.fourierInv_eq_fourier_neg, angular_fourier]

theorem angular_zero (f : ℝ → ℝ) : angular f 0 = ((∫ x, f x) : ℂ) := by
  simp [angular, integral_complex_ofReal]

theorem angular_reflect (f : ℝ → ℝ) (ω : ℝ) : angular (fun x => f (-x)) ω = angular f (-ω) := by
  unfold angular
  rw [← integral_neg_eq_self (fun x : ℝ =>
    Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * x) * (f x : ℂ)) volume]
  simp

theorem angular_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    angular (fun x => f x + g x) ω = angular f ω + angular g ω := by
  simp only [angular, Complex.ofReal_add, mul_add]
  exact integral_add (angular_integrable hf ω) (angular_integrable hg ω)

theorem angular_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    angular (fun x => f x - g x) ω = angular f ω - angular g ω := by
  simp only [angular, Complex.ofReal_sub, mul_sub]
  exact integral_sub (angular_integrable hf ω) (angular_integrable hg ω)

theorem angular_convolution {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) (ω : ℝ) :
    angular (convolution χ) ω =
      ((2 / (1 + Real.exp (π * |ω|)) : ℝ) : ℂ) * angular (density χ) ω := by
  rw [angular_fourier, fourier_convolution, filtered, angular_fourier,
    Real.fourier_congr_ae (density_ae_extend hχ), symbol_neg, symbol, weight,
    mul_div_cancel₀ _ Real.two_pi_pos.ne']

theorem angular_source (B ω : ℝ) :
    angular (source B) ω = Complex.exp ((1 + Complex.I * (ω : ℂ)) * B) /
      (1 + Complex.I * (ω : ℂ)) / 2 := by
  rw [angular, ← integral_exp_mul_complex_Iic (a := 1 + Complex.I * (ω : ℂ)) (by simp),
    ← integral_div, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [source]
  by_cases hx : x ∈ Iic B
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_exp, ← mul_div_assoc,
      ← Complex.exp_add, add_mul, one_mul, add_comm]
  · simp [hx]

/-- The bracket multiplying the upper factor in BBV's `X₁(ω)`. -/
def bracket (χ : RapiditySpace B) (ω : ℝ) : ℂ :=
  2 * Complex.exp (-((1 + Complex.I * (ω : ℂ)) * B)) * angular (exterior χ) ω +
    1 / (1 + Complex.I * (ω : ℂ))

theorem bracket_zero (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    bracket χ 0 = 0 := by
  simpa [bracket, angular_fourierInv, Complex.ofReal_exp] using zero_frequency hB hχ

theorem angular_source_add_exterior (χ : RapiditySpace B) (ω : ℝ) :
    angular (fun x => source B x + exterior χ x) ω =
      Complex.exp ((1 + Complex.I * (ω : ℂ)) * B) / 2 * bracket χ ω := by
  rw [angular_add (integrable_source B) (integrable_exterior χ), angular_source, bracket,
    Complex.exp_neg]
  have hn : Complex.exp ((1 + Complex.I * (ω : ℂ)) * B) ≠ 0 := Complex.exp_ne_zero _
  have hd : 1 + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
  field_simp
  ring

/-- Exact whole-line Fourier equation in BBV's convention. -/
theorem angular_equation (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ)
    (ω : ℝ) :
    ((1 - 2 / (1 + Real.exp (π * |ω|)) : ℝ) : ℂ) * angular (density χ) ω =
      Complex.exp ((1 + Complex.I * (ω : ℂ)) * B) / 2 * bracket χ ω +
      Complex.exp ((1 + Complex.I * ((-ω : ℝ) : ℂ)) * B) / 2 * bracket χ (-ω) := by
  let f := fun x => source B x + exterior χ x
  have hf : Integrable f := (integrable_source B).add (integrable_exterior χ)
  have h := congrArg (fun g => angular g ω) (show
    (fun x => density χ x - convolution χ x) = (fun x => f x + f (-x)) from
      funext (full_equation hB hχ))
  rw [angular_sub (integrable_density χ) (integrable_convolution χ), angular_convolution hχ,
    angular_add hf hf.comp_neg, angular_reflect] at h
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
    ← angular_source_add_exterior, ← angular_source_add_exterior]
  exact h

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## Both Cauchy projections with the physical normalization

We use the half-plane Cauchy formula from PaperLib. Multiplication by
`(κ-s)/(κ+s)` turns the complementary projection into a reproducing
formula with value zero. This avoids a separate contour at infinity.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Complex Set

noncomputable section

/-- Absolute integrability and the value of the boundary integral with dω/(2π). -/
structure HasBoundaryIntegral (f : ℝ → ℂ) (z : ℂ) : Prop where
  integrable : Integrable f
  integral : (∫ ω, f ω) = (2 * (Real.pi : ℂ)) * z

namespace HasBoundaryIntegral

variable {f g : ℝ → ℂ} {z w : ℂ}

theorem value (h : HasBoundaryIntegral f z) :
    (∫ ω, f ω) / (2 * (Real.pi : ℂ)) = z := by
  rw [h.integral, mul_div_cancel_left₀ _ (show 2 * (Real.pi : ℂ) ≠ 0 from
    by exact_mod_cast Real.two_pi_pos.ne')]

theorem congr (h : HasBoundaryIntegral f z) (heq : f =ᵐ[volume] g) :
    HasBoundaryIntegral g z :=
  ⟨h.integrable.congr heq, (integral_congr_ae heq.symm).trans h.integral⟩

theorem add (hf : HasBoundaryIntegral f z) (hg : HasBoundaryIntegral g w) :
    HasBoundaryIntegral (fun ω => f ω + g ω) (z + w) :=
  ⟨hf.integrable.add hg.integrable, by
    rw [integral_add hf.integrable hg.integrable, hf.integral, hg.integral, mul_add]⟩

theorem sub (hf : HasBoundaryIntegral f z) (hg : HasBoundaryIntegral g w) :
    HasBoundaryIntegral (fun ω => f ω - g ω) (z - w) :=
  ⟨hf.integrable.sub hg.integrable, by
    rw [integral_sub hf.integrable hg.integrable, hf.integral, hg.integral, mul_sub]⟩

theorem reflect (h : HasBoundaryIntegral f z) : HasBoundaryIntegral (fun ω => f (-ω)) z :=
  ⟨h.integrable.comp_neg, (integral_neg_eq_self f volume).trans h.integral⟩

end HasBoundaryIntegral

/-- A closed right-half-plane representative with inverse-linear decay. -/
structure RightHalfPlaneDecay (F : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn F closedRightHalfPlane
  differentiableOn : DifferentiableOn ℂ F openRightHalfPlane
  decay : ∃ C : ℝ, ∀ s ∈ closedRightHalfPlane, ‖F s‖ ≤ C / (1 + ‖s‖)

namespace RightHalfPlaneDecay

variable {F G : ℂ → ℂ} {κ : ℂ}

theorem of_large (hc : ContinuousOn F closedRightHalfPlane)
    (hd : DifferentiableOn ℂ F openRightHalfPlane) {M R : ℝ}
    (h : ∀ s ∈ closedRightHalfPlane, R ≤ ‖s‖ → ‖F s‖ * (1 + ‖s‖) ≤ M) :
    RightHalfPlaneDecay F := by
  have hk := (isCompact_closedBall (0 : ℂ) R).inter_right isClosed_closedRightHalfPlane
  have hcont : ContinuousOn (fun s => ‖F s‖ * (1 + ‖s‖))
      (Metric.closedBall (0 : ℂ) R ∩ closedRightHalfPlane) :=
    (hc.norm.mul (continuous_const.add continuous_norm).continuousOn).mono inter_subset_right
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hcont
  refine ⟨hc, hd, max C M, fun s hs => (le_div_iff₀ (by positivity)).mpr ?_⟩
  rcases le_total ‖s‖ R with hr | hr
  · have hs' := hC s ⟨by simpa [Metric.mem_closedBall] using hr, hs⟩
    rw [Real.norm_of_nonneg (by positivity)] at hs'
    exact hs'.trans (le_max_left _ _)
  · exact (h s hs hr).trans (le_max_right _ _)

theorem mul_left (hF : RightHalfPlaneDecay F)
    (hc : ContinuousOn G closedRightHalfPlane)
    (hd : DifferentiableOn ℂ G openRightHalfPlane)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ s ∈ closedRightHalfPlane, ‖G s‖ ≤ M) :
    RightHalfPlaneDecay (fun s => G s * F s) := by
  obtain ⟨C, hC⟩ := hF.decay
  refine ⟨hc.mul hF.continuousOn, hd.mul hF.differentiableOn, M * C, fun s hs => ?_⟩
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul (hb s hs) (hC s hs) (norm_nonneg _) hM

theorem hardy (hF : RightHalfPlaneDecay F) : IsInHalfPlaneHardy F :=
  isInHalfPlaneHardy_of_norm_le_div hF.continuousOn hF.differentiableOn hF.decay

theorem cauchy (hF : RightHalfPlaneDecay F) (hκ : 0 < κ.re) :
    HasBoundaryIntegral (fun ω : ℝ => F (I * ω) / (κ - I * ω)) (F κ) := by
  have hκ' := mem_openRightHalfPlane_iff.mpr hκ
  have hi := integrable_imagAxisMeasure_iff.mp
    (integrable_inv_sub_smul_imagAxisMeasure hF.hardy hκ')
  have hv := integral_inv_sub_smul_imagAxisMeasure hF.hardy hκ'
  rw [integral_imagAxisMeasure_eq, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hv
  have hp : 2 * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hv' := (inv_mul_eq_iff_eq_mul₀ hp).mp hv
  refine ⟨?_, ?_⟩
  · simpa only [div_eq_inv_mul, smul_eq_mul] using hi
  · simpa only [div_eq_inv_mul, smul_eq_mul] using hv'

private theorem right_den_ne (hκ : 0 < κ.re) {s : ℂ} (hs : s ∈ closedRightHalfPlane) :
    κ + s ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [add_re, zero_re] at hr
  linarith [mem_closedRightHalfPlane_iff.mp hs]

theorem complementary (hF : RightHalfPlaneDecay F) (hκ : 0 < κ.re) :
    HasBoundaryIntegral (fun ω : ℝ => F (I * ω) / (κ + I * ω)) 0 := by
  let G := fun s : ℂ => (κ - s) / (κ + s)
  have hc : ContinuousOn G closedRightHalfPlane :=
    (continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.add continuous_id).continuousOn (fun _ hs => right_den_ne hκ hs)
  have hd : DifferentiableOn ℂ G openRightHalfPlane :=
    (differentiable_const _ |>.sub differentiable_id).differentiableOn.div
      (differentiable_const _ |>.add differentiable_id).differentiableOn
      (fun _ hs => right_den_ne hκ (openRightHalfPlane_subset_closedRightHalfPlane hs))
  have hb : ∀ s ∈ closedRightHalfPlane, ‖G s‖ ≤ ‖2 * κ‖ / κ.re + 1 := by
    intro s hs
    have hle : κ.re ≤ ‖κ + s‖ :=
      (show κ.re ≤ (κ + s).re by
        rw [add_re]
        exact le_add_of_nonneg_right (mem_closedRightHalfPlane_iff.mp hs)).trans (re_le_norm _)
    have hne := right_den_ne hκ hs
    rw [show G s = 2 * κ / (κ + s) - 1 by unfold G; field_simp; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div]
    exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hκ hle) le_rfl
  have ht := (hF.mul_left hc hd (by positivity) hb).cauchy hκ
  rw [show G κ * F κ = 0 by simp [G]] at ht
  refine ht.congr (.of_forall fun ω => ?_)
  have hn : κ - I * (ω : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    exact hκ.ne' hr
  dsimp only [G]
  field_simp

theorem pole : RightHalfPlaneDecay (fun s : ℂ => 1 / (1 + s)) := by
  have hne : ∀ s ∈ closedRightHalfPlane, 1 + s ≠ 0 :=
    fun _ hs => right_den_ne (κ := 1) (by simp) hs
  refine ⟨continuousOn_const.div (continuous_const.add continuous_id).continuousOn hne,
    (differentiableOn_const _).div
      ((differentiable_const _).add differentiable_id).differentiableOn
      (fun s hs => hne s (openRightHalfPlane_subset_closedRightHalfPlane hs)),
    3, fun s hs => ?_⟩
  have ht : 1 ≤ ‖1 + s‖ := (show 1 ≤ (1 + s).re by
    rw [add_re, one_re]
    exact le_add_of_nonneg_right (mem_closedRightHalfPlane_iff.mp hs)).trans (re_le_norm _)
  have h := norm_sub_le (1 + s) (1 : ℂ)
  rw [add_sub_cancel_left, norm_one] at h
  rw [norm_div, norm_one, div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

end RightHalfPlaneDecay

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## Simultaneous control of the physical source pole and the zero mode

The hypotheses separate an exterior Laplace transform F from a Wiener–Hopf
factor g. The expression g(s)(F(s)+1/(1-s))/g(1) has exactly the same polar
part as 1/(1-s). After subtraction, the divided difference gives the value at 1.
A fractional exterior moment with exponent 3/4 compensates the square-root
singularity at the other endpoint, s = 0.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Complex Filter Set
open scoped Topology

noncomputable section

variable {F g : ℂ → ℂ}

/-- The regular part, with the diagonal value specified by the derivative. -/
def regularPart (g F : ℂ → ℂ) (s : ℂ) : ℂ :=
  (g s * F s - dslope g 1 s) / g 1

theorem regularPart_eq (hg : g 1 ≠ 0) (F : ℂ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    regularPart g F s = g s * (F s + 1 / (1 - s)) / g 1 - 1 / (1 - s) := by
  have hne := sub_ne_zero.mpr hs
  rw [regularPart, dslope_of_ne _ hs, slope_def_field, show 1 - s = -(s - 1) by ring]
  field_simp
  ring

theorem regularPart_zero (hg : g 1 ≠ 0) (hF : F 0 = -1) : regularPart g F 0 = -1 := by
  rw [regularPart_eq hg F zero_ne_one, hF]
  simp

theorem source_bracket_near (hF : F 0 = -1) {M : ℝ} {s : ℂ}
    (h : ‖F s - F 0‖ ≤ M * ‖s‖ ^ (3 / 4 : ℝ)) (hs : ‖s‖ ≤ 1 / 2) :
    ‖F s + 1 / (1 - s)‖ ≤ (M + 2) * ‖s‖ ^ (3 / 4 : ℝ) := by
  have hden : 1 / 2 ≤ ‖1 - s‖ := by
    have hh := norm_sub_norm_le 1 s
    rw [norm_one] at hh
    linarith
  have hn : 1 - s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hid : F s + 1 / (1 - s) = F s - F 0 + s / (1 - s) := by
    rw [hF]
    field_simp
    ring
  rw [hid, add_mul]
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  rw [norm_div]
  calc
    _ ≤ ‖s‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
    _ = 2 * ‖s‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one
      (norm_nonneg _) (by linarith) (by norm_num)) zero_le_two

/-- A bound uniform over every angle in the closed half-plane near the origin. -/
theorem factored_bracket_near (hF : F 0 = -1) {M C : ℝ} (hC : 0 ≤ C)
    {s : ℂ} (h : ‖F s - F 0‖ ≤ M * ‖s‖ ^ (3 / 4 : ℝ))
    (hg : ‖g s‖ ≤ C * (1 + ‖s‖ ^ (-(1 : ℝ) / 2))) (hs : ‖s‖ ≤ 1 / 2) :
    ‖g s * (F s + 1 / (1 - s))‖ ≤
      C * (M + 2) * (‖s‖ ^ (3 / 4 : ℝ) + ‖s‖ ^ (1 / 4 : ℝ)) := by
  have hr : ‖s‖ ^ (-(1 : ℝ) / 2) * ‖s‖ ^ (3 / 4 : ℝ) = ‖s‖ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : -(1 : ℝ) / 2 + 3 / 4 ≠ 0)]
    norm_num
  rw [norm_mul]
  refine (mul_le_mul hg (source_bracket_near hF h hs) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← hr]
  ring

private theorem regularPart_continuous_zero
    (hg1 : g 1 ≠ 0) (hF : F 0 = -1) {M C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ s ∈ closedRightHalfPlane, ‖F s - F 0‖ ≤ M * ‖s‖ ^ (3 / 4 : ℝ))
    (hc : ∀ s ∈ closedRightHalfPlane, ‖g s‖ ≤ C * (1 + ‖s‖ ^ (-(1 : ℝ) / 2))) :
    ContinuousWithinAt (regularPart g F) closedRightHalfPlane 0 := by
  have ht : Tendsto (fun s : ℂ => g s * (F s + 1 / (1 - s))) (𝓝[closedRightHalfPlane] 0)
      (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℂ => C * (M + 2) *
      (‖s‖ ^ (3 / 4 : ℝ) + ‖s‖ ^ (1 / 4 : ℝ))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with s hs hsmall
      exact factored_bracket_near hF hC (hm s hs) (hc s hs)
        (by simpa using (Metric.mem_ball.mp hsmall).le)
    · have hfun : Continuous (fun s : ℂ => C * (M + 2) *
          (‖s‖ ^ (3 / 4 : ℝ) + ‖s‖ ^ (1 / 4 : ℝ))) :=
        continuous_const.mul ((continuous_norm.rpow_const fun _ => Or.inr (by norm_num)).add
          (continuous_norm.rpow_const fun _ => Or.inr (by norm_num)))
      simpa [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        (hfun.continuousWithinAt (x := 0) (s := closedRightHalfPlane)).tendsto
  have hp : ContinuousAt (fun s : ℂ => 1 / (1 - s)) 0 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  rw [ContinuousWithinAt, regularPart_zero hg1 hF]
  have hv : Tendsto (fun s : ℂ => g s * (F s + 1 / (1 - s)) / g 1 - 1 / (1 - s))
      (𝓝[closedRightHalfPlane] 0) (𝓝 (-1)) := by
    simpa using (ht.div_const (g 1)).sub (hp.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[closedRightHalfPlane] (0 : ℂ) ≤ 𝓝 0))
  refine hv.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds
    (zero_ne_one : (0 : ℂ) ≠ 1))] with s hs
  exact (regularPart_eq hg1 F hs).symm

private theorem large_source_pole {s : ℂ} (hs : 2 ≤ ‖s‖) :
    ‖1 / (1 - s)‖ * (1 + ‖s‖) ≤ 3 := by
  have h := norm_sub_norm_le s 1
  rw [norm_one, norm_sub_rev] at h
  rw [norm_div, norm_one, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  linarith

theorem regularPart_decay
    (hF : RightHalfPlaneDecay F) (hF₀ : F 0 = -1)
    (hg1 : g 1 ≠ 0)
    (ha : ∀ s ∈ closedRightHalfPlane, s ≠ 0 → AnalyticAt ℂ g s)
    (hholder : ∃ M ≥ (0 : ℝ), ∀ s ∈ closedRightHalfPlane,
      ‖F s - F 0‖ ≤ M * ‖s‖ ^ (3 / 4 : ℝ))
    (hbound : ∃ C > (0 : ℝ), ∀ s ∈ closedRightHalfPlane,
      ‖g s‖ ≤ C * (1 + ‖s‖ ^ (-(1 : ℝ) / 2))) :
    RightHalfPlaneDecay (regularPart g F) := by
  obtain ⟨M, _, hm⟩ := hholder
  obtain ⟨C, hC, hc⟩ := hbound
  obtain ⟨A, hA⟩ := hF.decay
  have hcont : ContinuousOn (regularPart g F) closedRightHalfPlane := by
    intro s hs
    by_cases h0 : s = 0
    · subst s
      exact regularPart_continuous_zero hg1 hF₀ hC.le hm hc
    have hd := ha s hs h0
    exact ((hd.continuousAt.continuousWithinAt.mul (hF.continuousOn s hs)).sub
      (hd.dslope 1).continuousAt.continuousWithinAt).div continuousWithinAt_const hg1
  have hdiff : DifferentiableOn ℂ (regularPart g F) openRightHalfPlane := by
    intro s hs
    have hr := mem_openRightHalfPlane_iff.mp hs
    have hd := ha s (openRightHalfPlane_subset_closedRightHalfPlane hs)
      (by intro h; simp [h] at hr)
    exact ((hd.differentiableAt.differentiableWithinAt.mul (hF.differentiableOn s hs)).sub
      (hd.dslope 1).differentiableAt.differentiableWithinAt).div_const _
  refine RightHalfPlaneDecay.of_large hcont hdiff (R := 2)
    (M := 2 * C * (A + 3) / ‖g 1‖ + 3) ?_
  intro s hs hr
  have hne : s ≠ 1 := by intro h; simp [h] at hr
  have hg : ‖g s‖ ≤ 2 * C := (hc s hs).trans (by
    rw [mul_comm 2]
    have hrp := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith : 1 ≤ ‖s‖) (by norm_num : -(1 : ℝ) / 2 ≤ 0)
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le)
  have hsum : ‖F s + 1 / (1 - s)‖ * (1 + ‖s‖) ≤ A + 3 := by
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ 1 + ‖s‖)).trans ?_
    rw [add_mul]
    exact add_le_add ((le_div_iff₀ (by positivity)).mp (hA s hs)) (large_source_pole hr)
  rw [regularPart_eq hg1 F hne]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity : 0 ≤ 1 + ‖s‖)).trans ?_
  rw [add_mul, norm_div, norm_mul, div_mul_eq_mul_div, mul_assoc]
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul hg hsum (by positivity) (by positivity)) (norm_nonneg _)) (large_source_pole hr)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## Separation of the two boundary projections for one simple pole

The exterior transform has a pole at s = 1 with coefficient 1/(1-s).
Projection onto the opposite side at that same point gives exactly 1/2.
All formulas include absolute integrability of the tested boundary data.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Complex

noncomputable section

variable {D P : ℂ → ℂ} {V : ℝ → ℂ}

theorem projector_equation (hD : RightHalfPlaneDecay D) (hP : RightHalfPlaneDecay P)
    (hV : ∀ᵐ ω : ℝ, V ω = D (-(I * ω)) - (P (I * ω) + 1 / (1 - I * ω)))
    {κ : ℂ} (hκ : 0 < κ.re) :
    HasBoundaryIntegral (fun ω : ℝ => V ω / (κ - I * ω)) (-P κ) := by
  have h₁ := (hD.complementary hκ).reflect
  have h₂ := hP.cauchy hκ
  have h₃ := (RightHalfPlaneDecay.pole.complementary hκ).reflect
  have ht := h₁.sub (h₂.add h₃)
  rw [add_zero, zero_sub] at ht
  refine ht.congr ?_
  filter_upwards [hV] with ω hω
  simp only [hω, ofReal_neg, mul_neg, ← sub_eq_add_neg, add_div, sub_div]

theorem projector_observable (hD : RightHalfPlaneDecay D) (hP : RightHalfPlaneDecay P)
    (hV : ∀ᵐ ω : ℝ, V ω = D (-(I * ω)) - (P (I * ω) + 1 / (1 - I * ω))) :
    HasBoundaryIntegral (fun ω : ℝ => V ω / (1 + I * ω)) (D 1 - 1 / 2) := by
  have h₀ : 0 < (1 : ℂ).re := by simp
  have h₁ := (hD.cauchy h₀).reflect
  have h₂ := hP.complementary h₀
  have h₃ := (RightHalfPlaneDecay.pole.cauchy h₀).reflect
  have ht := h₁.sub (h₂.add h₃)
  rw [zero_add, one_add_one_eq_two] at ht
  refine ht.congr ?_
  filter_upwards [hV] with ω hω
  simp only [hω, ofReal_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_div, sub_div]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
