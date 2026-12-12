module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import O4.Bethe.Exterior
public import O4.Gamma.Factor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.LaplaceTransform

/-!
# Laplace transforms and the exact physical real-frequency equation
-/

@[expose] public section

/-!
## One-sided transforms up to the boundary

The same first-order integration by parts works for a compact physical input
and for an exterior correction with integrable derivative. Only a first
derivative in the position variable is used.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

def damped (f : ℝ → ℝ) (b : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (f t : ℂ) * Complex.exp (-s * ((t + b : ℝ) : ℂ))

def transform (f : ℝ → ℝ) (S : Set ℝ) (b : ℝ) (s : ℂ) : ℂ :=
  ∫ t in S, damped f b s t

variable {f g : ℝ → ℝ} {S : Set ℝ} {a b : ℝ} {s : ℂ}

theorem norm_damped_le (f : ℝ → ℝ) (hs : 0 ≤ s.re) {t : ℝ} (ht : 0 ≤ t + b) :
    ‖damped f b s t‖ ≤ ‖f t‖ := by
  rw [damped, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht))

theorem integrable_damped (hf : IntegrableOn f S) (hS : MeasurableSet S)
    (hb : ∀ t ∈ S, 0 ≤ t + b) (hs : 0 ≤ s.re) : IntegrableOn (damped f b s) S := by
  refine Integrable.mono hf ?_ ?_
  · unfold damped
    exact hf.ofReal.aestronglyMeasurable.mul (by fun_prop)
  filter_upwards [ae_restrict_mem hS] with t ht using norm_damped_le f hs (hb t ht)

theorem norm_transform_le (hf : IntegrableOn f S) (hS : MeasurableSet S)
    (hb : ∀ t ∈ S, 0 ≤ t + b) (hs : 0 ≤ s.re) :
    ‖transform f S b s‖ ≤ ∫ t in S, ‖f t‖ :=
  norm_integral_le_of_norm_le hf.norm
    (ae_restrict_of_forall_mem hS fun t ht => norm_damped_le f hs (hb t ht))

theorem continuousOn_transform (hf : IntegrableOn f S) (hS : MeasurableSet S)
    (hb : ∀ t ∈ S, 0 ≤ t + b) :
    ContinuousOn (transform f S b) {s : ℂ | 0 ≤ s.re} := by
  refine continuousOn_of_dominated (F := damped f b) (μ := volume.restrict S)
    (bound := fun t => ‖f t‖)
    (fun s hs => (integrable_damped hf hS hb hs).aestronglyMeasurable)
    (fun s hs => ae_restrict_of_forall_mem hS fun t ht => norm_damped_le f hs (hb t ht))
    hf.norm (.of_forall fun t => ?_)
  unfold damped
  fun_prop

theorem differentiableOn_transform_Ioi {M : ℝ} (hf : ∀ t ∈ Ici 0, |f t| ≤ M) :
    DifferentiableOn ℂ (transform f (Ioi 0) 0) {s : ℂ | 0 < s.re} := by
  have h := TauCeti.differentiableOn_integral_mul_cexp_neg_mul
    (f := fun t => (f t : ℂ)) (M := M) (fun t ht => by rw [Complex.norm_real]; exact hf t ht)
  unfold transform
  simpa only [damped, add_zero, integral_Ici_eq_integral_Ioi] using! h

theorem differentiable_transform_Icc (f : ℝ → ℝ) (hab : a ≤ b) (c : ℝ) :
    Differentiable ℂ (transform f (Icc a b) c) := by
  have heq : transform f (Icc a b) c =
      fun s : ℂ => (∫ t in a..b, (f t : ℂ) * Complex.exp (-s * t)) *
        Complex.exp (-s * c) := by
    funext s
    rw [transform, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab,
      ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only [damped]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  rw [heq]
  exact (TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul
    (f := fun t => (f t : ℂ))).mul (by fun_prop)

theorem damped_hasDerivAt (b : ℝ) (s : ℂ) {t : ℝ} (hd : HasDerivAt f (g t) t) :
    HasDerivAt (damped f b s) (damped g b s t - s * damped f b s t) t := by
  have h := hd.ofReal_comp.mul ((((hasDerivAt_id' t).add_const b).ofReal_comp.const_mul (-s)).cexp)
  convert! h using 1
  unfold damped
  push_cast
  ring

theorem transform_Ioi_parts (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hd : ∀ t ∈ Ici 0, HasDerivAt f (g t) t) (htop : Tendsto f atTop (𝓝 0))
    (hs : 0 ≤ s.re) :
    s * transform f (Ioi 0) 0 s = (f 0 : ℂ) + transform g (Ioi 0) 0 s := by
  have htop' : Tendsto (damped f 0 s) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => ‖f t‖)
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      exact norm_damped_le f hs (by simpa using ht)
    · simpa using htop.norm
  have h0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t + 0 := fun t ht => by simpa using (mem_Ioi.mp ht).le
  have h₁ := integrable_damped hg measurableSet_Ioi h0 hs
  have h₂ := (integrable_damped hf measurableSet_Ioi h0 hs).const_mul s
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := damped f 0 s) (f' := fun t => damped g 0 s t - s * damped f 0 s t)
    (fun t ht => damped_hasDerivAt 0 s (hd t ht)) (h₁.sub h₂) htop'
  rw [integral_sub h₁ h₂, integral_const_mul, show damped f 0 s 0 = (f 0 : ℂ) by simp [damped]] at h
  unfold transform
  linear_combination -h

theorem transform_Icc_parts (hab : a ≤ b) (c : ℝ) (s : ℂ)
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    s * transform f (Icc a b) c s =
      damped f c s a - damped f c s b + transform g (Icc a b) c s := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hc : Continuous (damped f c s) := by unfold damped; fun_prop
  have hg' : Continuous (damped g c s) := by unfold damped; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := damped f c s) (f' := fun t => damped g c s t - s * damped f c s t)
    (fun t _ => damped_hasDerivAt c s (hd t))
    ((hg'.sub (continuous_const.mul hc)).intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_sub hg'.integrableOn_Icc (continuous_const.mul hc).integrableOn_Icc,
    integral_const_mul] at h
  unfold transform
  linear_combination -h

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## The physical exterior tail in coordinates measured from the right edge

The right limit is used at t = 0. Its value makes no difference to any integral
but is needed for the boundary term in integration by parts.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

variable {B : ℝ}

def tail (χ : RapiditySpace B) (t : ℝ) : ℝ :=
  -convolution χ (t + B) - Real.exp (-(t + B)) / 2

def tailSlope (χ : RapiditySpace B) (t : ℝ) : ℝ :=
  -deriv (convolution χ) (t + B) + Real.exp (-(t + B)) / 2

theorem tail_eq (χ : RapiditySpace B) {t : ℝ} (ht : 0 < t) :
    tail χ t = exterior χ (t + B) := by
  rw [exterior, indicator_of_mem (show t + B ∈ Ioi B from lt_add_of_pos_left B ht)]
  rfl

theorem tail_hasDerivAt (χ : RapiditySpace B) (t : ℝ) :
    HasDerivAt (tail χ) (tailSlope χ t) t := by
  have h := (hasDerivAt_id' t).add_const B
  have hχ := ((convolution_deriv_regularity χ).1 (t + B)).hasDerivAt
  convert! (hχ.comp t h).neg.sub (h.neg.exp.div_const 2) using 1
  unfold tailSlope
  ring

theorem continuous_tail (χ : RapiditySpace B) : Continuous (tail χ) :=
  continuous_iff_continuousAt.mpr fun t => (tail_hasDerivAt χ t).continuousAt

theorem integrable_tail (χ : RapiditySpace B) : IntegrableOn (tail χ) (Ioi 0) :=
  ((integrable_exterior χ).comp_add_right B).integrableOn.congr_fun
    (fun t ht => (tail_eq χ ht).symm) measurableSet_Ioi

theorem integrable_tailSlope (χ : RapiditySpace B) : IntegrableOn (tailSlope χ) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-(t + B)) / 2) (Ioi 0) := by
    simp_rw [neg_add, Real.exp_add]
    exact ((integrableOn_exp_neg_Ioi 0).mul_const _).div_const _
  exact (((convolution_deriv_regularity χ).2.2.comp_add_right B).neg.integrableOn).add h

private theorem norm_kernel_shifted (t x : ℝ) (ht : 0 ≤ t) (hx : t ≤ x) :
    ‖betheKernel x‖ * (t + 1) ^ 2 ≤ 2 * ((∫ ξ, ‖symbol ξ‖) + 1) := by
  obtain ⟨h₁, h₂⟩ := kernel_bounds x
  rw [Real.norm_of_nonneg h₁]
  have hs : (t + 1) ^ 2 ≤ 2 * (1 + x ^ 2) := by
    nlinarith [sq_nonneg (t - 1), pow_le_pow_left₀ ht hx 2]
  exact (mul_le_mul_of_nonneg_left hs h₁).trans (by
    nlinarith [(le_abs_self _).trans (kernel_abs_le x)])

private theorem norm_convolution_shifted (χ : RapiditySpace B) {t : ℝ} (ht : 0 ≤ t) :
    ‖convolution χ (t + B)‖ * (t + 1) ^ 2 ≤
      2 * ((∫ ξ, ‖symbol ξ‖) + 1) * ∫ y in Icc (-B) B, ‖χ y‖ := by
  let M := 2 * ((∫ ξ, ‖symbol ξ‖) + 1)
  rw [← Real.norm_of_nonneg (sq_nonneg (t + 1)), ← norm_mul, convolution, ← integral_mul_const,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_rapidity χ).norm.const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  change ‖betheKernel (t + B - y) * χ y * (t + 1) ^ 2‖ ≤ M * ‖χ y‖
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_kernel_shifted t (t + B - y) ht (by linarith [hy.2])) (norm_nonneg _)

private theorem norm_exp_shifted (B : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (-(t + B)) / 2‖ * (t + 1) ^ 2 ≤ 2 * Real.exp (-B) := by
  rw [Real.norm_of_nonneg (by positivity)]
  have hE : (t + 1) ^ 2 ≤ 4 * Real.exp t := by
    have h : t + 1 ≤ 2 * Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have hs := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * (t / 2) = t by ring,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at hs
  have h := mul_le_mul_of_nonneg_right hE (Real.exp_pos (-(t + B))).le
  rw [mul_assoc 4, ← Real.exp_add, show t + -(t + B) = -B by ring] at h
  linarith

/-- The `O(t⁻²)` exterior bound is deduced from the independent density, without using an
ansatz for its sign or shape. -/
theorem tail_decay (χ : RapiditySpace B) :
    ∃ M > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖tail χ t‖ ≤ M / (t + 1) ^ 2 := by
  let L := ∫ ξ, ‖symbol ξ‖
  let J := ∫ y in Icc (-B) B, ‖χ y‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  refine ⟨2 * (L + 1) * J + 2 * Real.exp (-B), by positivity, fun t ht => ?_⟩
  rw [le_div_iff₀ (by positivity), tail]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [norm_neg, add_mul]
  exact add_le_add (norm_convolution_shifted χ ht) (norm_exp_shifted B ht)

theorem tendsto_tail (χ : RapiditySpace B) : Tendsto (tail χ) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := tail_decay χ
  refine squeeze_zero_norm' (a := fun t : ℝ => M / (t + 1) ^ 2) ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht using hM t ht
  · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id))

/-- All fractional moments strictly below order one suffice for the near-zero cancellation. -/
theorem tail_fractional_moment (χ : RapiditySpace B) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    IntegrableOn (fun t : ℝ => ‖tail χ t‖ * t ^ p) (Ioi 0) := by
  obtain ⟨M, h₀, hM⟩ := tail_decay χ
  have hi := integrableOn_add_rpow_Ioi_of_lt (m := 1) (c := 0)
    (a := p - (2 : ℕ)) (by push_cast; linarith) (by norm_num)
  have hc : Continuous (fun t : ℝ => ‖tail χ t‖ * t ^ p) :=
    (continuous_tail χ).norm.mul (continuous_id.rpow_const fun _ => Or.inr hp)
  refine (hi.const_mul M).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖tail χ t‖ * t ^ p),
    Real.rpow_sub_natCast (by positivity : t + 1 ≠ 0)]
  have hl := mul_le_mul (hM t ht.le)
    (Real.rpow_le_rpow ht.le (le_add_of_nonneg_right zero_le_one) hp)
    (Real.rpow_nonneg ht.le p) (by positivity)
  exact hl.trans_eq (by ring)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## Right half-plane transforms of the Bethe data

The shift from `x` to `x+B` places the support of the physical density in
the nonnegative half-line. The shift from `x` to `x-B` does the same for
the right exterior tail. The two choices of sign are essential.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Set Complex
open scoped Real

noncomputable section

variable {B : ℝ}

/-- The Fourier–Laplace integral of the density measured from its left edge. -/
def interiorMoment (χ : RapiditySpace B) : ℂ → ℂ :=
  transform (profile χ) (Icc (-B) B) B

/-- The Fourier–Laplace integral of the exterior source measured from the right edge. -/
def exteriorMoment (χ : RapiditySpace B) : ℂ → ℂ :=
  transform (tail χ) (Ioi 0) 0

theorem interiorMoment_boundary (χ : RapiditySpace B) (ω : ℝ) :
    interiorMoment χ (-(I * ω)) = exp (I * (ω : ℂ) * B) * angular (density χ) ω := by
  rw [interiorMoment, transform, angular, ← integral_const_mul,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only [density]
  by_cases ht : t ∈ Icc (-B) B
  · simp only [indicator_of_mem ht, damped, neg_neg, ofReal_add, mul_add, Complex.exp_add]
    ring
  · simp [ht]

theorem exteriorMoment_boundary (χ : RapiditySpace B) (ω : ℝ) :
    exteriorMoment χ (-(I * ω)) = exp (-(I * (ω : ℂ) * B)) * angular (exterior χ) ω := by
  rw [exteriorMoment, transform, angular, ← integral_add_right_eq_self
    (fun x : ℝ => exp (I * (ω : ℂ) * x) * (exterior χ x : ℂ)) B, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change (Ioi 0).indicator (damped (tail χ) 0 (-(I * ω))) t =
    exp (-(I * (ω : ℂ) * B)) * (exp (I * (ω : ℂ) * ((t + B : ℝ) : ℂ)) *
      (exterior χ (t + B) : ℂ))
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), ← tail_eq χ ht, damped,
      add_zero, neg_neg, ofReal_add,
      mul_add, ← mul_assoc, ← Complex.exp_add,
      show -(I * (ω : ℂ) * B) + (I * ω * t + I * ω * B) = I * ω * t by ring, mul_comm]
  · have hn : t + B ∉ Ioi B := by simpa using ht
    rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), exterior,
      indicator_of_notMem hn, Complex.ofReal_zero, mul_zero, mul_zero]

theorem exteriorMoment_zero (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    exteriorMoment χ 0 = -(Real.exp B : ℂ) / 2 := by
  simpa [angular_zero, integral_exterior hB hχ] using exteriorMoment_boundary χ 0

theorem interiorMoment_one (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    interiorMoment χ 1 = (Real.exp (-B) : ℂ) *
      ((∫ x in Icc (-B) B, χ x * Real.exp (-x) : ℝ) : ℂ) := by
  rw [interiorMoment, transform, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_profile hχ] with x hx
  rw [hx, damped]
  push_cast
  rw [neg_one_mul, neg_add, Complex.exp_add]
  ring

private theorem profile_slope (χ : RapiditySpace B) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t, HasDerivAt (profile χ) (g t) t := by
  obtain ⟨hd, hc, _⟩ := convolution_deriv_regularity χ
  exact ⟨fun t => Real.sinh t + deriv (convolution χ) t, Real.continuous_sinh.add hc,
    fun t => (Real.hasDerivAt_cosh t).add (hd t).hasDerivAt⟩

/-- The Cauchy projection of the shifted physical transform is justified by this global bound. -/
theorem interiorMoment_decay (hB : 0 < B) (χ : RapiditySpace B) :
    RightHalfPlaneDecay (interiorMoment χ) := by
  let S := Icc (-B) B
  have hS : ∀ t ∈ S, 0 ≤ t + B := fun t ht => by linarith [ht.1]
  have hb : -B ≤ B := by linarith
  have hi : IntegrableOn (profile χ) S := (continuous_profile χ).integrableOn_Icc
  have hd := differentiable_transform_Icc (profile χ) hb B
  obtain ⟨g, hg, hdg⟩ := profile_slope χ
  refine ⟨hd.continuous.continuousOn, hd.differentiableOn,
    (∫ t in S, ‖profile χ t‖) +
      (‖profile χ (-B)‖ + ‖profile χ B‖ + ∫ t in S, ‖g t‖), fun s hs => ?_⟩
  have hp := mem_closedRightHalfPlane_iff.mp hs
  have h₁ := norm_transform_le hi measurableSet_Icc hS hp
  have h₂ : ‖s‖ * ‖interiorMoment χ s‖ ≤
      ‖profile χ (-B)‖ + ‖profile χ B‖ + ∫ t in S, ‖g t‖ := by
    rw [← norm_mul, interiorMoment, transform_Icc_parts hb B s hdg hg]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        (norm_damped_le _ hp (by linarith)) (norm_damped_le _ hp (by linarith))))
      (norm_transform_le hg.integrableOn_Icc measurableSet_Icc hS hp))
  rw [le_div_iff₀ (by positivity), mul_add, mul_one, mul_comm _ ‖s‖]
  exact add_le_add h₁ h₂

theorem exteriorMoment_decay (χ : RapiditySpace B) : RightHalfPlaneDecay (exteriorMoment χ) := by
  obtain ⟨M, hM, hm⟩ := tail_decay χ
  have hbound (t : ℝ) (ht : t ∈ Ici 0) : |tail χ t| ≤ M :=
    (hm t ht).trans (div_le_self hM.le (one_le_pow₀ (le_add_of_nonneg_left (mem_Ici.mp ht))))
  have h0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t + 0 := fun t ht => by simpa using (mem_Ioi.mp ht).le
  have hc : ContinuousOn (exteriorMoment χ) closedRightHalfPlane := by
    rw [closedRightHalfPlane_def]
    exact continuousOn_transform (integrable_tail χ) measurableSet_Ioi h0
  have hd : DifferentiableOn ℂ (exteriorMoment χ) openRightHalfPlane := by
    rw [openRightHalfPlane_def]
    exact differentiableOn_transform_Ioi hbound
  refine ⟨hc, hd,
    (∫ t in Ioi 0, ‖tail χ t‖) + (‖tail χ 0‖ + ∫ t in Ioi 0, ‖tailSlope χ t‖),
    fun s hs => ?_⟩
  have hp := mem_closedRightHalfPlane_iff.mp hs
  have h₁ := norm_transform_le (integrable_tail χ) measurableSet_Ioi h0 hp
  have h₂ : ‖s‖ * ‖exteriorMoment χ s‖ ≤ ‖tail χ 0‖ + ∫ t in Ioi 0, ‖tailSlope χ t‖ := by
    rw [← norm_mul, exteriorMoment, transform_Ioi_parts (integrable_tail χ)
      (integrable_tailSlope χ) (fun t _ => tail_hasDerivAt χ t) (tendsto_tail χ) hp]
    exact (norm_add_le _ _).trans (add_le_add (Complex.norm_real _).le
      (norm_transform_le (integrable_tailSlope χ) measurableSet_Ioi h0 hp))
  rw [le_div_iff₀ (by positivity), mul_add, mul_one, mul_comm _ ‖s‖]
  exact add_le_add h₁ h₂

private theorem exp_sub_one_rpow {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {z : ℂ} (hz : z.re ≤ 0) :
    ‖exp z - 1‖ ≤ 2 * ‖z‖ ^ p := by
  rcases le_total ‖z‖ 1 with h | h
  · exact (Complex.norm_exp_sub_one_le h).trans (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one (norm_nonneg z) h hp') zero_le_two)
  · have h₁ : ‖exp z‖ ≤ 1 := by rw [norm_exp]; exact Real.exp_le_one_iff.mpr hz
    have h₂ := Real.one_le_rpow h hp
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

/-- The boundary estimate is uniform over the closed half-plane for each fixed exponent. -/
theorem exteriorMoment_holder (χ : RapiditySpace B) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    ∃ M ≥ (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re →
      ‖exteriorMoment χ s - exteriorMoment χ 0‖ ≤ M * ‖s‖ ^ p := by
  let F := fun t : ℝ => ‖tail χ t‖ * t ^ p
  have hi : IntegrableOn F (Ioi 0) := tail_fractional_moment χ hp hp'
  have hn : 0 ≤ ∫ t in Ioi 0, F t := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
  refine ⟨2 * ∫ t in Ioi 0, F t, by positivity, fun s hs => ?_⟩
  have h0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t + 0 := fun t ht => by simpa using (mem_Ioi.mp ht).le
  rw [exteriorMoment, exteriorMoment, transform, transform,
    ← integral_sub (integrable_damped (integrable_tail χ) measurableSet_Ioi h0 hs)
      (integrable_damped (integrable_tail χ) measurableSet_Ioi h0 (by simp : 0 ≤ (0 : ℂ).re)),
    ← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hi.const_mul 2).mul_const (‖s‖ ^ p)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simp only [damped, add_zero, neg_zero, zero_mul, Complex.exp_zero, ← mul_sub, norm_mul]
  rw [Complex.norm_real]
  have hv := exp_sub_one_rpow hp hp'.le (z := -s * t)
    (by rw [Complex.re_mul_ofReal, neg_re]; exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hs) ht.le)
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Real.mul_rpow (norm_nonneg _) ht.le] at hv
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (by unfold F; ring)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## Normalization and real-frequency separation

This implements the algebraic step before BBV's equation for X. The density
and exterior data are both taken from the independent finite-interval solution.
The energy is read at s = 1, without varying the physical source label.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Set Complex

noncomputable section

variable {B : ℝ}

/-- G₊ in the Laplace coordinate s = −iω. -/
def laplaceFactor (s : ℂ) : ℂ := whGPlus (I * s)

/-- The exterior term in the bracket of X₁, without the simple pole. -/
def scaledExterior (χ : RapiditySpace B) (s : ℂ) : ℂ :=
  2 * exp (-(B : ℂ)) * exteriorMoment χ s

/-- The normalized physical density transform. -/
def normalizedDensity (χ : RapiditySpace B) (s : ℂ) : ℂ :=
  2 * exp (-(B : ℂ)) * interiorMoment χ s / (laplaceFactor s * laplaceFactor 1)

/-- The physical Q₁(s) = X₁(is), understood off the polar label s = 1. -/
def physicalQ (χ : RapiditySpace B) (s : ℂ) : ℂ :=
  laplaceFactor s * (scaledExterior χ s + 1 / (1 - s)) / laplaceFactor 1

/-- The regular part of Q₁ at its pole, including the correct value at 1. -/
def regularQ (χ : RapiditySpace B) : ℂ → ℂ :=
  regularPart laplaceFactor (scaledExterior χ)

/-- The boundary term appearing in BBV's Wiener–Hopf integral. -/
def boundaryTerm (χ : RapiditySpace B) (ω : ℝ) : ℂ :=
  exp (2 * I * (ω : ℂ) * B) * (whGMinus ω / whGPlus ω) * physicalQ χ (-(I * ω))

theorem laplaceFactor_one_sq : laplaceFactor 1 ^ 2 = (Real.pi : ℂ) / 2 := by
  rw [laplaceFactor, mul_one, whGPlus_I_sq]

theorem laplaceFactor_one_ne : laplaceFactor 1 ≠ 0 := by
  intro h
  have h₀ := laplaceFactor_one_sq
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  simp [h, hp] at h₀

theorem laplaceFactor_neg_I (ω : ℝ) : laplaceFactor (-(I * ω)) = whGPlus ω := by
  rw [laplaceFactor, mul_neg, ← mul_assoc, I_mul_I, neg_mul, one_mul, neg_neg]

theorem laplaceFactor_I (ω : ℝ) : laplaceFactor (I * ω) = whGMinus ω := by
  rw [laplaceFactor, ← mul_assoc, I_mul_I, neg_mul, one_mul, whGMinus]

theorem scaledExterior_zero (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    scaledExterior χ 0 = -1 := by
  rw [scaledExterior, exteriorMoment_zero hB hχ, Complex.ofReal_exp, Complex.exp_neg]
  have hn : exp (B : ℂ) ≠ 0 := exp_ne_zero _
  field_simp
  <;> ring

theorem scaledExterior_boundary (χ : RapiditySpace B) (ω : ℝ) :
    scaledExterior χ (-(I * ω)) + 1 / (1 - -(I * ω)) = bracket χ ω := by
  rw [scaledExterior, exteriorMoment_boundary, sub_neg_eq_add, bracket,
    show -((1 + I * (ω : ℂ)) * B) = -(B : ℂ) + -(I * (ω : ℂ) * B) by ring,
    Complex.exp_add]
  ring

theorem physicalQ_boundary (χ : RapiditySpace B) (ω : ℝ) :
    physicalQ χ (-(I * ω)) = whGPlus ω * bracket χ ω / laplaceFactor 1 := by
  rw [physicalQ, scaledExterior_boundary, laplaceFactor_neg_I]

theorem normalizedDensity_boundary (χ : RapiditySpace B) (ω : ℝ) :
    normalizedDensity χ (-(I * ω)) =
      2 * exp (-(B : ℂ) + I * (ω : ℂ) * B) * angular (density χ) ω /
        (whGPlus ω * laplaceFactor 1) := by
  rw [normalizedDensity, laplaceFactor_neg_I, interiorMoment_boundary, exp_add]
  ring

theorem physicalQ_reflected (χ : RapiditySpace B) (ω : ℝ) :
    physicalQ χ (I * ω) = whGMinus ω * bracket χ (-ω) / laplaceFactor 1 := by
  simpa [Complex.ofReal_neg, whGMinus] using physicalQ_boundary χ (-ω)

theorem physicalQ_eq_regular (χ : RapiditySpace B) {s : ℂ} (hs : s ≠ 1) :
    physicalQ χ s = regularQ χ s + 1 / (1 - s) := by
  rw [regularQ, regularPart_eq laplaceFactor_one_ne _ hs, sub_add_cancel, physicalQ]

theorem regularQ_boundary (χ : RapiditySpace B) (ω : ℝ) :
    -regularQ χ (-(I * ω)) = 1 / (1 + I * ω) - physicalQ χ (-(I * ω)) := by
  have hne : -(I * (ω : ℂ)) ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  rw [physicalQ_eq_regular χ hne, sub_neg_eq_add]
  ring

theorem normalizedDensity_one (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    normalizedDensity χ 1 = (energy B χ : ℂ) / 2 := by
  rw [normalizedDensity, interiorMoment_one hB hχ, ← sq, laplaceFactor_one_sq,
    energy_exp_moment hB hχ, show -2 * B = -B + -B by ring, Real.exp_add,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  <;> ring

private theorem split_algebra {p m d e u x y a : ℂ}
    (hp : p ≠ 0) (hm : m ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hu : u ≠ 0)
    (h : (p * m)⁻¹ * a = e * u / 2 * x + e * u⁻¹ / 2 * y) :
    u ^ 2 * (m / p) * (p * x / d) =
      2 * e⁻¹ * (u * a) / (p * d) - m * y / d := by
  rw [(inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hp hm)).mp h]
  field_simp
  ring

/-- The exact Fourier split. Nonzero frequency is required only during algebraic division. -/
theorem split_frequency (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ)
    {ω : ℝ} (hω : ω ≠ 0) :
    boundaryTerm χ ω = normalizedDensity χ (-(I * ω)) - physicalQ χ (I * ω) := by
  have h := angular_equation hB hχ ω
  have hm : whGMinus ω ≠ 0 := by
    simpa [whGMinus] using whGPlus_real_ne_zero (neg_ne_zero.mpr hω)
  rw [← whGPlus_mul_whGMinus_inv, Complex.ofReal_neg,
    show (1 + I * (ω : ℂ)) * B = B + I * (ω : ℂ) * B by ring,
    show (1 + I * -(ω : ℂ)) * B = B + -(I * (ω : ℂ) * B) by ring,
    exp_add, exp_add, exp_neg] at h
  rw [boundaryTerm, physicalQ_boundary, normalizedDensity, laplaceFactor_neg_I,
    interiorMoment_boundary, physicalQ_reflected,
    show 2 * I * (ω : ℂ) * B = I * (ω : ℂ) * B + I * (ω : ℂ) * B by ring,
    exp_add, ← sq, exp_neg]
  exact split_algebra (whGPlus_real_ne_zero hω) hm laplaceFactor_one_ne
    (exp_ne_zero _) (exp_ne_zero _) h

/-- The point at zero is treated separately, using cancellation before multiplication
by the singular factor. Both boundary representatives extend continuously there. -/
theorem normalizedDensity_split (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ)
    (ω : ℝ) :
    normalizedDensity χ (-(I * ω)) = physicalQ χ (I * ω) + boundaryTerm χ ω := by
  rcases eq_or_ne ω 0 with rfl | hω
  · have h0 : laplaceFactor 0 = 0 := by
      simp [laplaceFactor, whGPlus, Complex.zero_cpow (by norm_num : -(1 : ℂ) / 2 ≠ 0)]
    have hX : physicalQ χ 0 = 0 := by
      rw [physicalQ, scaledExterior_zero hB hχ]
      simp
    simp [normalizedDensity, boundaryTerm, h0, hX]
  · rw [split_frequency hB hχ hω]
    ring

theorem boundary_decomposition (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    ∀ᵐ ω : ℝ, boundaryTerm χ ω =
      normalizedDensity χ (-(I * ω)) - (regularQ χ (I * ω) + 1 / (1 - I * ω)) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with ω hω
  have hne : I * (ω : ℂ) ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  rw [split_frequency hB hχ hω, physicalQ_eq_regular χ hne]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## Logarithmic estimate for the physical bracket at the origin

For 0 < r ≤ 1/2 the rational majorant (1−r)/((1+t)(1+rt)) has integral
−log r. It controls the Laplace increment of every tail bounded by M/(1+t)².
This gives the manuscript's sharper estimate on the whole closed half-plane.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Filter Set Complex
open scoped Topology

noncomputable section

private def majorant (r t : ℝ) := (1 - r) / ((t + 1) * (r * t + 1))

private theorem majorant_integral {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    IntegrableOn (majorant r) (Ioi 0) ∧ (∫ t in Ioi 0, majorant r t) = -Real.log r := by
  let F := fun t : ℝ => Real.log ((t + 1) / (r * t + 1))
  have hd : ∀ t ∈ Ici 0, HasDerivAt F (majorant r t) t := by
    intro t ht
    have ht' := mem_Ici.mp ht
    have hv := ((hasDerivAt_id' t).add_const 1).div
      (((hasDerivAt_id' t).const_mul r).add_const 1) (by positivity)
    convert! hv.log (by positivity) using 1
    unfold majorant
    field_simp
    <;> ring
  have hn : ∀ t ∈ Ioi 0, 0 ≤ majorant r t := by
    intro t ht
    have ht' := mem_Ioi.mp ht
    exact div_nonneg (by linarith) (by positivity)
  have hl : Tendsto (fun t : ℝ => (t + 1) / (r * t + 1)) atTop (𝓝 (1 / r)) := by
    have ht : Tendsto (fun t : ℝ => r * t + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_id.const_mul_atTop hr)
    have h₀ := (tendsto_const_nhds (x := (1 - r) / r)).div_atTop ht
    have h := (tendsto_const_nhds (x := 1 / r)).sub h₀
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t (ht' : 0 ≤ t)
    field_simp
    <;> ring
  have htop : Tendsto F atTop (𝓝 (-Real.log r)) := by
    simpa [F, one_div, Real.log_inv] using hl.log (by positivity)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn htop, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn htop]
  simp [F]

private theorem damped_diff_le {s : ℂ} (hs : 0 ≤ s.re) (hr : ‖s‖ ≤ 1 / 2)
    {f : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) (hf : ‖f t‖ ≤ M / (t + 1) ^ 2) :
    ‖damped f 0 s t - damped f 0 0 t‖ ≤ 8 * ‖s‖ * M * majorant ‖s‖ t := by
  have he : ‖exp (-s * t) - 1‖ * (‖s‖ * t + 1) ≤ 4 * ‖s‖ * (t + 1) := by
    rcases le_total (‖-s * t‖) 1 with h | h
    · have h₁ := norm_exp_sub_one_le h
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht] at h h₁
      exact (mul_le_mul h₁ (by linarith : ‖s‖ * t + 1 ≤ 2) (by positivity)
        (by positivity)).trans (by linarith [norm_nonneg s])
    · have h₁ : ‖exp (-s * t)‖ ≤ 1 := by
        rw [norm_exp, re_mul_ofReal, neg_re]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht)
      have h₂ : ‖exp (-s * t) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht] at h
      exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (by linarith [norm_nonneg s])
  simp only [damped, add_zero, neg_zero, zero_mul, exp_zero, ← mul_sub, norm_mul, norm_real]
  refine (mul_le_mul hf ((le_div_iff₀ (by positivity)).mpr he)
    (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (4 * ‖s‖ * M) / ((t + 1) * (‖s‖ * t + 1)) := by field_simp; ring
    _ ≤ _ := by
      rw [majorant, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : 4 ≤ 8 * (1 - ‖s‖) := by linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (norm_nonneg s)) hM).trans_eq (by ring)

variable {B : ℝ}

theorem exteriorMoment_log (χ : RapiditySpace B) :
    ∃ A ≥ (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re → 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      ‖exteriorMoment χ s - exteriorMoment χ 0‖ ≤ A * ‖s‖ * (-Real.log ‖s‖) := by
  obtain ⟨M, hM, hm⟩ := tail_decay χ
  refine ⟨8 * M, by positivity, fun s hs h0 hr => ?_⟩
  obtain ⟨hi, he⟩ := majorant_integral h0 hr
  have h₀ : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t + 0 := fun t ht => by simpa using (mem_Ioi.mp ht).le
  rw [exteriorMoment, exteriorMoment, transform, transform,
    ← integral_sub (integrable_damped (integrable_tail χ) measurableSet_Ioi h₀ hs)
      (integrable_damped (integrable_tail χ) measurableSet_Ioi h₀ (by simp : 0 ≤ (0 : ℂ).re)),
    mul_right_comm 8 M ‖s‖, ← he, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact damped_diff_le hs hr ht.le hM.le (hm t ht.le)

/-- The bracket vanishes as O(r log(1/r)), uniformly in the closed half-plane. -/
theorem physical_bracket_near (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    ∃ A ≥ (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re → 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      ‖scaledExterior χ s + 1 / (1 - s)‖ ≤ A * ‖s‖ * (1 - Real.log ‖s‖) := by
  obtain ⟨M, hM, hm⟩ := exteriorMoment_log χ
  let C := ‖2 * exp (-(B : ℂ))‖ * M
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C + 2, by positivity, fun s hs h0 hr => ?_⟩
  have hd : 1 / 2 ≤ ‖1 - s‖ := by
    have h := norm_sub_norm_le 1 s
    rw [norm_one] at h
    linarith
  have hn : 1 - s ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1 : ‖scaledExterior χ s - scaledExterior χ 0‖ ≤ C * ‖s‖ * (-Real.log ‖s‖) := by
    rw [scaledExterior, scaledExterior, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hm s hs h0 hr) (norm_nonneg _)).trans_eq (by unfold C; ring)
  have h2 : ‖s / (1 - s)‖ ≤ 2 * ‖s‖ := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left h0.le (by norm_num) hd).trans_eq (by ring)
  rw [show scaledExterior χ s + 1 / (1 - s) =
      scaledExterior χ s - scaledExterior χ 0 + s / (1 - s) by
        rw [scaledExterior_zero hB hχ]; field_simp; ring]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hl := Real.log_nonpos h0.le (show ‖s‖ ≤ 1 by linarith)
  nlinarith [mul_nonneg hC h0.le, mul_nonpos_of_nonneg_of_nonpos h0.le hl]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
