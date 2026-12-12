module

public import O4.Hankel.Rotate
public import O4.Carleman.ComplexLaplace
public import O4.Gamma.Phase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A direct coercivity bound from the phase of the Gamma ratio

Approximate the fourth-quadrant arc by its chord midpoint. Its compression
is a positive multiple of the shifted Carleman form. The difference has
norm at most 1/√2 by the ordinary-frequency Fourier isometry.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open Complex MeasureTheory Set Filter Carleman Sector Contour
open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section

def center : ℂ := (1 - I) / 2

def centralSide (t : ℝ) : ℂ :=
  if 0 < t then conj (I * center) else if t < 0 then I * center else 0

theorem centralSide_neg (t : ℝ) : centralSide (-t) = conj (centralSide t) := by
  rcases lt_trichotomy 0 t with ht|rfl|ht
  · simp [centralSide,ht,ht.not_gt]
  · simp [centralSide]
  · simp [centralSide,ht,ht.not_gt]

theorem centralSide_measurable : Measurable centralSide :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem phase_sub_center {t : ℝ} (ht : 0 < t) :
    ‖phase t - I * center‖ ≤ 1 / Real.sqrt 2 := by
  rw [phase, ← mul_sub, norm_mul, norm_I, one_mul]
  exact norm_gammaRatio_sub_center_le ht.le

theorem side_sub_center (t : ℝ) : ‖side t - centralSide t‖ ≤ 1 / Real.sqrt 2 := by
  rcases lt_trichotomy 0 t with ht|rfl|ht
  · rw [side, centralSide, ite_eq_left ht, ite_eq_left ht, ← map_sub, norm_conj]
    exact phase_sub_center ht
  · simp [side, centralSide]
    <;> positivity
  · rw [side, centralSide, ite_eq_right ht.not_gt, ite_eq_left ht, ite_eq_right ht.not_gt, ite_eq_left ht]
    exact phase_sub_center (neg_pos.mpr ht)

def reference (B ξ : ℝ) : ℂ := shift B (angular ξ) * centralSide (angular ξ)

theorem reference_neg (B ξ : ℝ) : reference B (-ξ) = conj (reference B ξ) := by
  rw [reference, angular_neg, centralSide_neg, shift_neg, ← map_mul, reference]

theorem reference_mem (B : ℝ) : MemLp (reference B) ∞ volume := by
  refine memLp_top_of_bound ?_ ‖I * center‖ (ae_of_all _ fun ξ ↦ ?_)
  · have h : Measurable angular := (continuous_const.mul continuous_id).measurable
    exact ((show Continuous (shift B) from by unfold shift; fun_prop).measurable.mul
      centralSide_measurable).comp h |>.aestronglyMeasurable
  · rw [reference, norm_mul, shift_norm, one_mul]
    unfold centralSide
    split_ifs <;> simp

def J₀ (B : ℝ) := weightedReflection (reference_mem B)

def X₀ (B : ℝ) := block N (J₀ B)

theorem J_sub_reference (B : ℝ) (x : Frequency) :
    ‖J B x - J₀ B x‖ ≤ 1 / Real.sqrt 2 * ‖x‖ := by
  rw [← reflect.norm_map x]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (J B x) (J₀ B x),
    weightedReflection_apply (symbol_mem B) x, weightedReflection_apply (reference_mem B) x,
    reflect_ae x] with ξ hx h₁ h₂ h₃
  change J B x ξ = _ at h₁
  change J₀ B x ξ = _ at h₂
  rw [hx, Pi.sub_apply, h₁,h₂,h₃, ← sub_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [symbol, reference, ← mul_sub, norm_mul, shift_norm, one_mul]
  exact side_sub_center _

variable {B : ℝ}

theorem center_pairing (hB : 0 < B) (a b : Rate) :
    ⟪test a.property, X₀ B (test b.property)⟫_ℂ =
      (((directed (form B (fun _ ↦ center) (some a) (some b)) 1 /
        (Real.pi : ℂ)).re : ℝ) : ℂ) := by
  have h₀ : 0 ≤ (1 : ℂ).arg := by simp
  have h₁ : (1 : ℂ).arg ≤ Real.pi/2 := by simpa using (half_pos Real.pi_pos).le
  rw [X₀, inner_block, form_to_axis hB one_ne_zero h₀ h₁ (R := fun _ ↦ center)
    (norm_nonneg center) (fun _ _ _ _ ↦ ⟨differentiableAt_const _,le_rfl⟩)
    (good_test h₀ a) (good_test h₀ b)]
  refine pairing_of_symbol (reference_mem B) (reference_neg B) B (fun _ ↦ center) ?_
    (some a) (some b)
  intro ξ hξ
  have h : 0 < angular ξ := mul_pos Real.two_pi_pos hξ
  simp [reference, angular_neg, centralSide, h, h.not_gt]

def dampFn (B s : ℝ) : ℂ := Real.exp (-B*s)

theorem damp_mem (hB : 0 < B) : MemLp (dampFn B) ∞ μ := by
  refine memLp_top_of_bound (by unfold dampFn; fun_prop) 1 ?_
  filter_upwards [ae_pos] with s hs
  rw [dampFn, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_one_iff]
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hB) hs).le

def D (hB : 0 < B) : HalfLine →L[ℂ] HalfLine :=
  multiply (damp_mem hB) ∘L complexLaplace

def dTest (B : ℝ) (a : Rate) (s : ℝ) : ℝ := Real.exp (-B*s) * (a.val + s)⁻¹

theorem D_test (hB : 0 < B) (a : Rate) :
    ∀ᵐ s ∂μ, D hB (test a.property) s = (dTest B a s : ℂ) := by
  filter_upwards [multiply_apply (damp_mem hB) (complexLaplace (test a.property)),
    complexLaplace_apply (test a.property), ae_pos] with s hs h hpos
  rw [D, ContinuousLinearMap.comp_apply, hs, h, complexTransform, ← test_inner hpos, test_gram]
  simp [dampFn, dTest, add_comm]

theorem D_inner (hB : 0 < B) (a b : Rate) :
    ⟪D hB (test a.property), D hB (test b.property)⟫_ℂ =
      ((∫ s, dTest B a s * dTest B b s ∂μ : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [D_test hB a, D_test hB b] with s h₁ h₂
  simp [h₁,h₂,RCLike.inner_apply,mul_comm]

theorem center_directed (B : ℝ) (a b : Rate) :
    directed (form B (fun _ ↦ center) (some a) (some b)) 1 =
      center * ((∫ s, dTest B a s * dTest B b s ∂μ : ℝ) : ℂ) := by
  rw [directed, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have he : exp (-(2 * (B : ℂ)) * s) = (Real.exp (-B*s) : ℂ) * (Real.exp (-B*s) : ℂ) := by
    rw [ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp only [one_mul, form, he, rational, dTest, ofReal_mul, ofReal_inv, ofReal_add]
  ring

theorem X₀_eq (hB : 0 < B) :
    X₀ B = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • ((D hB).adjoint ∘L D hB) := by
  apply test_operator_ext
  intro a b
  rw [center_pairing hB, center_directed, _root_.smul_apply, inner_smul_right,
    ContinuousLinearMap.comp_apply, (D hB).adjoint_inner_right, D_inner]
  rw [div_ofReal_re, re_mul_ofReal, center, div_ofNat_re, sub_re, one_re, I_re]
  push_cast
  ring

theorem X₀_positive (hB : 0 < B) (x : HalfLine) : 0 ≤ (⟪X₀ B x,x⟫_ℂ).re := by
  rw [X₀_eq hB, _root_.smul_apply, inner_smul_left, conj_ofReal,
    ContinuousLinearMap.comp_apply, (D hB).adjoint_inner_left, re_ofReal_mul]
  exact mul_nonneg (by positivity) (inner_self_nonneg (𝕜 := ℂ))

theorem X_distance (B : ℝ) (x : HalfLine) :
    ‖X B x - X₀ B x‖ ≤ 1 / Real.sqrt 2 * ‖x‖ := by
  have hn : ‖N.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact N.opNorm_le_bound zero_le_one fun f ↦ by simp [N_norm]
  change ‖N.adjoint (J B (N x)) - N.adjoint (J₀ B (N x))‖ ≤ _
  rw [← map_sub]
  refine (N.adjoint.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans ?_)
  simpa only [N_norm] using J_sub_reference B (N x)

/-- Uniform in the physical rapidity, with no claim at the endpoint B=0. -/
theorem X_gap (hB : 0 < B) : Sector.HasGap (1 + X B) (1 - 1 / Real.sqrt 2) := by
  have hq : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_iff₀ (by positivity), one_mul]
    exact Real.one_lt_sqrt_two
  refine ⟨sub_pos.mpr hq, fun x ↦ ?_⟩
  have hu : (⟪X₀ B x - X B x,x⟫_ℂ).re ≤ 1 / Real.sqrt 2 * ‖x‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_sub_rev, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (X_distance B x) (norm_nonneg x)
  have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [inner_sub_left, sub_re] at hu
  change _ ≤ (⟪x + X B x, x⟫_ℂ).re
  rw [inner_add_left, add_re, hxx]
  linarith [X₀_positive hB x]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
