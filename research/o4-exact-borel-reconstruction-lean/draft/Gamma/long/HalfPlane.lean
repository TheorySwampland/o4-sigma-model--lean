module

public import O4.Gamma.Factor
import PaperLib.Analysis.SpecialFunctions.GammaRatio
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Upper and lower half-plane factors

The origin is a boundary point. The reciprocal factor extends continuously
there with value zero. A sectorial Gamma estimate gives boundedness at
infinity, and Phragmén–Lindelöf then gives the sharp contraction bound.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Set Filter Asymptotics Bornology
open scoped Topology

noncomputable section

/-- Right-half-plane variable for the reciprocal of G₊. -/
def whReciprocal (s : ℂ) : ℂ := (whGPlus (I * s))⁻¹

theorem whGPlus_I_mul (s : ℂ) : whGPlus (I * s) = s ^ (-(1 : ℂ) / 2) * whH s := by
  rw [whGPlus, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

theorem whReciprocal_eq (s : ℂ) : whReciprocal s = s ^ ((1 : ℂ) / 2) * (whH s)⁻¹ := by
  rw [whReciprocal, whGPlus_I_mul, mul_inv, neg_div, cpow_neg, inv_inv]

@[simp] theorem whReciprocal_zero : whReciprocal 0 = 0 := by
  rw [whReciprocal_eq, Complex.zero_cpow (by norm_num), zero_mul]

theorem analyticAt_whH {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ whH s := by
  have h₁ : Gamma (1 + s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h₂ : Gamma ((1 + s) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  unfold whH
  refine AnalyticAt.fun_div (AnalyticAt.fun_mul analyticAt_const ?_) ?_ h₂
  · exact (analyticAt_Gamma_of_ne h₁).comp (f := fun w => 1 + w / 2) (by fun_prop)
  · exact (analyticAt_Gamma_of_ne h₂).comp (f := fun w => (1 + w) / 2) (by fun_prop)

theorem analyticAt_whGPlus_I_mul {s : ℂ} (hs : 0 ≤ s.re) (h0 : s ≠ 0) :
    AnalyticAt ℂ (fun z => whGPlus (I * z)) s := by
  simp only [whGPlus_I_mul]
  refine AnalyticAt.fun_mul (AnalyticAt.cpow (by fun_prop) analyticAt_const ?_) (analyticAt_whH hs)
  rw [mem_slitPlane_iff]
  rcases hs.eq_or_lt with h | h
  · right
    intro hi
    exact h0 (Complex.ext (by simp [← h]) (by simp [hi]))
  · exact Or.inl h

theorem whGPlus_I_mul_ne_zero {s : ℂ} (hs : 0 ≤ s.re) (h0 : s ≠ 0) :
    whGPlus (I * s) ≠ 0 := by
  rw [whGPlus_I_mul, cpow_def_of_ne_zero h0]
  exact mul_ne_zero (Complex.exp_ne_zero _) (whH_ne_zero hs)

theorem analyticAt_whReciprocal {s : ℂ} (hs : 0 ≤ s.re) (h0 : s ≠ 0) :
    AnalyticAt ℂ whReciprocal s :=
  (analyticAt_whGPlus_I_mul hs h0).fun_inv (whGPlus_I_mul_ne_zero hs h0)

theorem continuousAt_whReciprocal {s : ℂ} (hs : 0 ≤ s.re) :
    ContinuousAt whReciprocal s := by
  rw [show whReciprocal = fun z => z ^ ((1 : ℂ) / 2) * (whH z)⁻¹ from funext whReciprocal_eq]
  exact (continuousAt_cpow_const_of_re_pos (Or.inl hs) (by norm_num : 0 < ((1 : ℂ) / 2).re)).mul
    ((analyticAt_whH hs).continuousAt.inv₀ (whH_ne_zero hs))

theorem whGPlus_I_mul_norm (s : ℂ) :
    ‖whGPlus (I * s)‖ = ‖s‖ ^ (-(1 : ℝ) / 2) * ‖whH s‖ := by
  have h := norm_cpow_real s (-(1 : ℝ) / 2)
  push_cast at h
  rw [whGPlus_I_mul, norm_mul, h]

/-- The scaling by 2 clears the constant √2 in H. -/
theorem whGPlus_I_mul_norm_as_ratio (s : ℂ) :
    ‖whGPlus (I * s)‖ = ‖s / 2‖ ^ (-(1 : ℝ) / 2) *
      ‖Gamma (s / 2 + 1) / Gamma (s / 2 + 1 / 2)‖ := by
  have h : ‖s / 2‖ ^ (-(1 : ℝ) / 2) = ‖s‖ ^ (-(1 : ℝ) / 2) * Real.sqrt 2 := by
    rw [norm_div, Complex.norm_two, Real.div_rpow (norm_nonneg s) (by norm_num),
      Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  rw [whGPlus_I_mul_norm, whH, add_comm (1 : ℂ), show (1 + s) / 2 = s / 2 + 1 / 2 by ring,
    mul_div_assoc, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h, mul_assoc]

theorem whReciprocal_norm_as_ratio (s : ℂ) :
    ‖whReciprocal s‖ = ‖s / 2‖ ^ ((1 : ℝ) / 2) *
      ‖Gamma (s / 2 + 1 / 2) / Gamma (s / 2 + 1)‖ := by
  rw [whReciprocal, norm_inv, whGPlus_I_mul_norm_as_ratio, mul_inv, neg_div,
      Real.rpow_neg (norm_nonneg _), inv_inv, ← norm_inv, inv_div]

private lemma shifted_ratio_bound_right (α β : ℂ) :
    ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re → R ≤ ‖s‖ →
      ‖s / 2‖ ^ (β.re - α.re) * ‖Gamma (s / 2 + α) / Gamma (s / 2 + β)‖ ≤ C := by
  obtain ⟨R, hR, C, hC, h⟩ := Complex.exists_norm_Gamma_add_div_Gamma_add_le
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) α β
  refine ⟨2 * R, by positivity, C, hC, fun s hs hr => ?_⟩
  have ha : |(s / 2).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [arg_div_ofNat, sub_half]
    exact abs_arg_le_pi_div_two_iff.mpr hs
  have h₁ : R ≤ ‖s / 2‖ := by rw [norm_div, Complex.norm_two]; linarith
  refine (mul_le_mul_of_nonneg_left (h _ ha h₁) (by positivity :
    0 ≤ ‖s / 2‖ ^ (β.re - α.re))).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add (hR.trans_le h₁), sub_add_sub_cancel, sub_self,
    Real.rpow_zero, mul_one]

private lemma bounded_right_half_disc {f : ℂ → ℂ}
    (h : ∀ s : ℂ, 0 ≤ s.re → ContinuousAt f s) (R : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖s‖ ≤ R → ‖f s‖ ≤ C := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := f) (fun s hs => (h s hs.2).continuousWithinAt)
  exact ⟨C, fun s hs hr => hC s ⟨by simpa using hr, hs⟩⟩

/-- Quantitative singularity order for the forward transform at frequency zero. -/
theorem whGPlus_I_mul_norm_bound :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re →
      ‖whGPlus (I * s)‖ ≤ C * (1 + ‖s‖ ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨R, _, C, hC, h⟩ := shifted_ratio_bound_right 1 (1 / 2)
  obtain ⟨D, hD⟩ := bounded_right_half_disc (f := whH)
    (fun _ hs => (analyticAt_whH hs).continuousAt) R
  refine ⟨max C D, lt_of_lt_of_le hC (le_max_left _ _), fun s hs => ?_⟩
  have hu : 0 ≤ max C D := hC.le.trans (le_max_left _ _)
  have hv : 0 ≤ ‖s‖ ^ (-(1 : ℝ) / 2) := by positivity
  rcases le_total R ‖s‖ with hr | hr
  · rw [whGPlus_I_mul_norm_as_ratio]
    have hb := h s hs hr
    rw [show ((1 : ℂ) / 2).re - (1 : ℂ).re = -(1 : ℝ) / 2 by norm_num] at hb
    exact (hb.trans (le_max_left _ _)).trans (le_mul_of_one_le_right hu
      (le_add_of_nonneg_right hv))
  · rw [whGPlus_I_mul_norm, mul_comm]
    exact mul_le_mul ((hD s hs hr).trans (le_max_right _ _)) (le_add_of_nonneg_left zero_le_one)
      hv hu

theorem whReciprocal_bounded :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re → ‖whReciprocal s‖ ≤ C := by
  obtain ⟨R, _, C, hC, h⟩ := shifted_ratio_bound_right (1 / 2) 1
  obtain ⟨D, hD⟩ := bounded_right_half_disc (f := whReciprocal)
    (fun _ => continuousAt_whReciprocal) R
  refine ⟨max C D, lt_of_lt_of_le hC (le_max_left _ _), fun s hs => ?_⟩
  rcases le_total R ‖s‖ with hr | hr
  · have hb := h s hs hr
    rw [show (1 : ℂ).re - ((1 : ℂ) / 2).re = (1 : ℝ) / 2 by norm_num] at hb
    rw [whReciprocal_norm_as_ratio]
    exact hb.trans (le_max_left _ _)
  · exact (hD s hs hr).trans (le_max_right _ _)

theorem whReciprocal_diffContOnCl :
    DiffContOnCl ℂ whReciprocal {s : ℂ | 0 < s.re} := by
  constructor
  · intro s hs
    have hs' : 0 < s.re := hs
    exact (analyticAt_whReciprocal hs'.le (fun h => hs'.ne' (by simp [h]))).differentiableAt.differentiableWithinAt
  · rw [closure_setOfPred_lt_re]
    exact fun _ hs => (continuousAt_whReciprocal hs).continuousWithinAt

/-- The sharp contraction constant follows from the vertical boundary values. -/
theorem whGPlus_I_mul_inv_norm_le {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(whGPlus (I * s))⁻¹‖ ≤ 1 := by
  obtain ⟨K, _, hK⟩ := whReciprocal_bounded
  change ‖whReciprocal s‖ ≤ 1
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real whReciprocal_diffContOnCl
    ⟨0, by norm_num, 0, Asymptotics.IsBigO.of_bound K ?_⟩ ?_ ?_ hs
  · refine eventually_inf_principal.mpr <| Eventually.of_forall fun z hz => ?_
    simpa using hK z (le_of_lt hz)
  · exact ⟨K, (eventually_ge_atTop (0 : ℝ)).mono fun x hx => hK x (by simpa using hx)⟩
  · intro x
    rw [whReciprocal, show I * ((x : ℂ) * I) = ((-x : ℝ) : ℂ) by
      rw [← mul_assoc, mul_comm I, mul_assoc, I_mul_I, ofReal_neg, mul_neg_one]]
    exact whGPlus_inv_norm_le (-x)

theorem whGPlus_inv_eq_whReciprocal (ω : ℂ) :
    (whGPlus ω)⁻¹ = whReciprocal (-I * ω) := by
  rw [whReciprocal, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

theorem whGPlus_inv_norm_le_upper {ω : ℂ} (h : 0 ≤ ω.im) :
    ‖(whGPlus ω)⁻¹‖ ≤ 1 := by
  rw [whGPlus_inv_eq_whReciprocal]
  exact whGPlus_I_mul_inv_norm_le (s := -I * ω) (by simpa using h)

theorem whGMinus_inv_norm_le_lower {ω : ℂ} (h : ω.im ≤ 0) :
    ‖(whGMinus ω)⁻¹‖ ≤ 1 :=
  whGPlus_inv_norm_le_upper (ω := -ω) (by simpa using h)

theorem analyticAt_whGPlus_inv_upper {ω : ℂ} (h : 0 < ω.im) :
    AnalyticAt ℂ (fun w => (whGPlus w)⁻¹) ω := by
  have hr : 0 < (-I * ω).re := by simpa using h
  simp only [whGPlus_inv_eq_whReciprocal]
  exact (analyticAt_whReciprocal hr.le (fun he => hr.ne' (by simp [he]))).comp
    (f := fun w => -I * w) (by fun_prop)

theorem analyticAt_whGMinus_inv_lower {ω : ℂ} (h : ω.im < 0) :
    AnalyticAt ℂ (fun w => (whGMinus w)⁻¹) ω :=
  (analyticAt_whGPlus_inv_upper (ω := -ω) (by simpa using h)).comp
    (f := fun w => -w) (by fun_prop)

theorem continuousAt_whGPlus_inv_upper {ω : ℂ} (h : 0 ≤ ω.im) :
    ContinuousAt (fun w => (whGPlus w)⁻¹) ω := by
  simp only [whGPlus_inv_eq_whReciprocal]
  exact (continuousAt_whReciprocal (s := -I * ω) (by simpa using h)).comp
    (f := fun w => -I * w) (by fun_prop)

theorem continuousAt_whGMinus_inv_lower {ω : ℂ} (h : ω.im ≤ 0) :
    ContinuousAt (fun w => (whGMinus w)⁻¹) ω :=
  (continuousAt_whGPlus_inv_upper (ω := -ω) (by simpa using h)).comp
    (f := fun w => -w) (by fun_prop)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
