module

public import O4.Gamma.Sector
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
    exact h0 (Complex.ext (by rw [zero_re, h]) (by rw [zero_im, hi]))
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

private lemma balance_right :
    ∃ M > (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re →
      ‖halfGammaBalance ((1 + s) / 2)‖ ≤ M ∧ ‖(halfGammaBalance ((1 + s) / 2))⁻¹‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := halfGammaBalance_sector (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
  exact ⟨M, hM, fun s hs => h s (by rw [sub_half]; exact abs_arg_le_pi_div_two_iff.mpr hs)⟩

/-- Quantitative singularity order for the forward transform at frequency zero. -/
theorem whGPlus_I_mul_norm_bound :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re →
      ‖whGPlus (I * s)‖ ≤ C * (1 + ‖s‖ ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨M, hM, h⟩ := balance_right
  refine ⟨Real.sqrt M, by positivity, fun s hs => ?_⟩
  have hz : s ≠ -1 := by intro he; norm_num [he] at hs
  have hpow : (‖s‖ ^ (-(1 : ℝ) / 2)) ^ 2 = ‖s‖⁻¹ := by
    rw [← Real.rpow_mul_natCast (norm_nonneg s),
      show -(1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have ht : ‖s‖⁻¹ * ‖1 + s‖ ≤ (1 + ‖s‖ ^ (-(1 : ℝ) / 2)) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le (1 : ℂ) s) (by positivity : 0 ≤ ‖s‖⁻¹)).trans ?_
    rw [norm_one, mul_add, mul_one, add_sq, hpow]
    linarith [inv_mul_le_one (a := ‖s‖), show 0 ≤ ‖s‖ ^ (-(1 : ℝ) / 2) by positivity]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), whGPlus_I_mul_norm, mul_pow, hpow,
    norm_whH_sq_balance hz, ← mul_assoc, mul_pow, Real.sq_sqrt hM.le, mul_comm M]
  exact mul_le_mul ht (h s hs).2 (norm_nonneg _) (sq_nonneg _)

theorem whReciprocal_bounded :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re → ‖whReciprocal s‖ ≤ C := by
  obtain ⟨M, hM, h⟩ := balance_right
  refine ⟨Real.sqrt M, by positivity, fun s hs => ?_⟩
  have hz : s ≠ -1 := by intro he; norm_num [he] at hs
  have ht : ‖s‖ ≤ ‖1 + s‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply, add_re, add_im, one_re, one_im]
    linarith
  rw [Real.le_sqrt (norm_nonneg _) hM.le, whReciprocal_eq, norm_mul, mul_pow, ← norm_pow,
    ← cpow_mul_ofNat, show (1 : ℂ) / 2 * 2 = 1 by norm_num, cpow_one, norm_whH_inv_sq_balance hz,
    ← mul_assoc]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mul_inv_le_one_of_le₀ ht (norm_nonneg _))).trans
    (h s hs).1

theorem whReciprocal_diffContOnCl :
    DiffContOnCl ℂ whReciprocal {s : ℂ | 0 < s.re} := by
  constructor
  · intro s hs
    have hs' : 0 < s.re := hs
    have h₀ : s ≠ 0 := fun h => hs'.ne' (by simp [h])
    exact (analyticAt_whReciprocal hs'.le h₀).differentiableAt.differentiableWithinAt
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
