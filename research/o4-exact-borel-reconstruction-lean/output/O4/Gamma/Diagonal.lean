module

public import O4.Gamma.Germ
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
# Coinciding source and output labels

BBV's scalar source term has a simple zero at the physical label. We remove
the apparent pole algebraically before differentiating. This computation fixes
the sign of the bulk contribution independently of the Fredholm equation.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Filter
open scoped Topology

noncomputable section

/-- R(z)/(1-z) continued through the source label 1. -/
def regularSource (z : ℂ) : ℂ :=
  Gamma (1 - z / 2) * Gamma ((1 + z) / 2) /
    (2 * Gamma (1 + z / 2) * Gamma ((1 - z) / 2 + 1))

theorem gammaRatio_eq_mul_regularSource (z : ℂ) :
    gammaRatio z = (1 - z) * regularSource z := by
  simp only [gammaRatio, regularSource, div_eq_mul_inv, mul_inv]
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((1 - z) * 2⁻¹)]
  ring

theorem regularSource_eq_div {z : ℂ} (hz : z ≠ 1) :
    regularSource z = gammaRatio z / (1 - z) := by
  rw [gammaRatio_eq_mul_regularSource, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz.symm)]

theorem analyticAt_regularSource {z : ℂ} (ha : Gamma (1 - z / 2) ≠ 0)
    (hb : Gamma ((1 + z) / 2) ≠ 0) : AnalyticAt ℂ regularSource z := by
  have ha' : AnalyticAt ℂ (fun w => Gamma (1 - w / 2)) z :=
    (analyticAt_Gamma_of_ne ha).comp (f := fun w => 1 - w / 2) (by fun_prop)
  have hb' : AnalyticAt ℂ (fun w => Gamma ((1 + w) / 2)) z :=
    (analyticAt_Gamma_of_ne hb).comp (f := fun w => (1 + w) / 2) (by fun_prop)
  have hc : AnalyticAt ℂ (fun w => (Gamma (1 + w / 2))⁻¹) z :=
    (analyticAt_invGamma _).comp (f := fun w => 1 + w / 2) (by fun_prop)
  have hd : AnalyticAt ℂ (fun w => (Gamma ((1 - w) / 2 + 1))⁻¹) z :=
    (analyticAt_invGamma _).comp (f := fun w => (1 - w) / 2 + 1) (by fun_prop)
  unfold regularSource
  simpa only [div_eq_mul_inv, mul_inv] using (ha'.fun_mul hb').fun_mul
    ((analyticAt_const (v := (2 : ℂ)⁻¹) |>.fun_mul hc).fun_mul hd)

theorem analyticAt_regularSource_one : AnalyticAt ℂ regularSource 1 := by
  apply analyticAt_regularSource <;> apply Gamma_ne_zero_of_re_pos <;> norm_num

@[simp] theorem regularSource_one : regularSource 1 = 1 := by
  have h : Gamma ((1 : ℂ) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [regularSource, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
      show ((1 : ℂ) + 1) / 2 = 1 by norm_num, sub_self, zero_div, zero_add,
      add_comm (1 : ℂ) (1 / 2), Gamma_add_one _ (by norm_num), Gamma_one]
  field_simp

@[simp] theorem gammaRatio_one : gammaRatio 1 = 0 := by
  rw [gammaRatio_eq_mul_regularSource, sub_self, zero_mul]

theorem hasDerivAt_gammaRatio_one : HasDerivAt gammaRatio (-1) 1 := by
  rw [show gammaRatio = (fun z => (1 - z) * regularSource z) from
    funext gammaRatio_eq_mul_regularSource]
  simpa using ((hasDerivAt_id' (1 : ℂ)).const_sub 1).fun_mul
    analyticAt_regularSource_one.differentiableAt.hasDerivAt

@[simp] theorem deriv_gammaRatio_one : deriv gammaRatio 1 = -1 :=
  hasDerivAt_gammaRatio_one.deriv

/-- The source residue d_α in the upper-side prescription. -/
def sourceResidue (B : ℝ) (z : ℂ) : ℂ :=
  -I * gammaRatio z * exp (-2 * (B : ℂ) * z)

@[simp] theorem sourceResidue_one (B : ℝ) : sourceResidue B 1 = 0 := by
  simp [sourceResidue]

theorem hasDerivAt_sourceResidue_one (B : ℝ) :
    HasDerivAt (sourceResidue B) (I * (nu B : ℂ)) 1 := by
  unfold sourceResidue
  simpa [nu, ofReal_exp] using (hasDerivAt_gammaRatio_one.const_mul (-I)).fun_mul
    ((hasDerivAt_id' (1 : ℂ)).const_mul (-2 * (B : ℂ))).cexp

/-- The full coinciding-label correction, including both terms multiplied by
the zero source. The two regularized finite values need no further properties. -/
theorem diagonal_bulk (B : ℝ) (u v : ℂ) :
    2 * (-deriv (sourceResidue B) 1 + 2 * sourceResidue B 1 * u +
      (sourceResidue B 1) ^ 2 * v) = -2 * I * (nu B : ℂ) := by
  rw [(hasDerivAt_sourceResidue_one B).deriv, sourceResidue_one]
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
