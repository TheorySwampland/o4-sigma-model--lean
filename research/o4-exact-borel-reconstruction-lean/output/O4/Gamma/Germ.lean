module

public import ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Definition
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The O(4) Gamma quotient and its pinned Taylor series

The exponential in `complexKernelGerm` fixes the coupling convention. Its restriction
to the reals agrees exactly with the input, including Lean's totalized division.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Filter Complex
open scoped Topology

noncomputable section

/-- The meromorphic factor R in the contour equation. Values at poles use the
Mathlib convention for Γ. The residues are computed by punctured limits. -/
def gammaRatio (z : ℂ) : ℂ :=
  Gamma (1 - z / 2) * Gamma ((1 + z) / 2) /
    (Gamma (1 + z / 2) * Gamma ((1 - z) / 2))

/-- The complex extension of the real germ in BBV (57). -/
def complexKernelGerm (z : ℂ) : ℂ :=
  exp (2 * (Real.log 2 : ℂ) * z) * gammaRatio z

theorem complexKernelGerm_ofReal (x : ℝ) :
    complexKernelGerm x = (kernelGerm x : ℂ) := by
  simp only [complexKernelGerm, gammaRatio, kernelGerm, ← Gamma_ofReal, ofReal_div,
    ofReal_mul, ofReal_exp, ofReal_sub, ofReal_add, ofReal_one, ofReal_ofNat, mul_div_assoc]

@[simp] theorem gammaRatio_zero : gammaRatio 0 = 1 := by
  have h : Gamma ((1 : ℂ) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  simp only [gammaRatio, zero_div, sub_zero, add_zero, Gamma_one, one_mul, div_self h]

@[simp] theorem complexKernelGerm_zero : complexKernelGerm 0 = 1 := by
  simp [complexKernelGerm]

/-- Reciprocal Γ is entire even at non-positive integers. -/
theorem analyticAt_invGamma (z : ℂ) : AnalyticAt ℂ (fun w => (Gamma w)⁻¹) z :=
  differentiable_one_div_Gamma.analyticAt z

theorem analyticAt_Gamma_of_ne {z : ℂ} (hz : Gamma z ≠ 0) : AnalyticAt ℂ Gamma z := by
  simpa only [inv_inv] using (analyticAt_invGamma z).fun_inv (inv_ne_zero hz)

/-- It suffices to exclude poles in the numerator. In particular the positive
odd integers are ordinary analytic points of the quotient. -/
theorem analyticAt_gammaRatio {z : ℂ} (ha : Gamma (1 - z / 2) ≠ 0)
    (hb : Gamma ((1 + z) / 2) ≠ 0) : AnalyticAt ℂ gammaRatio z := by
  have ha' : AnalyticAt ℂ (fun w => Gamma (1 - w / 2)) z :=
    (analyticAt_Gamma_of_ne ha).comp (f := fun w => 1 - w / 2) (by fun_prop)
  have hb' : AnalyticAt ℂ (fun w => Gamma ((1 + w) / 2)) z :=
    (analyticAt_Gamma_of_ne hb).comp (f := fun w => (1 + w) / 2) (by fun_prop)
  have hc : AnalyticAt ℂ (fun w => (Gamma (1 + w / 2))⁻¹) z :=
    (analyticAt_invGamma _).comp (f := fun w => 1 + w / 2) (by fun_prop)
  have hd : AnalyticAt ℂ (fun w => (Gamma ((1 - w) / 2))⁻¹) z :=
    (analyticAt_invGamma _).comp (f := fun w => (1 - w) / 2) (by fun_prop)
  unfold gammaRatio
  simpa only [div_eq_mul_inv, mul_inv] using
    (ha'.fun_mul hb').fun_mul (hc.fun_mul hd)

/-- The numerical strip used at the origin also contains the diagonal source. -/
theorem analyticAt_gammaRatio_strip {z : ℂ} (h₁ : -1 < z.re) (h₂ : z.re < 2) :
    AnalyticAt ℂ gammaRatio z := by
  apply analyticAt_gammaRatio <;> apply Gamma_ne_zero_of_re_pos <;> simp <;> linarith

theorem analyticAt_gammaRatio_off_real {z : ℂ} (hz : z.im ≠ 0) :
    AnalyticAt ℂ gammaRatio z := by
  apply analyticAt_gammaRatio <;> apply Gamma_ne_zero <;> intro n h
  all_goals
    have hi := congrArg Complex.im h
    simp at hi
    apply hz
    linarith

theorem analyticAt_complexKernelGerm {z : ℂ} (h : AnalyticAt ℂ gammaRatio z) :
    AnalyticAt ℂ complexKernelGerm z :=
  AnalyticAt.fun_mul (by fun_prop) h

theorem analyticAt_complexKernelGerm_ball {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ complexKernelGerm z := by
  have h := abs_lt.mp ((abs_re_le_norm z).trans_lt hz)
  exact analyticAt_complexKernelGerm (analyticAt_gammaRatio_strip h.1 (by linarith [h.2]))

/-- Iterating restriction of derivatives along the real line. The codomain
restriction is justified at every step by equality of germs near the point. -/
theorem iteratedDeriv_ofReal_of_analytic {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, F t = (f t : ℂ)) (n : ℕ) (x : ℝ) (hx : AnalyticAt ℂ F x) :
    iteratedDeriv n F x = ((iteratedDeriv n f x : ℝ) : ℂ) ∧
      AnalyticAt ℂ (iteratedDeriv n F) x := by
  induction n generalizing x with
  | zero => simpa only [iteratedDeriv_zero] using And.intro (hf x) hx
  | succ n ih =>
    have ht : ∀ᶠ y : ℝ in 𝓝 x, AnalyticAt ℂ F (y : ℂ) :=
      (continuous_ofReal.tendsto x).eventually hx.eventually_analyticAt
    have he : (fun y : ℝ => iteratedDeriv n F (y : ℂ)) =ᶠ[𝓝 x]
        (fun y => ((iteratedDeriv n f y : ℝ) : ℂ)) :=
      ht.mono fun y hy => (ih y hy).1
    have hD := (ih x hx).2.differentiableAt.hasDerivAt
    have hR : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n F) x).re x :=
      hD.real_of_complex.congr_of_eventuallyEq (by
        filter_upwards [he] with y hy
        change iteratedDeriv n f y = (iteratedDeriv n F (y : ℂ)).re
        rw [hy, ofReal_re])
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact ⟨(hD.comp_ofReal.congr_of_eventuallyEq he.symm).unique
      hR.differentiableAt.hasDerivAt.ofReal_comp, (ih x hx).2.deriv⟩

theorem kernelCoeff_eq_complex (n : ℕ) :
    (kernelCoeff n : ℂ) = iteratedDeriv n complexKernelGerm 0 / (n.factorial : ℂ) := by
  have ha : AnalyticAt ℂ complexKernelGerm ((0 : ℝ) : ℂ) :=
    analyticAt_complexKernelGerm_ball (by simp)
  have h := (iteratedDeriv_ofReal_of_analytic complexKernelGerm_ofReal n 0 ha).1
  simp only [ofReal_zero] at h
  rw [kernelCoeff, ofReal_div, ofReal_natCast, h]

theorem kernelCoeff_initial : kernelCoeff 0 = 1 := by
  apply ofReal_inj.mp
  simp [kernelCoeff_eq_complex]

/-- Identification of every coefficient, with convergence on the unit disc. -/
theorem hasSum_complexKernelGerm {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (kernelCoeff n : ℂ) * z ^ n) (complexKernelGerm z) := by
  have h : DifferentiableOn ℂ complexKernelGerm (Metric.ball 0 1) := by
    intro w hw
    exact (analyticAt_complexKernelGerm_ball (by simpa using hw)).differentiableAt.differentiableWithinAt
  refine (Complex.hasSum_taylorSeries_on_ball h (z := z) (by simpa using hz)).congr_fun ?_
  intro n
  rw [kernelCoeff_eq_complex, sub_zero, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
