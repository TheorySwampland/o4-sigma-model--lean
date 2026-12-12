module

public import O4.Carleman.Schur
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exponential weights and polynomial moments

BBV (57) uses multiplication by \(x^j e^{-x/2}\) and the same function as a
source. The multiplier and source norms are both bounded by \(2^j j!\).
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

open scoped ENNReal

section
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Pointwise multiplication on the half-line as a bounded map from \(L^∞\) to operators. -/
def multiplication : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  (ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2

theorem multiplication_apply (w : Lp 𝕜 ∞ μ) (f : Lp 𝕜 2 μ) :
    ∀ᵐ x ∂μ, multiplication w f x = w x * f x :=
  (ContinuousLinearMap.mul 𝕜 𝕜).coeFn_holder (r := 2) w f

/-- Multiplication by a bounded measurable function. -/
def multiply {w : ℝ → 𝕜} (hw : MemLp w ∞ μ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  multiplication (hw.toLp w)

theorem multiply_apply {w : ℝ → 𝕜} (hw : MemLp w ∞ μ) (f : Lp 𝕜 2 μ) :
    ∀ᵐ x ∂μ, multiply hw f x = w x * f x := by
  filter_upwards [multiplication_apply (hw.toLp w) f, hw.coeFn_toLp] with x hx hw'
  exact hx.trans (congrArg (· * f x) hw')

theorem multiply_bound {w : ℝ → 𝕜} (hw : MemLp w ∞ μ) {C : ℝ} (hc : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f : Lp 𝕜 2 μ) : ‖multiply hw f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_apply hw f, hc] with x hx h
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- Bilinear, without conjugation, even over the complex numbers. -/
def pairing : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ 2 2

theorem pairing_apply (f g : Lp 𝕜 2 μ) : pairing f g = ∫ x, f x * g x ∂μ :=
  (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing_eq_integral f g

end

theorem multiply_symmetric {w : ℝ → ℝ} (hw : MemLp w ∞ μ) (f g : H) :
    ⟪multiply hw f, g⟫ = ⟪f, multiply hw g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multiply_apply hw f, multiply_apply hw g] with x hx hy
  rw [Real.inner_apply, Real.inner_apply, hx, hy]
  ring

/-- The polynomial times exponential in the weighted coefficient function. -/
def moment (j : ℕ) (x : ℝ) : ℝ := exp (-x / 2) * x ^ j

theorem moment_bound (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖moment j x‖ ≤ 2 ^ j * j.factorial := by
  rw [moment, Real.norm_of_nonneg (by positivity), neg_div, Real.exp_neg, inv_mul_eq_div,
    div_le_iff₀ (Real.exp_pos _)]
  have h := Real.pow_div_factorial_le_exp (x / 2) (by positivity) j
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  linarith only [h]

theorem memLp_top_moment (j : ℕ) : MemLp (moment j) ∞ μ :=
  memLp_top_of_bound (by unfold moment; fun_prop) _ (ae_pos.mono fun _ hx => moment_bound j hx)

/-- Multiplication by the damped monomial of order \(j\). -/
def damp (j : ℕ) : H →L[ℝ] H := multiply (memLp_top_moment j)

theorem damp_apply (j : ℕ) (f : H) : ∀ᵐ x ∂μ, damp j f x = moment j x * f x :=
  multiply_apply (memLp_top_moment j) f

theorem damp_bound (j : ℕ) (f : H) : ‖damp j f‖ ≤ (2 ^ j * j.factorial) * ‖f‖ :=
  multiply_bound (memLp_top_moment j) (ae_pos.mono fun _ hx => moment_bound j hx) f

theorem damp_zero_bound (f : H) : ‖damp 0 f‖ ≤ ‖f‖ := by simpa using damp_bound 0 f

theorem damp_symmetric (j : ℕ) (f g : H) : ⟪damp j f, g⟫ = ⟪f, damp j g⟫ :=
  multiply_symmetric (memLp_top_moment j) f g

theorem integral_moment_sq (j : ℕ) :
    (∫ x, moment j x ^ 2 ∂μ) = ((2 * j).factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [add_sub_cancel_right, Real.rpow_natCast, moment, mul_pow, sq (Real.exp _),
    ← Real.exp_add, show -x / 2 + -x / 2 = -x by ring, ← pow_mul, Nat.mul_comm j 2]

theorem memLp_moment (j : ℕ) : MemLp (moment j) 2 μ := by
  refine (memLp_two_iff_integrable_sq (by unfold moment; fun_prop)).2 ?_
  exact Integrable.of_integral_ne_zero (by rw [integral_moment_sq]; positivity)

/-- The source monomial as an \(L^2\) element. -/
def vector (j : ℕ) : H := (memLp_moment j).toLp _

theorem vector_apply (j : ℕ) : ⇑(vector j) =ᵐ[μ] moment j := (memLp_moment j).coeFn_toLp

theorem vector_norm_sq (j : ℕ) : ‖vector j‖ ^ 2 = ((2 * j).factorial : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_moment_sq]
  refine integral_congr_ae ?_
  filter_upwards [vector_apply j] with x hx
  rw [Real.inner_apply, hx, sq]

theorem factorial_double_bound (j : ℕ) :
    ((2 * j).factorial : ℝ) ≤ (2 ^ j * (j.factorial : ℝ)) ^ 2 := by
  have h : (2 * j).factorial ≤ 4 ^ j * j.factorial * j.factorial := by
    rw [two_mul, ← Nat.add_choose_mul_factorial_mul_factorial]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using Nat.centralBinom_le_four_pow j))
  have h' : ((2 * j).factorial : ℝ) ≤ 4 ^ j * (j.factorial : ℝ) * j.factorial := by exact_mod_cast h
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, sq, ← mul_assoc]
  exact h'

theorem vector_bound (j : ℕ) : ‖vector j‖ ≤ 2 ^ j * j.factorial := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [vector_norm_sq]
  exact factorial_double_bound j

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
