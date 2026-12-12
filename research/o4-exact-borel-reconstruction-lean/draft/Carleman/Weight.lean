module

public import O4.Carleman.Damping
public import O4.Carleman.AnalyticLp
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The monomials on a complex ray

The same monomials occur in the multiplier of the integral kernel, in the
source and in the output pairing. We keep the order dependence explicit in
both the essential supremum and the Hilbert norm.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Real ENNReal

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- The unscaled power times the rotated damping. -/
def rawMoment (z : ℂ) (j : ℕ) (x : ℝ) : ℂ := attenuation z x * (x : ℂ) ^ j

/-- The actual monomial in the rotated variable. -/
def rotatedMoment (z : ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  attenuation z x * (z * (x : ℂ)) ^ j

theorem rotatedMoment_eq (z : ℂ) (j : ℕ) (x : ℝ) :
    rotatedMoment z j x = z ^ j * rawMoment z j x := by
  rw [rotatedMoment, rawMoment, mul_pow]
  ring

theorem rawMoment_measurable (z : ℂ) (j : ℕ) : AEStronglyMeasurable (rawMoment z j) μ := by
  unfold rawMoment attenuation
  fun_prop

theorem norm_rawMoment (z : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖rawMoment z j x‖ = Real.exp (-z.re * (x / 2)) * x ^ j := by
  rw [rawMoment, norm_mul, norm_attenuation, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hx.le]

theorem rawMoment_bound {z : ℂ} (hz : 0 < z.re) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖rawMoment z j x‖ ≤ (2 / z.re) ^ j * j.factorial := by
  have h := moment_bound j (mul_pos hz hx)
  rw [moment, Real.norm_of_nonneg (by positivity), mul_pow] at h
  rw [norm_rawMoment _ _ hx, div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos hz j), show -z.re * (x / 2) = -(z.re * x) / 2 by ring]
  convert h using 1
  ring

theorem integral_rawMoment_sq {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    (∫ x, ‖rawMoment z j x‖ ^ 2 ∂μ) =
      (1 / z.re) ^ (2 * j + 1) * ((2*j).factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := ((2*j : ℕ) : ℝ) + 1) (by positivity) hz
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_add_one, Real.rpow_natCast] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [ae_pos] with x hx
  rw [norm_rawMoment _ _ hx, mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -z.re * (x / 2) + -z.re * (x / 2) = -(z.re*x) by ring,
    Real.rpow_natCast, ← pow_mul, Nat.mul_comm j 2, mul_comm]

theorem memLp_rawMoment {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    MemLp (rawMoment z j) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm (rawMoment_measurable z j)).2 ?_
  exact Integrable.of_integral_ne_zero (by rw [integral_rawMoment_sq hz]; positivity)

theorem memLp_top_rawMoment {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    MemLp (rawMoment z j) ∞ μ :=
  memLp_top_of_bound (rawMoment_measurable z j) _ (ae_pos.mono fun _ hx => rawMoment_bound hz j hx)

/-- Common realization in the two spaces used in the operator equation. -/
def rawLp (p : ℝ≥0∞) (j : ℕ) (z : ℂ) : Lp ℂ p μ := by
  classical
  exact if h : 0 < z.re ∧ MemLp (rawMoment z j) p μ then h.2.toLp _ else 0

theorem rawLp_apply {p : ℝ≥0∞} (hp : p = 2 ∨ p = ∞) {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ⇑(rawLp p j z) =ᵐ[μ] rawMoment z j := by
  have h : MemLp (rawMoment z j) p μ := by
    rcases hp with rfl | rfl
    · exact memLp_rawMoment hz j
    · exact memLp_top_rawMoment hz j
  rw [rawLp, dite_eq_left (show 0 < z.re ∧ MemLp (rawMoment z j) p μ from ⟨hz, h⟩)]
  exact h.coeFn_toLp

theorem rawLp_norm_sq {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ‖rawLp 2 j z‖ ^ 2 = (1 / z.re) ^ (2 * j + 1) * ((2*j).factorial : ℝ) := by
  rw [complex_norm_sq, ← integral_rawMoment_sq hz]
  refine integral_congr_ae ?_
  filter_upwards [rawLp_apply (Or.inl rfl) hz j] with x hx
  rw [hx]

theorem rawLp_bound {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ‖rawLp 2 j z‖ ≤ √(1 / z.re) * ((2 / z.re) ^ j * j.factorial) := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [rawLp_norm_sq hz]
  calc
    _ ≤ (1 / z.re) ^ (2 * j + 1) * (2 ^ j * (j.factorial : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (factorial_double_bound j) (by positivity)
    _ = _ := by
      rw [mul_pow (√(1 / z.re)), Real.sq_sqrt (by positivity), pow_succ, Nat.mul_comm 2 j,
        pow_mul, show 2 / z.re = 2 * (1 / z.re) by ring, mul_pow (2 : ℝ)]
      ring

/-- The order-\(j\) vector on the rotated axis. -/
def rotatedVector (z : ℂ) (j : ℕ) : HC := z ^ j • rawLp 2 j z

/-- The order-\(j\) bounded multiplier on the rotated axis. -/
def rotatedDamp (z : ℂ) (j : ℕ) : HC →L[ℂ] HC := multiplication (z ^ j • rawLp ∞ j z)

theorem rotatedVector_apply {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ⇑(rotatedVector z j) =ᵐ[μ] rotatedMoment z j := by
  unfold rotatedVector
  filter_upwards [Lp.coeFn_smul (z ^ j) (rawLp 2 j z),
    rawLp_apply (Or.inl rfl) hz j] with x hx hf
  rw [hx, Pi.smul_apply, smul_eq_mul, hf, rotatedMoment_eq]

theorem rotatedDamp_apply {z : ℂ} (hz : 0 < z.re) (j : ℕ) (f : HC) :
    ∀ᵐ x ∂μ, rotatedDamp z j f x = rotatedMoment z j x * f x := by
  unfold rotatedDamp
  filter_upwards [multiplication_apply (z ^ j • rawLp ∞ j z) f,
    Lp.coeFn_smul (z ^ j) (rawLp ∞ j z), rawLp_apply (Or.inr rfl) hz j] with x hm hx hf
  rw [hm, hx, Pi.smul_apply, smul_eq_mul, hf, rotatedMoment_eq]

theorem rotatedDamp_zero (z : ℂ) : rotatedDamp z 0 = complexDamp z := by
  by_cases hz : 0 < z.re
  · apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [rotatedDamp_apply hz 0 f, complexDamp_apply hz f] with x hx hy
    rw [hx, hy, rotatedMoment, pow_zero, mul_one]
  · simp [rotatedDamp, rawLp, complexDamp, hz]

theorem rotatedMoment_bound {z : ℂ} (hz : 0 < z.re) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖rotatedMoment z j x‖ ≤ (2 * ‖z‖ / z.re) ^ j * j.factorial := by
  rw [rotatedMoment_eq, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (rawMoment_bound hz j hx) (by positivity : 0 ≤ ‖z‖ ^ j)).trans_eq ?_
  rw [show 2 * ‖z‖ / z.re = ‖z‖ * (2 / z.re) by ring, mul_pow, mul_assoc]

theorem norm_rotatedDamp {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ‖rotatedDamp z j‖ ≤ (2 * ‖z‖ / z.re) ^ j * j.factorial := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ae_pos, rotatedDamp_apply hz j f] with x hx hf
  rw [hf, norm_mul]
  exact mul_le_mul_of_nonneg_right (rotatedMoment_bound hz j hx) (norm_nonneg _)

theorem norm_rotatedVector {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ‖rotatedVector z j‖ ≤ √(1 / z.re) * ((2 * ‖z‖ / z.re) ^ j * j.factorial) := by
  rw [rotatedVector, norm_smul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (rawLp_bound hz j) (by positivity : 0 ≤ ‖z‖ ^ j)).trans_eq ?_
  rw [show 2 * ‖z‖ / z.re = ‖z‖ * (2 / z.re) by ring, mul_pow]
  ring

theorem analyticAt_rawLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 2 ∨ p = ∞)
    {z : ℂ} (hz : 0 < z.re) (j : ℕ) : AnalyticAt ℂ (rawLp p j) z := by
  let v := ((z.re / 2 : ℝ) : ℂ)
  have hv : 0 < v.re := half_pos hz
  have hm : MemLp (rawMoment v j) p μ := by
    rcases hp with rfl | rfl
    · exact memLp_rawMoment hv j
    · exact memLp_top_rawMoment hv j
  have hre (w : ℂ) (hw : w ∈ Metric.ball z (z.re / 2)) : v.re < w.re := by
    rw [Metric.mem_ball, dist_eq_norm_sub] at hw
    have h := (abs_lt.mp ((Complex.abs_re_le_norm (w-z)).trans_lt hw)).1
    rw [Complex.sub_re] at h
    change z.re / 2 < w.re
    linarith
  refine analyticAt_lp_of_bound (f := fun w => rawMoment w j) (half_pos hz) hm.norm ?_ ?_ ?_
  · exact fun w hw => rawLp_apply hp (hv.trans (hre w hw)) j
  · refine ae_of_all μ ?_
    intro x
    unfold rawMoment attenuation
    fun_prop
  · filter_upwards [ae_pos] with x hx w hw
    rw [norm_rawMoment _ _ hx, norm_rawMoment _ _ hx]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hre w hw).le)
        (by positivity))) (by positivity)

theorem analyticAt_rotatedVector {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    AnalyticAt ℂ (fun w => rotatedVector w j) z :=
  (analyticAt_id.fun_pow j).fun_smul (analyticAt_rawLp (Or.inl rfl) hz j)

theorem analyticAt_rotatedDamp {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    AnalyticAt ℂ (fun w => rotatedDamp w j) z :=
  ((multiplication (𝕜 := ℂ)).analyticAt _).comp
    ((analyticAt_id.fun_pow j).fun_smul (analyticAt_rawLp (Or.inr rfl) hz j))

theorem analyticAt_complexDamp {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ complexDamp z := by
  simpa only [rotatedDamp_zero] using analyticAt_rotatedDamp hz 0

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
