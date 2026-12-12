module

public import O4.Carleman.Basis
public import O4.Carleman.Weight
public import O4.Carleman.ComplexLaplace
public import O4.Gevrey.Equation
public import O4.Gamma.Germ
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The coefficient equation on a rotated half-line

For fixed complex \(z\) with \(\Re z>0\), use the variable \(y=z x\).
The leading term is inverted by the uniform accretive estimate. Every
coefficient and hence every fixed output coefficient is analytic in \(z\).
No analytic assumptions on the unexpanded Gamma quotient enter here.
-/

@[expose] public section
open MeasureTheory Filter Set Finset
open scoped Topology Ring Real

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- Coefficient of the integral part of the equation after rotation by \(z\). -/
def rotatedKernel (z : ℂ) (j : ℕ) : HC →L[ℂ] HC :=
  (kernelCoeff j : ℂ) • (complexDamp z * complexOperator * rotatedDamp z j)

/-- Coefficient of the equation including the identity at degree zero. -/
def rotatedOperator (z : ℂ) (j : ℕ) : HC →L[ℂ] HC :=
  (if j = 0 then 1 else 0) + rotatedKernel z j

/-- Coefficient of the damped rational source. -/
def rotatedSource (z : ℂ) (a m : ℕ) : HC :=
  ((index a : ℂ) ^ (m+1))⁻¹ • rotatedVector z m

/-- Coefficient of the output vector. The ray Jacobian \(z\) is external. -/
def rotatedOutput (z : ℂ) (b n : ℕ) : HC :=
  ∑ j ∈ range (n+1),
    ((kernelCoeff j : ℂ) / ((π : ℂ) * (index b : ℂ) ^ (n-j+1))) • rotatedVector z n

theorem rotatedOperator_zero (z : ℂ) :
    rotatedOperator z 0 = 1 + complexDamp z * complexOperator * complexDamp z := by
  simp [rotatedOperator, rotatedKernel, rotatedDamp_zero, kernelCoeff_initial]

theorem rotatedOperator_unit {z : ℂ} (hz : 0 < z.re) : IsUnit (rotatedOperator z 0) := by
  rw [rotatedOperator_zero]
  exact leading_complex_unit hz

theorem rotatedOperator_bound {ε K : ℝ} {z : ℂ}
    (hε : 0 < ε) (hz : ε ≤ z.re) (hi : |z.im| ≤ K) (f : HC) :
    ‖f‖ ≤ (1 + (1 - loss ε K)⁻¹) * ‖rotatedOperator z 0 f‖ := by
  let T := rotatedOperator z 0
  have hT : IsUnit T ∧ ‖T⁻¹ʳ‖ ≤ 1 + (1 - loss ε K)⁻¹ := by
    unfold T
    rw [rotatedOperator_zero]
    exact leading_complex_bound hε hz hi
  have h : T⁻¹ʳ (T f) = f :=
    congrArg (fun A : HC →L[ℂ] HC => A f) (Ring.inverse_mul_cancel _ hT.1)
  calc
    _ = ‖T⁻¹ʳ (T f)‖ := congrArg norm h.symm
    _ ≤ ‖T⁻¹ʳ‖ * ‖T f‖ := (T⁻¹ʳ).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right hT.2 (norm_nonneg _)

theorem solves_of_triangular {T : ℕ → HC →L[ℂ] HC} {f g : ℕ → HC}
    (h : ∀ m, T 0 (f m) = g m - ∑ j ∈ range m, T (j+1) (f (m-(j+1)))) :
    O4.Gevrey.Solves T g f := by
  intro m
  have he : (∑ i ∈ range (m+1), T (m-i) (f i)) =
      ∑ j ∈ range (m+1), T j (f (m-j)) := by
    rw [← sum_range_reflect (fun i => T (m-i) (f i)) (m+1)]
    refine sum_congr rfl ?_
    intro j hj
    have := Finset.mem_range.mp hj
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega : j ≤ m)]
  rw [he, sum_range_succ', Nat.sub_zero, h m]
  abel

/-- All coefficients of the rotated basis, using the same leading inverse. -/
def rotatedBasis (z : ℂ) (a : ℕ) : ℕ → HC :=
  if hz : 0 < z.re then
    solve (ContinuousLinearEquiv.ofUnit (rotatedOperator_unit hz).unit).toEquiv
      (fun j => rotatedOperator z j) (rotatedSource z a)
  else 0

theorem rotatedBasis_solves {z : ℂ} (hz : 0 < z.re) (a : ℕ) :
    O4.Gevrey.Solves (rotatedOperator z) (rotatedSource z a) (rotatedBasis z a) := by
  rw [rotatedBasis, dite_eq_left hz]
  apply solves_of_triangular
  exact solve_eq (ContinuousLinearEquiv.ofUnit (rotatedOperator_unit hz).unit).toEquiv
    (fun j => rotatedOperator z j) (rotatedSource z a)

theorem rotatedBasis_unique {z : ℂ} (hz : 0 < z.re) {a : ℕ} {f : ℕ → HC}
    (h : O4.Gevrey.Solves (rotatedOperator z) (rotatedSource z a) f) :
    f = rotatedBasis z a :=
  h.unique (rotatedBasis_solves hz a)
    (ContinuousLinearEquiv.ofUnit (rotatedOperator_unit hz).unit).injective

theorem rotatedBasis_eq {z : ℂ} (hz : 0 < z.re) (a n : ℕ) :
    rotatedBasis z a n = (rotatedOperator z 0)⁻¹ʳ
      (rotatedSource z a n -
        ∑ i ∈ range n, rotatedOperator z (n-i) (rotatedBasis z a i)) := by
  rw [← (rotatedBasis_solves hz a).leading n]
  exact (congrArg (fun A : HC →L[ℂ] HC => A (rotatedBasis z a n))
    (Ring.inverse_mul_cancel _ (rotatedOperator_unit hz))).symm

theorem norm_rotatedKernel {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    ‖rotatedKernel z j‖ ≤ |kernelCoeff j| * ((2 * ‖z‖ / z.re) ^ j * j.factorial) := by
  rw [rotatedKernel, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h : ‖complexDamp z * complexOperator‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) norm_complexOperator).trans
      (norm_complexDamp hz))
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_rotatedDamp hz j))) (abs_nonneg _)

theorem norm_rotatedSource {z : ℂ} (hz : 0 < z.re) (a m : ℕ) :
    ‖rotatedSource z a m‖ ≤ √(1 / z.re) * ((2 * ‖z‖ / z.re) ^ m * m.factorial) := by
  rw [rotatedSource, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_abs_index a)))).trans (norm_rotatedVector hz m)

theorem norm_rotatedOutput {z : ℂ} (hz : 0 < z.re) (b n : ℕ) :
    ‖rotatedOutput z b n‖ ≤ (∑ j ∈ range (n+1), |kernelCoeff j| / π) *
      (√(1 / z.re) * ((2 * ‖z‖ / z.re) ^ n * n.factorial)) := by
  rw [rotatedOutput, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have h : π ≤ π * |index b| ^ (n-j+1) :=
    le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ (one_le_abs_index b))
  exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) Real.pi_pos h)
    (norm_rotatedVector hz n) (norm_nonneg _) (by positivity)

theorem norm_rotatedOperator {z : ℂ} (hz : 0 < z.re)
    {C : ℝ} (_hC : 0 ≤ C) (hc : ∀ j : ℕ, |kernelCoeff j| ≤ C * 2 ^ j) (n : ℕ) :
    ‖rotatedOperator z n‖ ≤ (1 + C) * (4 * ‖z‖ / z.re) ^ n * n.factorial := by
  have hk : ‖rotatedKernel z n‖ ≤ C * (4 * ‖z‖ / z.re) ^ n * n.factorial := by
    refine (norm_rotatedKernel hz n).trans ((mul_le_mul_of_nonneg_right (hc n)
      (by positivity : 0 ≤ (2 * ‖z‖ / z.re) ^ n * n.factorial)).trans_eq ?_)
    rw [show 4 * ‖z‖ / z.re = 2 * (2 * ‖z‖ / z.re) by ring, mul_pow]
    ring
  rw [rotatedOperator]
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl]
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] using
      (norm_add_le (1 : HC →L[ℂ] HC) (rotatedKernel z 0)).trans
        (add_le_add (show ‖(1 : HC →L[ℂ] HC)‖ ≤ 1 from ContinuousLinearMap.norm_id_le) hk)
  · rw [ite_eq_right hn, zero_add]
    exact hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity))

theorem rotatedBasis_bound {z : ℂ} {ε K C : ℝ} (hε : 0 < ε) (hz : ε ≤ z.re)
    (hi : |z.im| ≤ K) (hC : 0 ≤ C) (hc : ∀ j : ℕ, |kernelCoeff j| ≤ C * 2 ^ j)
    (a n : ℕ) :
    let D := 1 + (1 - loss ε K)⁻¹
    let M := 4 * ‖z‖ / z.re
    ‖rotatedBasis z a n‖ ≤ D * √(1 / z.re) * (D * (1 + C) * M + M) ^ n * n.factorial := by
  have hr := hε.trans_le hz
  have hq := sub_pos.mpr (loss_lt_one hε ((abs_nonneg _).trans hi))
  have hb (m : ℕ) : ‖rotatedSource z a m‖ ≤ √(1 / z.re) * (4 * ‖z‖ / z.re) ^ m *
      (m.factorial : ℝ) := by
    refine (norm_rotatedSource hr a m).trans ?_
    rw [mul_assoc (√(1 / z.re))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (norm_nonneg _)) hr.le) m)
      (by positivity)) (by positivity)
  exact (rotatedBasis_solves hr a).coeff_bound
    (A := 1+C) (B := √(1 / z.re)) (K := 1 + (1 - loss ε K)⁻¹) (M := 4 * ‖z‖ / z.re)
    (by positivity) (by positivity) (by positivity) (by positivity) (rotatedOperator_bound hε hz hi)
    (norm_rotatedOperator hr hC hc) hb n

theorem analyticAt_rotatedKernel {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    AnalyticAt ℂ (fun w => rotatedKernel w j) z := by
  unfold rotatedKernel
  exact analyticAt_const.fun_smul (((analyticAt_complexDamp hz).fun_mul analyticAt_const).fun_mul
    (analyticAt_rotatedDamp hz j))

theorem analyticAt_rotatedOperator {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    AnalyticAt ℂ (fun w => rotatedOperator w j) z :=
  analyticAt_const.fun_add (analyticAt_rotatedKernel hz j)

theorem analyticAt_rotatedSource {z : ℂ} (hz : 0 < z.re) (a m : ℕ) :
    AnalyticAt ℂ (fun w => rotatedSource w a m) z :=
  analyticAt_const.fun_smul (analyticAt_rotatedVector hz m)

theorem analyticAt_rotatedOutput {z : ℂ} (hz : 0 < z.re) (b n : ℕ) :
    AnalyticAt ℂ (fun w => rotatedOutput w b n) z := by
  unfold rotatedOutput
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.fun_smul (analyticAt_rotatedVector hz n)

theorem analyticAt_operator_apply {z : ℂ} {T : ℂ → HC →L[ℂ] HC} {u : ℂ → HC}
    (hT : AnalyticAt ℂ T z) (hu : AnalyticAt ℂ u z) :
    AnalyticAt ℂ (fun w => T w (u w)) z :=
  ((ContinuousLinearMap.apply ℂ HC).analyticAt_bilinear _).comp₂ hu hT

theorem analyticAt_rotatedBasis {z : ℂ} (hz : 0 < z.re) (a n : ℕ) :
    AnalyticAt ℂ (fun w => rotatedBasis w a n) z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hinv : AnalyticAt ℂ (fun w => (rotatedOperator w 0)⁻¹ʳ) z :=
      (analyticAt_inverse (𝕜 := ℂ) (rotatedOperator_unit hz).unit).comp_of_eq
        (analyticAt_rotatedOperator hz 0) rfl
    have hsum : AnalyticAt ℂ
        (fun w => ∑ i ∈ range n, rotatedOperator w (n-i) (rotatedBasis w a i)) z := by
      apply Finset.analyticAt_fun_sum
      intro i hi
      exact analyticAt_operator_apply (analyticAt_rotatedOperator hz _) (ih i (Finset.mem_range.mp hi))
    apply (analyticAt_operator_apply hinv ((analyticAt_rotatedSource hz a n).fun_sub hsum)).congr
    filter_upwards [Complex.isOpen_openRightHalfPlane.mem_nhds
      (Complex.mem_openRightHalfPlane_iff.mpr hz)] with w hw
    exact (rotatedBasis_eq (Complex.mem_openRightHalfPlane_iff.mp hw) a n).symm

/-- Positive-degree coefficient before shifting by the external power of \(v\). -/
def rotatedReadout (z : ℂ) (a b m : ℕ) : ℂ :=
  z * O4.Gevrey.conv pairing (rotatedOutput z b) (rotatedBasis z a) m

theorem analyticAt_rotatedReadout {z : ℂ} (hz : 0 < z.re) (a b m : ℕ) :
    AnalyticAt ℂ (fun w => rotatedReadout w a b m) z := by
  unfold rotatedReadout O4.Gevrey.conv
  apply analyticAt_id.fun_mul
  apply Finset.analyticAt_fun_sum
  intro j _
  exact ((pairing (𝕜 := ℂ)).analyticAt_bilinear _).comp₂
    (analyticAt_rotatedOutput hz b j) (analyticAt_rotatedBasis hz a (m-j))

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
