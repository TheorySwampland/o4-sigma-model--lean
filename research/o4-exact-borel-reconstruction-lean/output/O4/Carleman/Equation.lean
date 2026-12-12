module

public import O4.Carleman.Actual
public import O4.Carleman.Remainder
public import O4.Borel.Upper
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates for the weighted equation

The estimates concern the actual operator on the half-line. In particular
the perturbation bound is in operator norm. The leading term is not
assumed compact, and each fixed dilation gets its own admissible radius.
-/

@[expose] public section

open Set Finset MeasureTheory O4.Gevrey
open scoped Real Ring ENNReal

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

section EstimateMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A M : ℝ} {S : Set ℂ} {f : ℂ → E} {c : ℕ → E}

theorem estimate_map (L : E →L[ℂ] F) (h : Estimate S f c A M) :
    Estimate S (fun u => L (f u)) (fun j => L (c j)) ((‖L‖+1)*A) M := by
  have hA := h.amplitude
  have hM := h.rate
  have hL (x : E) : ‖L x‖ ≤ (‖L‖+1) * ‖x‖ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
  refine ⟨by positivity, hM, ?_, ?_⟩
  · intro j
    exact (hL _).trans ((mul_le_mul_of_nonneg_left (h.coeff j)
      (by positivity : 0 ≤ ‖L‖+1)).trans_eq (by ring))
  · intro u hu n
    have he : trunc (fun j => L (c j)) n u = L (trunc c n u) := by
      simp only [trunc, map_sum, map_smul]
    rw [he, ← map_sub]
    exact (hL _).trans ((mul_le_mul_of_nonneg_left (h.error u hu n)
      (by positivity : 0 ≤ ‖L‖+1)).trans_eq (by unfold scale; ring))

theorem estimate_add_const (x : E) (h : Estimate S f c A M) :
    Estimate S (fun u => x + f u) (fun n => (if n = 0 then x else 0) + c n) (‖x‖+A) M := by
  have hA := h.amplitude
  have hM := h.rate
  refine ⟨by positivity, hM, ?_, ?_⟩
  · rintro (_|n)
    · simpa using (norm_add_le x (c 0)).trans (add_le_add le_rfl (h.coeff 0))
    · simp only [Nat.succ_ne_zero, ite_false, zero_add]
      exact (h.coeff _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _))
          (by positivity)) (by positivity))
  · intro u hu n
    cases n with
    | zero =>
      simpa [trunc, scale] using (norm_add_le x (f u)).trans
        (add_le_add le_rfl (show ‖f u‖ ≤ A by simpa [trunc, scale] using h.error u hu 0))
    | succ n =>
      have he : trunc (fun i => (if i = 0 then x else 0) + c i) (n+1) u =
          x + trunc c (n+1) u := by
        simp [trunc, sum_range_succ', smul_add, add_left_comm]
      rw [he, add_sub_add_left_eq_sub]
      exact (h.error u hu _).trans (scale_mono hA.le hM.le (le_add_of_nonneg_left
        (norm_nonneg _)) le_rfl _ _)

end EstimateMap

variable {z : ℂ} {δ : ℝ} {S : Set ℂ}

theorem HasProfile.estimate_lp {g : ℂ → ℂ} {c : ℕ → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hg : HasProfile g c) (hp : p = 2 ∨ p = ∞) (hz : 0 < z.re) (hδ : 0 < δ)
    (hπ : δ < π) (hS : ∀ u ∈ S, RayWindow z δ u) :
    ∃ A M : ℝ, Estimate S (fun u => profileLp p g z (u*z)) (profileCoeffLp p c z) A M := by
  obtain ⟨A, M, hA, hM, hc, he⟩ := hg.expansion_bounds hp hz hδ hπ
  exact ⟨A, M, hA, hM, hc, fun u hu => he u (hS u hu)⟩

/-- Linear passage from a scalar weight to the integral term. -/
def weightMap (z : ℂ) : Lp ℂ ∞ μ →L[ℂ] HC →L[ℂ] HC :=
  (ContinuousLinearMap.compL ℂ HC HC HC (complexDamp z * complexOperator)).comp multiplication

theorem weightMap_coeff (z : ℂ) (j : ℕ) :
    weightMap z (profileCoeffLp ∞ (fun j => (kernelCoeff j : ℂ)) z j) = rotatedKernel z j := by
  rw [profileCoeffLp, map_smul]
  rfl

theorem actualOperator_estimate (hz : 0 < z.re) (hδ : 0 < δ) (hπ : δ < π)
    (hS : ∀ u ∈ S, RayWindow z δ u) :
    ∃ A M : ℝ, Estimate S (fun u => actualOperator z (u*z)) (rotatedOperator z) A M := by
  obtain ⟨A, M, hw⟩ := kernel_profile.estimate_lp (Or.inr rfl) hz hδ hπ hS
  have h := estimate_add_const (1 : HC →L[ℂ] HC) (estimate_map (weightMap z) hw)
  simp only [weightMap_coeff] at h
  exact ⟨_, _, h⟩

theorem actualSource_estimate (hz : 0 < z.re) (hδ : 0 < δ) (hπ : δ < π)
    (hS : ∀ u ∈ S, RayWindow z δ u) (a : ℕ) :
    ∃ A M : ℝ, Estimate S (fun u => actualSource z (u*z) a) (rotatedSource z a) A M :=
  (source_profile a).estimate_lp (.inl rfl) hz hδ hπ hS

theorem profileCoeffLp_output (z : ℂ) (b : ℕ) :
    profileCoeffLp 2 (outputProfileCoeff b) z = rotatedOutput z b := by
  funext j
  rw [profileCoeffLp, outputProfileCoeff, Finset.sum_smul]
  rfl

theorem actualOutput_estimate (hz : 0 < z.re) (hδ : 0 < δ) (hπ : δ < π)
    (hS : ∀ u ∈ S, RayWindow z δ u) (b : ℕ) :
    ∃ A M : ℝ, Estimate S (fun u => actualOutput z (u*z) b) (rotatedOutput z b) A M := by
  rw [← profileCoeffLp_output]
  exact (output_profile b).estimate_lp (.inl rfl) hz hδ hπ hS

/-- A small perturbation of an invertible map has a uniform inverse bound.
The proof includes the case of a trivial space. -/
theorem stable_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A B : E →L[ℂ] E} {K : ℝ} (hu : IsUnit A) (_hK : 0 < K) (hA : ‖A⁻¹ʳ‖ ≤ K)
    (hB : K * ‖B - A‖ ≤ 1 / 2) :
    IsUnit B ∧ ∀ f, ‖f‖ ≤ (2 * K) * ‖B f‖ := by
  let R := A⁻¹ʳ * (A - B)
  have hr : ‖R‖ ≤ 1 / 2 := by
    rw [norm_sub_rev] at hB
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans hB)
  have he : 1 - R = A⁻¹ʳ * B := by
    unfold R
    rw [mul_sub, Ring.inverse_mul_cancel _ hu, sub_sub_cancel]
  have hmul : A * (1 - R) = B := by rw [he, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  constructor
  · rw [← hmul]
    exact hu.mul (isUnit_one_sub_of_norm_lt_one (hr.trans_lt (by norm_num)))
  · intro f
    have hEq : f - R f = A⁻¹ʳ (B f) := congrArg (fun T : E →L[ℂ] E => T f) he
    have hbf : ‖f - R f‖ ≤ K * ‖B f‖ := by
      rw [hEq]
      exact ((A⁻¹ʳ).le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hrf : ‖R f‖ ≤ 1 / 2 * ‖f‖ :=
      (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    have hnf := norm_add_le (f - R f) (R f)
    rw [sub_add_cancel] at hnf
    linarith only [hnf, hbf, hrf]

/-- The smallness threshold does not depend on a truncation order or a
source label. It only uses the degree-one remainder of the operator. -/
theorem actualOperator_small (hz : 0 < z.re) (hδ : 0 < δ) (hπ : δ < π) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ (∀ f, ‖f‖ ≤ K * ‖rotatedOperator z 0 f‖) ∧
      ∀ u : ℂ, RayWindow z δ u → ‖u‖ < r →
        IsUnit (actualOperator z (u*z)) ∧ ∀ f, ‖f‖ ≤ K * ‖actualOperator z (u*z) f‖ := by
  obtain ⟨A, M, hT⟩ := actualOperator_estimate (S := {u | RayWindow z δ u})
    hz hδ hπ (fun _ hu => hu)
  have hA := hT.amplitude
  have hM := hT.rate
  let L := rotatedOperator z 0
  have hu : IsUnit L := rotatedOperator_unit hz
  let K := ‖L⁻¹ʳ‖ + 1
  have hK : 0 < K := by unfold K; positivity
  have hbound : ‖L⁻¹ʳ‖ ≤ K := le_add_of_nonneg_right zero_le_one
  refine ⟨1 / (2 * K * A * M), 2*K, by positivity, by positivity, ?_, ?_⟩
  · intro f
    have h : L⁻¹ʳ (L f) = f :=
      congrArg (fun T : HC →L[ℂ] HC => T f) (Ring.inverse_mul_cancel _ hu)
    exact (congrArg norm h).symm.le.trans (((L⁻¹ʳ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hbound.trans (by linarith)) (norm_nonneg _)))
  · intro u hw hr
    refine stable_inverse hu hK hbound ?_
    have h : ‖actualOperator z (u*z) - L‖ ≤ A * M * ‖u‖ := by
      simpa [trunc, scale, L] using hT.error u hw 1
    refine (mul_le_mul_of_nonneg_left h hK.le).trans ?_
    have hs := (lt_div_iff₀ (by positivity : 0 < 2 * K * A * M)).mp hr
    linarith only [hs]

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
