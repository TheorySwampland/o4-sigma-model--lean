module

public import O4.Gamma.Germ
import PaperLib.Analysis.SpecialFunctions.GammaReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp

/-!
# Wiener–Hopf factors and the finite-rapidity normalization

Here G₊(iκ) = κ^(-1/2) H(κ) with the principal branch. The reflection
identities used on the imaginary line are the two original PaperLib lemmas.
The value at frequency zero below is Mathlib's totalized value, not a
nonvanishing factorization hypothesis.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex
open scoped ComplexConjugate

noncomputable section

/-- The regular part of the upper Wiener–Hopf factor. -/
def whH (z : ℂ) : ℂ := (Real.sqrt 2 : ℂ) * Gamma (1 + z / 2) / Gamma ((1 + z) / 2)

/-- Upper Wiener–Hopf factor in the Fourier variable. -/
def whGPlus (ω : ℂ) : ℂ := (-I * ω) ^ (-(1 : ℂ) / 2) * whH (-I * ω)

/-- Lower Wiener–Hopf factor in the Fourier variable. -/
def whGMinus (ω : ℂ) : ℂ := whGPlus (-ω)

theorem whH_conj (z : ℂ) : whH (conj z) = conj (whH z) := by
  simp [whH, ← Gamma_conj, map_ofNat]

theorem whH_ne_zero {z : ℂ} (hz : 0 ≤ z.re) : whH z ≠ 0 := by
  unfold whH
  apply div_ne_zero
  · apply mul_ne_zero (ofReal_ne_zero.mpr (by positivity))
    exact Gamma_ne_zero_of_re_pos (by simp; linarith)
  · exact Gamma_ne_zero_of_re_pos (by simp; linarith)

theorem gammaRatio_eq_whH (z : ℂ) : gammaRatio z = whH (-z) / whH z := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  unfold gammaRatio whH
  rw [show 1 + -z / 2 = 1 - z / 2 by ring, ← sub_eq_add_neg,
    mul_div_assoc (Real.sqrt 2 : ℂ) (Gamma (1 - z / 2)),
    mul_div_assoc (Real.sqrt 2 : ℂ) (Gamma (1 + z / 2)), mul_div_mul_left _ _ hs]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem gammaRatio_conj (z : ℂ) : gammaRatio (conj z) = conj (gammaRatio z) := by
  simp [gammaRatio_eq_whH, ← map_neg, whH_conj]

theorem gammaRatio_neg (z : ℂ) : gammaRatio (-z) = (gammaRatio z)⁻¹ := by
  simp only [gammaRatio_eq_whH, neg_neg, inv_div]

theorem norm_gammaRatio_imaginary (t : ℝ) : ‖gammaRatio ((t : ℂ) * I)‖ = 1 := by
  have h := whH_ne_zero (z := (t : ℂ) * I) (by simp)
  rw [gammaRatio_eq_whH, show -((t : ℂ) * I) = conj ((t : ℂ) * I) by simp,
    whH_conj, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr h)]

private theorem sqrtTwo_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]

theorem whH_one_sq : whH 1 ^ 2 = (Real.pi : ℂ) / 2 := by
  have h := Gamma_mul_Gamma_one_sub ((1 : ℂ) / 2)
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    show (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 by ring, Complex.sin_pi_div_two,
    div_one, ← sq] at h
  rw [whH, show ((1 : ℂ) + 1) / 2 = 1 by norm_num, Gamma_one, div_one,
    add_comm (1 : ℂ) (1 / 2), Gamma_add_one _ (by norm_num),
    mul_pow, sqrtTwo_sq, mul_pow, h]
  ring

/-- BBV's G₊(i)². -/
theorem whGPlus_I_sq : whGPlus I ^ 2 = (Real.pi : ℂ) / 2 := by
  simp [whGPlus, whH_one_sq, neg_mul]

theorem whGMinus_real (t : ℝ) : whGMinus t = conj (whGPlus t) := by
  have harg : (I * (t : ℂ)).arg ≠ Real.pi := by
    rw [Ne, arg_eq_pi_iff]
    simp
  have h := cpow_conj (I * (t : ℂ)) (-(1 : ℂ) / 2) harg
  simp only [map_div₀, map_neg, map_one, map_ofNat, map_mul, conj_I, conj_ofReal] at h
  simp only [whGMinus, whGPlus, neg_mul_neg, map_mul, ← whH_conj, map_neg, conj_I,
    neg_neg, conj_ofReal, h]

/-- Vertical evaluation of H via the shifted Gamma reflection identities. -/
theorem whH_norm_sq_imaginary {t : ℝ} (ht : t ≠ 0) :
    ‖whH ((t : ℂ) * I)‖ ^ 2 = t / Real.tanh (Real.pi * t / 2) := by
  have h1 := Gamma_one_add_mul_Gamma_one_sub_pure_im
    (show (t / 2 : ℝ) ≠ 0 from div_ne_zero ht two_ne_zero)
  have h2 := Gamma_one_half_add_mul_Gamma_one_half_sub_pure_im (t / 2)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  apply ofReal_inj.mp
  rw [← normSq_eq_norm_sq, ← Complex.mul_conj, ← whH_conj]
  simp only [map_mul, conj_I, conj_ofReal, mul_neg, whH]
  rw [show ((t : ℂ) * I) / 2 = ((t / 2 : ℝ) : ℂ) * I by push_cast; ring,
      show -((t : ℂ) * I) / 2 = -(((t / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      show (1 + (t : ℂ) * I) / 2 = 1 / 2 + ((t / 2 : ℝ) : ℂ) * I by push_cast; ring,
      show (1 + -((t : ℂ) * I)) / 2 = 1 / 2 - ((t / 2 : ℝ) : ℂ) * I by push_cast; ring,
      ← sub_eq_add_neg, div_mul_div_comm, mul_mul_mul_comm, ← sq, sqrtTwo_sq, h1, h2,
      Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc]
  push_cast
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp [hpi]

/-- On positive frequencies the complex square-root contributes exactly 1/t. -/
theorem whGPlus_norm_sq_pos {t : ℝ} (ht : 0 < t) :
    ‖whGPlus t‖ ^ 2 = (Real.tanh (Real.pi * t / 2))⁻¹ := by
  have he : -I * (t : ℂ) = conj ((t : ℂ) * I) := by simp [mul_comm]
  rw [whGPlus, norm_mul, mul_pow, ← norm_pow, ← cpow_mul_ofNat, show -(1 : ℂ) / 2 * 2 = -1 by norm_num,
    cpow_neg_one, norm_inv, he, whH_conj, norm_conj, norm_conj, norm_mul,
    norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le, whH_norm_sq_imaginary ht.ne',
    div_eq_mul_inv, inv_mul_cancel_left₀ ht.ne']

theorem whGPlus_norm_sq (t : ℝ) :
    ‖whGPlus t‖ ^ 2 = (Real.tanh (Real.pi * |t| / 2))⁻¹ := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have hneg : whGPlus ((-t : ℝ) : ℂ) = conj (whGPlus t) := by
      rw [ofReal_neg]; exact whGMinus_real t
    rw [abs_of_neg h, ← whGPlus_norm_sq_pos (neg_pos.mpr h), hneg, norm_conj]
  · simp [whGPlus, Complex.zero_cpow (by norm_num : -(1 : ℂ) / 2 ≠ 0)]
  · rw [abs_of_pos h, whGPlus_norm_sq_pos h]

lemma betheSymbol_tanh (t : ℝ) :
    Real.tanh (Real.pi * |t| / 2) = 1 - 2 / (1 + Real.exp (Real.pi * |t|)) := by
  let u := Real.pi * |t| / 2
  rw [Real.tanh_eq]
  change (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)) = _
  rw [show Real.pi * |t| = u + u by dsimp [u]; ring, Real.exp_add, Real.exp_neg]
  have hu := Real.exp_pos u
  field_simp
  <;> ring

/-- The inverse symbol is the complement of the multiplier in `betheKernel`.
This identity also captures its required zero at the origin. -/
theorem whGPlus_inv_norm_sq (t : ℝ) :
    ‖(whGPlus t)⁻¹‖ ^ 2 = 1 - 2 / (1 + Real.exp (Real.pi * |t|)) := by
  rw [norm_inv, inv_pow, whGPlus_norm_sq, inv_inv, betheSymbol_tanh]

theorem whGPlus_inv_norm_le (t : ℝ) : ‖(whGPlus t)⁻¹‖ ≤ 1 := by
  have h := whGPlus_inv_norm_sq t
  nlinarith [show 0 ≤ 2 / (1 + Real.exp (Real.pi * |t|)) by positivity]

theorem whGPlus_real_ne_zero {t : ℝ} (ht : t ≠ 0) : whGPlus t ≠ 0 := by
  have h : 1 < Real.exp (Real.pi * |t|) :=
    Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr ht))
  have hb : 2 / (1 + Real.exp (Real.pi * |t|)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  intro he
  have hsq := whGPlus_inv_norm_sq t
  rw [he, inv_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
  linarith

theorem whGPlus_mul_whGMinus_inv (t : ℝ) :
    (whGPlus t * whGMinus t)⁻¹ =
      ((1 - 2 / (1 + Real.exp (Real.pi * |t|)) : ℝ) : ℂ) := by
  rw [whGMinus_real, Complex.mul_conj, normSq_eq_norm_sq, whGPlus_norm_sq, ← ofReal_inv,
    inv_inv, betheSymbol_tanh]

private lemma whPhase_pos {t : ℝ} (ht : 0 < t) :
    (-I * (t : ℂ)) ^ (-(1 : ℂ) / 2) / (I * (t : ℂ)) ^ (-(1 : ℂ) / 2) = I := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) ht'),
      cpow_def_of_ne_zero (mul_ne_zero I_ne_zero ht'), ← Complex.exp_sub]
  convert Complex.exp_pi_div_two_mul_I using 2
  rw [Complex.log, Complex.log, arg_mul_ofReal _ ht, arg_mul_ofReal _ ht, arg_neg_I, arg_I,
    norm_mul, norm_neg, norm_mul]
  push_cast
  ring

/-- Upper-half-plane phase calibration on positive imaginary arguments. -/
theorem whGPlus_div_whGMinus_pos {t : ℝ} (ht : 0 < t) :
    whGPlus t / whGMinus t = I * gammaRatio ((t : ℂ) * I) := by
  rw [whGMinus, whGPlus, whGPlus, neg_mul_neg, ← div_mul_div_comm, whPhase_pos ht,
    gammaRatio_eq_whH, mul_comm (t : ℂ), neg_mul]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
