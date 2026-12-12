module

public import O4.Gamma.Hankel
public import O4.Sector.Mode
import Mathlib.Tactic.LinearCombination

/-!
# Kernel, source and direct term on the physical interval

The three normalized ray integrals have different pole corrections. The two
shifted ones use A = 2B+x, and the direct term uses exactly A = 2B. This
module identifies their jumps and real parts with the same series used in
the Hilbert-space realization of the sector equation.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Sector
open scoped ComplexConjugate

noncomputable section

theorem gammaMomentMass_mode (B x : ℝ) (k j : ℕ) :
    gammaMomentMass (2 * B + x) k j = residueMass B j * poleValue j ^ k * modeFn j x := by
  have he : (Real.exp (-2 * (2 * B + x)) : ℂ) ^ (j + 1) =
      (nu B : ℂ) ^ (2 * (j + 1)) * modeFn j x := by
    rw [modeFn, rate, nu, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul, ← Real.exp_natCast_mul,
      ← Real.exp_natCast_mul, ← Real.exp_add]
    apply congrArg Complex.ofReal
    apply congrArg Real.exp
    push_cast
    ring
  rw [gammaMomentMass, he, residueMass, poleValue]
  push_cast
  rw [inv_pow, div_eq_mul_inv]
  ring

theorem gammaMomentMass_unshifted (B : ℝ) (k j : ℕ) :
    gammaMomentMass (2 * B) k j = residueMass B j * poleValue j ^ k := by
  simpa [modeFn] using gammaMomentMass_mode B 0 k j

variable {v : ℂ} {B x : ℝ}

theorem dampingKernel_jump (hr : 0 < v.re) (hi : 0 < v.im) (hB : 0 < B) (hx : 0 ≤ x) :
    conj (gammaMomentIntegral (2 * B + x) 0 v) - gammaMomentIntegral (2 * B + x) 0 v =
      2 * I * dampingKernel B x := by
  simpa [gammaSourceMass, gammaMomentMass_mode, dampingKernel] using
    gammaMomentIntegral_jump hr hi (by positivity : 0 < 2 * B + x) (k := 0) (by decide)

theorem sourceCorrection_jump (hr : 0 < v.re) (hi : 0 < v.im) (hB : 0 < B) (hx : 0 ≤ x) :
    conj (gammaMomentIntegral (2 * B + x) 1 v) - gammaMomentIntegral (2 * B + x) 1 v =
      2 * I * sourceCorrection B x := by
  simpa [gammaSourceMass, gammaMomentMass_mode, sourceCorrection] using
    gammaMomentIntegral_jump hr hi (by positivity : 0 < 2 * B + x) (k := 1) (by decide)

theorem scalarCorrection_jump (hr : 0 < v.re) (hi : 0 < v.im) (hB : 0 < B) :
    conj (gammaMomentIntegral (2 * B) 2 v) - gammaMomentIntegral (2 * B) 2 v =
      2 * I * (scalarCorrection B - (nu B : ℂ)) := by
  have h := gammaMomentIntegral_jump hr hi (by positivity : 0 < 2 * B) (k := 2) (by decide)
  rw [sub_eq_add_neg (scalarCorrection B), add_comm (scalarCorrection B)]
  simpa only [gammaSourceMass, if_pos rfl, gammaMomentMass_unshifted, scalarCorrection, nu,
    neg_mul] using h

/-- Restoring the upper-side value from its real part and the signed pole sum. -/
theorem eq_re_sub_of_jump {z c : ℂ} (h : conj z - z = 2 * I * c) :
    z = (z.re : ℂ) - I * c := by
  rw [Complex.re_eq_add_conj]
  linear_combination -(1 / 2) * h

theorem gammaMomentIntegral_damping (hr : 0 < v.re) (hi : 0 < v.im)
    (hB : 0 < B) (hx : 0 ≤ x) :
    gammaMomentIntegral (2 * B + x) 0 v =
      ((gammaMomentIntegral (2 * B + x) 0 v).re : ℂ) - I * dampingKernel B x :=
  eq_re_sub_of_jump (dampingKernel_jump hr hi hB hx)

theorem gammaMomentIntegral_source (hr : 0 < v.re) (hi : 0 < v.im)
    (hB : 0 < B) (hx : 0 ≤ x) :
    gammaMomentIntegral (2 * B + x) 1 v =
      ((gammaMomentIntegral (2 * B + x) 1 v).re : ℂ) - I * sourceCorrection B x :=
  eq_re_sub_of_jump (sourceCorrection_jump hr hi hB hx)

/-- The source pole gives the separate bulk correction at the coinciding label. -/
theorem gammaMomentIntegral_scalar (hr : 0 < v.re) (hi : 0 < v.im) (hB : 0 < B) :
    ((gammaMomentIntegral (2 * B) 2 v).re : ℂ) =
      gammaMomentIntegral (2 * B) 2 v + I * scalarCorrection B - I * (nu B : ℂ) := by
  have h := eq_re_sub_of_jump (scalarCorrection_jump hr hi hB)
  linear_combination -h

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
