module

public import O4.Gamma.Germ
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Geometric bound for the pinned Taylor coefficients

Evaluate the series at 1/2. The sum of the term norms controls each term
individually, with the same constant at every order.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex

theorem complexKernelGerm_series (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => z ^ j • (kernelCoeff j : ℂ)) (complexKernelGerm z) :=
  (hasSum_complexKernelGerm hz).congr_fun fun _ => by rw [smul_eq_mul, mul_comm]

/-- A bound on the original real coefficients before passing to operator norms. -/
theorem kernelCoeff_geometric :
    ∃ C > (0 : ℝ), ∀ n : ℕ, |kernelCoeff n| ≤ C * 2 ^ n := by
  let term := fun n : ℕ => (kernelCoeff n : ℂ) * ((1 : ℂ) / 2) ^ n
  have hs : Summable (fun n => ‖term n‖) :=
    summable_norm_iff.mpr (hasSum_complexKernelGerm (z := 1 / 2) (by norm_num)).summable
  let S := ∑' n, ‖term n‖
  have hS : 0 ≤ S := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨S + 1, by positivity, fun n => ?_⟩
  have h : ‖term n‖ ≤ S := hs.le_tsum n (fun _ _ => norm_nonneg _)
  have he : ‖term n‖ = |kernelCoeff n| / 2 ^ n := by
    unfold term
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_pow, norm_div, norm_one,
      Complex.norm_two, div_pow, one_pow, mul_one_div]
  rw [he] at h
  exact (div_le_iff₀ (by positivity)).mp (h.trans (le_add_of_nonneg_right zero_le_one))

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
