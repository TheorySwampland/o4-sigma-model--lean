module

public import O4.Gamma.Pole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Residue size and the split weight in the discrete equation

The elementary envelope (2ℓ−1)/(2ℓ) suffices for exponential summability.
The sharper limit 2/π is unnecessary here.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex

noncomputable section

theorem ofReal_norm_residue (l : ℕ) : (‖residue l‖ : ℂ) = residue l := by
  simp [residue, norm_pow]

theorem norm_residue_succ {l : ℕ} (hl : 0 < l) :
    ‖residue (l + 1)‖ =
      (2 * (l : ℝ) + 1) ^ 2 / (2 * (l : ℝ) * (2 * (l : ℝ) + 2)) * ‖residue l‖ := by
  apply ofReal_inj.mp
  rw [ofReal_norm_residue, residue_succ hl, ofReal_mul, ofReal_norm_residue]
  push_cast
  rfl

theorem norm_residue_le {l : ℕ} (hl : 0 < l) :
    ‖residue l‖ ≤ (2 * (l : ℝ) - 1) / (2 * l) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num [residue_one, norm_div]
  | succ l hl ih =>
    have h : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l from hl)
    rw [norm_residue_succ hl, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left ih (by positivity :
      0 ≤ (2 * (l : ℝ) + 1) ^ 2 / (2 * (l : ℝ) * (2 * (l : ℝ) + 2)))).trans ?_
    field_simp
    nlinarith

theorem norm_residue_le_one (l : ℕ) : ‖residue l‖ ≤ 1 := by
  rcases l.eq_zero_or_pos with rfl | hl
  · norm_num [residue]
  · exact (norm_residue_le hl).trans ((div_le_one (by positivity)).mpr (by linarith))

/-- Internal index j+1 gets a factor rⱼ on each incident edge. -/
def residueWeight (B : ℝ) (j : ℕ) : ℂ :=
  (nu B : ℂ) ^ (j + 1) * (Real.sqrt ‖residue (j + 1)‖ : ℂ)

theorem residueWeight_sq (B : ℝ) (j : ℕ) :
    residueWeight B j ^ 2 = ((nu B : ℂ) ^ 2) ^ (j + 1) * residue (j + 1) := by
  rw [residueWeight, mul_pow, ← ofReal_pow (Real.sqrt ‖residue (j + 1)‖),
    Real.sq_sqrt (norm_nonneg _),
    ofReal_norm_residue, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem norm_residueWeight_le (B : ℝ) (j : ℕ) :
    ‖residueWeight B j‖ ≤ nu B ^ (j + 1) := by
  have hν : 0 ≤ nu B := (Real.exp_pos _).le
  rw [residueWeight, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hν,
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (pow_nonneg hν _)
    (Real.sqrt_le_one.mpr (norm_residue_le_one (j + 1)))

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
