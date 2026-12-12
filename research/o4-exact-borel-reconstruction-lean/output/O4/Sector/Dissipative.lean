module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coercivity and the O(4) discrete interaction

Let `A = I + X` and `D = A - i VV†`. A positive real-part bound for `A`
also controls `D`. If `A` is self-adjoint, put `z = V† D⁻¹ V y` and
`u = y + i z`. Then `⟪u,z⟫` is real. Pythagoras and a bound on `z` in
terms of `u` give strict contraction without a compactness argument.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open ContinuousLinearMap
open scoped InnerProductSpace NNReal
noncomputable section

variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A strictly positive lower bound on the real part of the quadratic form. -/
def HasGap (A : H →L[ℂ] H) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ h : H, δ * ‖h‖ ^ 2 ≤ (⟪A h, h⟫_ℂ).re

/-- The shifted contour operator `I + H_B`, given its real part `A`. -/
def dissipative (A : H →L[ℂ] H) (V : E →L[ℂ] H) : H →L[ℂ] H :=
  A - Complex.I • (V ∘L V.adjoint)

/-- The signed discrete interaction `T_B` in the manuscript. -/
def transfer (A : H →L[ℂ] H) (V : E →L[ℂ] H) : E →L[ℂ] E :=
  V.adjoint ∘L Ring.inverse (dissipative A V) ∘L V

variable {A : H →L[ℂ] H} {δ : ℝ}

theorem HasGap.isUnit (hA : HasGap A δ) : IsUnit A := by
  refine A.isUnit_of_forall_le_norm_inner_map (c := ⟨δ, hA.1.le⟩) hA.1 fun x => ?_
  change ‖x‖ ^ 2 * δ ≤ ‖⟪A x, x⟫_ℂ‖
  rw [mul_comm]
  exact (hA.2 x).trans (Complex.re_le_norm _)

omit [CompleteSpace H] in
theorem HasGap.lower (hA : HasGap A δ) (x : H) : δ * ‖x‖ ≤ ‖A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hx)
  rw [mul_assoc, ← sq]
  exact (hA.2 x).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))

theorem HasGap.inverse_apply (hA : HasGap A δ) (x : H) :
    A (Ring.inverse A x) = x := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hA.isUnit, one_apply_eq_self]

theorem HasGap.inverse_norm (hA : HasGap A δ) : ‖Ring.inverse A‖ ≤ δ⁻¹ := by
  refine opNorm_le_bound _ (inv_nonneg.mpr hA.1.le) fun x => ?_
  rw [le_inv_mul_iff₀ hA.1]
  exact (hA.lower _).trans_eq (congrArg norm (hA.inverse_apply x))

theorem dissipative_re (A : H →L[ℂ] H) (V : E →L[ℂ] H) (x : H) :
    (⟪dissipative A V x, x⟫_ℂ).re = (⟪A x, x⟫_ℂ).re := by
  rw [dissipative, sub_apply, smul_apply, comp_apply, inner_sub_left, inner_smul_left,
    ← V.adjoint_inner_right (V.adjoint x) x, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, sq, Complex.mul_im]

theorem HasGap.damped (hA : HasGap A δ) (V : E →L[ℂ] H) :
    HasGap (dissipative A V) δ :=
  ⟨hA.1, fun x => (hA.2 x).trans_eq (dissipative_re A V x).symm⟩

/-- The damped inverse exists and is bounded by the reciprocal of the original gap. -/
theorem dissipative_inverse (hA : HasGap A δ) (V : E →L[ℂ] H) :
    IsUnit (dissipative A V) ∧ ‖Ring.inverse (dissipative A V)‖ ≤ δ⁻¹ :=
  ⟨(hA.damped V).isUnit, (hA.damped V).inverse_norm⟩

theorem transfer_equation (hA : HasGap A δ) (V : E →L[ℂ] H) (y : E) :
    A (Ring.inverse (dissipative A V) (V y)) =
      V (y + Complex.I • transfer A V y) := by
  rw [map_add, map_smul]
  exact sub_eq_iff_eq_add.mp ((hA.damped V).inverse_apply (V y))

/-- The real and imaginary interactions satisfy an exact Pythagorean identity. -/
theorem transfer_pythagoras (hA : HasGap A δ) (hs : IsSelfAdjoint A)
    (V : E →L[ℂ] H) (y : E) :
    ‖y‖ ^ 2 = ‖y + Complex.I • transfer A V y‖ ^ 2 + ‖transfer A V y‖ ^ 2 := by
  let x := Ring.inverse (dissipative A V) (V y)
  let z := transfer A V y
  let u := y + Complex.I • z
  have him : (⟪u, z⟫_ℂ).im = 0 := by
    change (⟪u, V.adjoint x⟫_ℂ).im = 0
    have hx : A x = V u := transfer_equation hA V y
    rw [V.adjoint_inner_right u x, ← hx]
    exact hs.isSymmetric.im_inner_apply_self x
  have hre : RCLike.re (⟪u, Complex.I • z⟫_ℂ) = 0 := by
    rw [inner_smul_right]
    change (Complex.I * ⟪u, z⟫_ℂ).re = 0
    simp [Complex.mul_re, him]
  calc
    ‖y‖ ^ 2 = ‖u - Complex.I • z‖ ^ 2 := by simp [u]
    _ = ‖u‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hre, mul_zero, sub_zero, norm_smul, Complex.norm_I, one_mul]

/-- Gain estimate measured against `y + i T y`. -/
theorem transfer_control (hA : HasGap A δ) (V : E →L[ℂ] H) (y : E) :
    ‖transfer A V y‖ ≤
      (‖V.adjoint‖ * (δ⁻¹ * ‖V‖)) * ‖y + Complex.I • transfer A V y‖ := by
  let x := Ring.inverse (dissipative A V) (V y)
  let u := y + Complex.I • transfer A V y
  have hx : A x = V u := transfer_equation hA V y
  have hm : ‖x‖ ≤ δ⁻¹ * (‖V‖ * ‖u‖) := by
    rw [le_inv_mul_iff₀ hA.1]
    refine (hA.lower x).trans ?_
    rw [hx]
    exact V.le_opNorm u
  calc
    ‖transfer A V y‖ ≤ ‖V.adjoint‖ * ‖x‖ := V.adjoint.le_opNorm x
    _ ≤ ‖V.adjoint‖ * (δ⁻¹ * (‖V‖ * ‖u‖)) :=
      mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ = _ := by dsimp [u]; ring

/-- A quantitative contraction, valid in any complex Hilbert spaces. -/
theorem transfer_norm_bound (hA : HasGap A δ) (hs : IsSelfAdjoint A) (V : E →L[ℂ] H) :
    let D := ‖V.adjoint‖ * (δ⁻¹ * ‖V‖)
    ‖transfer A V‖ ≤ Real.sqrt (D ^ 2 / (1 + D ^ 2)) := by
  intro D
  have hd : 0 < 1 + D ^ 2 := by positivity
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg D) hd.le), div_mul_eq_mul_div,
    le_div_iff₀ hd, transfer_pythagoras hA hs V y]
  have hb : ‖transfer A V y‖ ^ 2 ≤ (D * ‖y + Complex.I • transfer A V y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (transfer_control hA V y) 2
  rw [mul_pow] at hb
  calc
    _ = ‖transfer A V y‖ ^ 2 + D ^ 2 * ‖transfer A V y‖ ^ 2 := by ring
    _ ≤ _ := by rw [mul_add]; exact add_le_add_left hb _

theorem transfer_norm_lt_one (hA : HasGap A δ) (hs : IsSelfAdjoint A) (V : E →L[ℂ] H) :
    ‖transfer A V‖ < 1 := by
  refine (transfer_norm_bound hA hs V).trans_lt ?_
  rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
  exact lt_add_of_pos_left _ zero_lt_one

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
