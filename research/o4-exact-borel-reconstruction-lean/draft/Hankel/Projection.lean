module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# An exact Hilbert-space reduction of the physical Fourier equation

In the application, `N` is the Fourier isometry of one half-line into the
boundary space, `p` is the reflected exponential source, and `J` is the
self-adjoint reflection followed by the Wiener–Hopf multiplier and shift.
The equation is tested against this same half-line and then against `p`.
There is no assumption about the Borel sums of any sector.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def block (N : H →L[ℂ] K) (J : K →L[ℂ] K) : H →L[ℂ] H :=
  N.adjoint ∘L J ∘L N

def forcing (N : H →L[ℂ] K) (J : K →L[ℂ] K) (p : K) : H :=
  N.adjoint (J p)

variable {N : H →L[ℂ] K} {J : K →L[ℂ] K} {p Y : K} {x : H}

theorem inner_block (N : H →L[ℂ] K) (J : K →L[ℂ] K) (u v : H) :
    ⟪u, block N J v⟫_ℂ = ⟪N u, J (N v)⟫_ℂ := N.adjoint_inner_right u _

theorem inner_forcing (N : H →L[ℂ] K) (J : K →L[ℂ] K) (p : K) (u : H) :
    ⟪u, forcing N J p⟫_ℂ = ⟪N u, J p⟫_ℂ := N.adjoint_inner_right u _

theorem block_selfAdjoint (N : H →L[ℂ] K) (hJ : IsSelfAdjoint J) :
    IsSelfAdjoint (block N J) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪N.adjoint (J (N u)), v⟫_ℂ = ⟪u, N.adjoint (J (N v))⟫_ℂ
  rw [adjoint_inner_left, adjoint_inner_right]
  exact hJ.isSymmetric (N u) (N v)

theorem norm_block_le (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ 1) : ‖block N J‖ ≤ 1 := by
  unfold block
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  have hm : ‖J ∘L N‖ ≤ 1 := (opNorm_comp_le _ _).trans (mul_le_one₀ hJ (norm_nonneg N) hN)
  exact mul_le_one₀ hN (norm_nonneg _) hm

/-- `Y` and `p` are orthogonal to the compressed half-line. The unknown
regular part of the Fourier solution has the form `-N x`. -/
theorem projected_equation (hN : ∀ v, N.adjoint (N v) = v) (hp : N.adjoint p = 0)
    (hY : N.adjoint Y = 0) (he : Y = (p - N x) + J (p - N x)) :
    (1 + block N J) x = forcing N J p := by
  rw [he] at hY
  simp only [map_add, map_sub, hp, hN, zero_sub] at hY
  change x + N.adjoint (J (N x)) = N.adjoint (J p)
  calc
    _ = N.adjoint (J p) - (-x + (N.adjoint (J p) - N.adjoint (J (N x)))) := by abel
    _ = _ := by rw [hY, sub_zero]

/-- Exact diagonal formula. The coefficient 1 is twice the norm square of
the unit-decay source; the second term is the reflected source pairing. -/
theorem projected_energy (hJ : IsSelfAdjoint J) (hN : ∀ v, N.adjoint (N v) = v)
    (hp : N.adjoint p = 0) (hp₂ : ⟪p,p⟫_ℂ = 1 / 2) (hY : N.adjoint Y = 0)
    (he : Y = (p - N x) + J (p - N x)) (hu : IsUnit (1 + block N J)) :
    2 * ⟪p, Y⟫_ℂ = 1 + 2 * ⟪p, J p⟫_ℂ -
      2 * ⟪forcing N J p, Ring.inverse (1 + block N J) (forcing N J p)⟫_ℂ := by
  have hleft : Ring.inverse (1 + block N J) (forcing N J p) = x := by
    rw [← projected_equation hN hp hY he, ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  have hzero : ⟪p, N x⟫_ℂ = 0 := by rw [← N.adjoint_inner_left, hp, inner_zero_left]
  have hpj : ⟪p, J (N x)⟫_ℂ = ⟪forcing N J p, x⟫_ℂ := by
    rw [forcing, N.adjoint_inner_left]
    exact (hJ.isSymmetric p (N x)).symm
  rw [hleft, he, map_sub, inner_add_right, inner_sub_right, inner_sub_right, hp₂, hzero, hpj]
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
