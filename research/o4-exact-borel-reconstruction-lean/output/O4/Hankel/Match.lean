module

public import O4.Hankel.Boundary
public import O4.Bethe.Boundary
public import O4.Sector.Reconstruction
import Mathlib.Tactic.Ring

/-!
# The compressed energy of an independent Bethe solution

The Hardy inverse gives two actual vectors from the physical functions.
Testing the reflected identity against the half-line and against the
source gives the exact energy. There is no assumption on formal series.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open Complex MeasureTheory Filter Set
open scoped InnerProductSpace
noncomputable section

variable {B : ℝ} {χ : RapiditySpace B}

/-- The physical pole is on the opposite side of the Fourier support. -/
theorem physical_trace (hB : 0 < B) (hχ : IsRapidityDensity B χ) :
    ∃ x y : HalfLine, reflect (N y) = (pole - N x) + J B (pole - N x) ∧
      (energy B χ : ℂ) = 2 * ⟪pole, reflect (N y)⟫_ℂ := by
  obtain ⟨hU,hY,hu,_,he⟩ := Bethe.physical_boundary_data hB hχ
  obtain ⟨x,_,hx⟩ := N_of_hardy hU
  obtain ⟨y,hy',hy⟩ := N_of_hardy hY
  have hq : ∀ᵐ ξ : ℝ, (pole - N x) ξ = Bethe.physicalQ χ (I * (angular ξ : ℂ)) := by
    filter_upwards [pole_ae, hx, Lp.coeFn_sub pole (N x)] with ξ hp hnx hsub
    have h := hu (-angular ξ)
    rw [ofReal_neg, mul_neg, neg_neg, ← sub_eq_add_neg] at h
    rw [hsub, Pi.sub_apply, hp, hnx, h, sub_sub_cancel]
  refine ⟨x,y,?_,?_⟩
  · apply Lp.ext
    have ht := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [reflect_ae (N y), ht.ae hy, hq, ht.ae hq, J_apply B (pole - N x),
      Lp.coeFn_add (pole - N x) (J B (pole - N x))] with ξ hr hy₁ hx₁ hx₂ hj hadd
    change N y (-ξ) = Bethe.normalizedDensity χ (I * (angular (-ξ) : ℂ)) at hy₁
    change (pole - N x) (-ξ) = Bethe.physicalQ χ (I * (angular (-ξ) : ℂ)) at hx₂
    rw [hr, hy₁, hadd, Pi.add_apply, hx₁, hj, hx₂, angular_neg, ofReal_neg, mul_neg]
    exact Bethe.normalizedDensity_split hB hχ _
  · rw [he, pole_eval, hy' 1 (by simp)]

theorem physical_projected (hB : 0 < B) (hχ : IsRapidityDensity B χ) :
    ∃ x : HalfLine, (1 + X B) x = W B ∧
      (energy B χ : ℂ) = 1 + 2 * direct B - 2 * ⟪W B, x⟫_ℂ := by
  obtain ⟨x,y,h,he⟩ := physical_trace hB hχ
  refine ⟨x, projected_equation N_isometry pole_orthogonal (N_orthogonal y) h, ?_⟩
  have hzero : ⟪pole, N x⟫_ℂ = 0 := by
    rw [← N.adjoint_inner_left, pole_orthogonal, inner_zero_left]
  have hpj : ⟪pole, J B (N x)⟫_ℂ = ⟪W B, x⟫_ℂ := by
    rw [W, forcing, N.adjoint_inner_left]
    exact ((J_selfAdjoint B).isSymmetric pole (N x)).symm
  rw [he, h, map_sub, inner_add_right, inner_sub_right, inner_sub_right,
    pole_mass, hzero, hpj, direct]
  ring

theorem energy_compressed (hB : 0 < B) (hχ : IsRapidityDensity B χ)
    (hu : IsUnit (1 + X B)) :
    (energy B χ : ℂ) = Sector.compressed (1 + X B) (W B) (direct B) := by
  obtain ⟨x,y,h,he⟩ := physical_trace hB hχ
  exact he.trans (projected_energy (J_selfAdjoint B) N_isometry pole_orthogonal pole_mass
    (N_orthogonal y) h hu)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
