module

public import O4.Hankel.Gap
public import O4.Hankel.Match
public import O4.Bethe.Density

/-!
# Exact Bethe energy from the shifted real-axis reflection

The inverse has a uniform bound throughout the physical interval. The
original density and the projected vector are solved independently.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open scoped InnerProductSpace
noncomputable section

variable {B : ℝ}

theorem X_inverse_bound (hB : 0 < B) :
    ‖Ring.inverse (1 + X B)‖ ≤ (1 - 1 / Real.sqrt 2)⁻¹ :=
  (X_gap hB).inverse_norm

theorem X_solvable (hB : 0 < B) (g : HalfLine) :
    ∃! x : HalfLine, (1 + X B) x = g :=
  (ContinuousLinearMap.isUnit_iff_bijective.mp (X_gap hB).isUnit).existsUnique g

theorem energy_exact (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    (energy B χ : ℂ) = Sector.compressed (1 + X B) (W B) (direct B) :=
  energy_compressed hB hχ (X_gap hB).isUnit

theorem energy_identity (hB : 0 < B) :
    ∃! χ : RapiditySpace B, IsRapidityDensity B χ ∧
      (energy B χ : ℂ) = 1 + 2 * direct B - 2 * ⟪W B, Ring.inverse (1 + X B) (W B)⟫_ℂ := by
  obtain ⟨χ,hχ,hu⟩ := existsUnique_rapidityDensity hB
  exact ⟨χ, ⟨hχ,energy_exact hB hχ⟩, fun ψ hψ => hu ψ hψ.1⟩

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
