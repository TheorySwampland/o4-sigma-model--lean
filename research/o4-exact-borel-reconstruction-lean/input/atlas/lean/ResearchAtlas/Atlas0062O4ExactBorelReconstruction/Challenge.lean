module

public import ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Definition

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

/-- Atlas 62. The fixed upper lateral sums of the O(4) energy sectors extend
along the entire physical coupling interval. Their absolutely convergent sum,
together with the separate bulk term, recovers the independent Bethe energy. -/
theorem exact_borel_reconstruction :
    ∃ (p : WeightedBasis) (s : ℕ → ℝ → ℂ),
      IsPerturbativeBasis p ∧
      (∀ n, IsUpperSum (sector p n) (s n)) ∧
      ∀ B : ℝ, 0 < B → ∃ χ : RapiditySpace B, IsRapidityDensity B χ ∧
        Summable (fun n : ℕ => nu B ^ (2 * n) * ‖s n (coupling B)‖) ∧
        (energy B χ : ℂ) = -2 * Complex.I * (nu B : ℂ) +
          ∑' n : ℕ, (nu B : ℂ) ^ (2 * n) * s n (coupling B) := by
  sorry

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
