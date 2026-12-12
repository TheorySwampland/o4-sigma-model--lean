module

public import O4.Bethe.Physical
public import O4.Gamma.HalfPlane

/-!
# Hardy boundary data, physical projections and endpoint estimates
-/

@[expose] public section

/-!
## Real-frequency boundary data from the physical Bethe density

The regular part at the source pole and the inverse-factor density are both
continuous on the closed half-plane, analytic in the interior and O(1/|s|).
Their Hardy representatives are therefore fixed by the physical solution.
The two Cauchy projections recover the integral equation and the observable.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Set Complex

noncomputable section

variable {B : ℝ}

theorem RightHalfPlaneDecay.scale {F : ℂ → ℂ} (hF : RightHalfPlaneDecay F) (c : ℂ) :
    RightHalfPlaneDecay (fun s => c * F s) :=
  hF.mul_left continuousOn_const (differentiableOn_const c) (norm_nonneg c) (fun _ _ => le_rfl)

theorem normalizedDensity_decay (hB : 0 < B) (χ : RapiditySpace B) :
    RightHalfPlaneDecay (normalizedDensity χ) := by
  have hc : ContinuousOn whReciprocal closedRightHalfPlane :=
    fun _ hs => (continuousAt_whReciprocal (mem_closedRightHalfPlane_iff.mp hs)).continuousWithinAt
  have hd : DifferentiableOn ℂ whReciprocal openRightHalfPlane := by
    rw [openRightHalfPlane_def]
    exact whReciprocal_diffContOnCl.1
  have h := (interiorMoment_decay hB χ).mul_left hc hd zero_le_one
    (fun _ hs => whGPlus_I_mul_inv_norm_le (mem_closedRightHalfPlane_iff.mp hs))
  have he : normalizedDensity χ = fun s =>
      2 * exp (-(B : ℂ)) / laplaceFactor 1 * (whReciprocal s * interiorMoment χ s) := by
    funext s
    simp only [normalizedDensity, div_eq_mul_inv, mul_inv, laplaceFactor, whReciprocal]
    ring
  rw [he]
  exact h.scale _

theorem normalizedDensity_hardy (hB : 0 < B) (χ : RapiditySpace B) :
    IsInHalfPlaneHardy (normalizedDensity χ) :=
  (normalizedDensity_decay hB χ).hardy

theorem scaledExterior_decay (χ : RapiditySpace B) : RightHalfPlaneDecay (scaledExterior χ) :=
  (exteriorMoment_decay χ).scale (2 * exp (-(B : ℂ)))

theorem scaledExterior_holder (χ : RapiditySpace B) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    ∃ M ≥ (0 : ℝ), ∀ s ∈ closedRightHalfPlane,
      ‖scaledExterior χ s - scaledExterior χ 0‖ ≤ M * ‖s‖ ^ p := by
  obtain ⟨M, hM, hm⟩ := exteriorMoment_holder χ hp hp'
  refine ⟨‖2 * exp (-(B : ℂ))‖ * M, by positivity, fun s hs => ?_⟩
  rw [scaledExterior, scaledExterior, ← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm s (mem_closedRightHalfPlane_iff.mp hs)) (norm_nonneg _)

/-- The cancellation at frequency zero is essential for the Hardy estimate. -/
theorem regularQ_decay (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    RightHalfPlaneDecay (regularQ χ) := by
  obtain ⟨C, hC, hc⟩ := whGPlus_I_mul_norm_bound
  exact regularPart_decay (scaledExterior_decay χ) (scaledExterior_zero hB hχ)
    laplaceFactor_one_ne (fun _ hs h0 => analyticAt_whGPlus_I_mul
      (mem_closedRightHalfPlane_iff.mp hs) h0)
    (scaledExterior_holder χ (by norm_num) (by norm_num))
    ⟨C, hC, fun s hs => hc s (mem_closedRightHalfPlane_iff.mp hs)⟩

theorem regularQ_hardy (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    IsInHalfPlaneHardy (regularQ χ) :=
  (regularQ_decay hB hχ).hardy

/-- Both boundary representatives, the reflected real-axis equation and energy. -/
theorem physical_boundary_data (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    IsInHalfPlaneHardy (fun s => -regularQ χ s) ∧
    IsInHalfPlaneHardy (normalizedDensity χ) ∧
    (∀ ω : ℝ, -regularQ χ (-(I * ω)) = 1 / (1 + I * ω) - physicalQ χ (-(I * ω))) ∧
    (∀ᵐ ω : ℝ, normalizedDensity χ (-(I * ω)) = physicalQ χ (I * ω) + boundaryTerm χ ω) ∧
    (energy B χ : ℂ) = 2 * normalizedDensity χ 1 := by
  refine ⟨(regularQ_hardy hB hχ).neg, normalizedDensity_hardy hB χ, regularQ_boundary χ,
    .of_forall (normalizedDensity_split hB hχ), ?_⟩
  rw [normalizedDensity_one hB hχ]
  ring

/-- The pole-removed form of BBV's physical equation, including the diagonal s = 1. -/
theorem physical_cauchy (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ)
    {κ : ℂ} (hκ : 0 < κ.re) :
    HasBoundaryIntegral (fun ω : ℝ => boundaryTerm χ ω / (κ - I * ω)) (-regularQ χ κ) :=
  projector_equation (normalizedDensity_decay hB χ) (regularQ_decay hB hχ)
    (boundary_decomposition hB hχ) hκ

theorem physical_equation (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ)
    {κ : ℂ} (hκ : 0 < κ.re) (h1 : κ ≠ 1) :
    physicalQ χ κ + (∫ ω : ℝ, boundaryTerm χ ω / (κ - I * ω)) / (2 * (Real.pi : ℂ)) =
      1 / (1 - κ) := by
  rw [(physical_cauchy hB hχ hκ).value, physicalQ_eq_regular χ h1]
  ring

/-- The opposite projection at s = 1 yields the exact observable. -/
theorem physical_observable (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    HasBoundaryIntegral (fun ω : ℝ => boundaryTerm χ ω / (1 + I * ω))
      (((energy B χ : ℂ) - 1) / 2) := by
  have hv := projector_observable (normalizedDensity_decay hB χ) (regularQ_decay hB hχ)
    (boundary_decomposition hB hχ)
  rw [normalizedDensity_one hB hχ, ← sub_div] at hv
  exact hv

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
