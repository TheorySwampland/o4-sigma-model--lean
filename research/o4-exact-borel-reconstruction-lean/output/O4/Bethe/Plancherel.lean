/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file ../../license/TauCeti.txt.
Authors: The Tau Ceti contributors

Modified for this unit. Extracts from TauCetiProject/TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0
(TauCeti/Analysis/Fourier/{Continuous,LpSpace}.lean and
TauCeti/Analysis/Distribution/TemperedDistribution/Lp.lean).
The integral norm identity adapts the proof in google-deepmind/formal-papers
6fbdced1be1cb1154052f19f5ca64052e32dc819, PaperLib/Analysis/Fourier/BochnerPlancherel.lean
(Apache-2.0, ../../license/PaperLib.txt). We specialize to Lebesgue measure, use ordinary
Fourier frequency and keep all names local to this project.
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Classical Fourier integrals on the intersection of L¹ and L²

The two transforms are compared as tempered distributions and hence almost everywhere.
Mathlib's Fourier isometry then controls the **integral**, including when its output
is only square integrable.
-/

public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory SchwartzMap
open scoped ContDiff FourierTransform ComplexInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {f : E → F}

omit [CompleteSpace F] in
theorem continuous_fourier (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

private theorem eq_of_test (u : Lp F 2 (volume : Measure E)) {g : E → F}
    (hg : LocallyIntegrable g volume)
    (h : ∀ φ : 𝓢(E, ℂ), (u : 𝓢'(E, F)) φ = ∫ x, φ x • g x) :
    u =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num)) hg fun ψ hψ hψc => ?_
  have hψ₁ : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψc.comp_left rfl
  have hψ₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  simpa [Lp.toTemperedDistribution_apply] using h (hψ₁.toSchwartzMap hψ₂)

theorem coeFn_fourier_toLp (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕 f := by
  refine eq_of_test _ (continuous_fourier hf).locallyIntegrable fun φ => ?_
  rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply, integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx => by rw [hx]),
    SchwartzMap.fourier_coe]
  have hL : Continuous fun p : E × E => (innerₗ E) p.1 p.2 := by
    simp only [innerₗ_apply_apply]
    fun_prop
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
    (φ.integrable (μ := volume)) hf
  rwa [flip_innerₗ] at h

theorem memLp_fourier_two (hf : Integrable f) (hf₂ : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (Lp.memLp _).ae_eq (coeFn_fourier_toLp hf hf₂)

omit [CompleteSpace F] in
theorem lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp F 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

theorem integral_norm_sq_fourier (hf : Integrable f) (hf₂ : MemLp f 2) :
    (∫ ξ : E, ‖𝓕 f ξ‖ ^ 2) = ∫ x : E, ‖f x‖ ^ 2 := by
  calc
    _ = ∫ ξ : E, ‖(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 :=
      integral_congr_ae ((coeFn_fourier_toLp hf hf₂).symm.mono fun ξ hξ => by dsimp only; rw [hξ])
    _ = ‖hf₂.toLp f‖ ^ 2 := by rw [← lp_norm_sq_eq_integral, Lp.norm_fourier_eq]
    _ = ∫ x : E, ‖f x‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral]
      exact integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])

theorem integral_norm_sq_fourierInv (hf : Integrable f) (hf₂ : MemLp f 2) :
    (∫ ξ : E, ‖𝓕⁻ f ξ‖ ^ 2) = ∫ x : E, ‖f x‖ ^ 2 := by
  simp_rw [Real.fourierInv_eq_fourier_neg]
  rw [integral_neg_eq_self (fun ξ : E => ‖𝓕 f ξ‖ ^ 2), integral_norm_sq_fourier hf hf₂]

theorem memLp_fourierInv_two (hf : Integrable f) (hf₂ : MemLp f 2) : MemLp (𝓕⁻ f) 2 := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact memLp_fourier_two hf.comp_neg (hf₂.comp_measurePreserving (Measure.measurePreserving_neg _))

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
