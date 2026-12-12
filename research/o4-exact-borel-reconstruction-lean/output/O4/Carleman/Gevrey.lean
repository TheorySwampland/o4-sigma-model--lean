module

public import O4.Carleman.Equation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Gevrey expansion of a weighted entry on a coupling cone

The estimate holds on an arbitrary small cone in the coupling variable
with the scaled ray separated from the real line. No tangent disc is
required at this stage. The exact BBV coefficient sequence comes from
the dilation theorem, independent of the chosen dilation.
-/

@[expose] public section

open Set O4.Gevrey Asymptotics
open scoped Real Ring

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- For arbitrary sets it suffices to supply coefficient estimates for
the first argument and uniform remainder bounds for both arguments. -/
theorem uniform_bilinear {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {S : Set ℂ} {f : ℂ → E} {g : ℂ → F} {c : ℕ → E} {d : ℕ → F} {A M : ℝ}
    (L : E →L[ℂ] F →L[ℂ] G) (hf : Estimate S f c A M) (hg : HasUniformGevrey1On S g d) :
    HasUniformGevrey1On S (fun u => L (f u) (g u)) (conv L c d) := by
  obtain ⟨B, hB, N, hN, he⟩ := hasUniformGevrey1On_iff.mp hg
  have hf' := hf.enlarge (le_max_left M N)
  have hA := hf'.amplitude
  have hM := hf'.rate
  refine hasUniformGevrey1On_iff.mpr
    ⟨‖L‖*A*B + 1, by positivity, 2 * max M N, by positivity, fun n u hu => ?_⟩
  have hy (k : ℕ) : ‖g u - trunc d k u‖ ≤ scale B (max M N) k u :=
    (he k u hu).trans (scale_mono hB.le hN.le le_rfl (le_max_right M N) k u)
  exact (bound_conv L hA.le hB.le hM.le hf'.coeff (hf'.error u hu) hy n).trans
    (scale_mono (by positivity) (by positivity) (le_add_of_nonneg_right zero_le_one) le_rfl n u)

variable {z : ℂ} {η δ K : ℝ} {S : Set ℂ}

theorem actualSolution_uniform (hz : 0 < z.re) (hδ : 0 < δ) (hπ : δ < π)
    (hK : 0 < K) (hL : ∀ f, ‖f‖ ≤ K * ‖rotatedOperator z 0 f‖)
    (hS : ∀ u ∈ S, RayWindow z δ u)
    (hU : ∀ u ∈ S, IsUnit (actualOperator z (u*z)))
    (hT : ∀ u ∈ S, ∀ f, ‖f‖ ≤ K * ‖actualOperator z (u*z) f‖) (a : ℕ) :
    HasUniformGevrey1On S (fun u => actualSolution z (u*z) a) (rotatedBasis z a) := by
  obtain ⟨_, _, hA⟩ := actualOperator_estimate hz hδ hπ hS
  obtain ⟨_, _, hB⟩ := actualSource_estimate hz hδ hπ hS a
  exact (rotatedBasis_solves hz a).uniform hK hL hT
    (fun u hu => actualSolution_eq (hU u hu) a) hA hB

/-- Include the external Jacobian and the constant coefficient. -/
theorem actualEntry_uniform (hz : 0 < z.re) (hδ : 0 < δ) (hπ : δ < π)
    (hK : 0 < K) (hL : ∀ f, ‖f‖ ≤ K * ‖rotatedOperator z 0 f‖)
    (hS : ∀ u ∈ S, RayWindow z δ u)
    (hU : ∀ u ∈ S, IsUnit (actualOperator z (u*z)))
    (hT : ∀ u ∈ S, ∀ f, ‖f‖ ≤ K * ‖actualOperator z (u*z) f‖)
    {R : ℝ} (hR : ∀ u ∈ S, ‖u‖ ≤ R) (a b : ℕ) :
    HasUniformGevrey1On S (fun u => actualEntry z (u*z) a b)
      (formalCoeff (basisEntry basis a b)) := by
  obtain ⟨_, _, ho⟩ := actualOutput_estimate hz hδ hπ hS b
  have hs := actualSolution_uniform hz hδ hπ hK hL hS hU hT a
  have hp := uniform_bilinear pairing ho hs
  have hj := HasUniformGevrey1On.id_smul_of_norm_le hR (hp.smul z)
  let b₀ := (((index a + index b)⁻¹ : ℝ) : ℂ)
  have he := (HasUniformGevrey1On.const S b₀).add hj
  let c := conv pairing (rotatedOutput z b) (rotatedBasis z a)
  have hc : (fun k : ℕ => (if k = 0 then b₀ else 0) + (if k = 0 then 0 else z • c (k-1))) =
      formalCoeff (basisEntry basis a b) := by
    funext n
    cases n with
    | zero => simp [formalCoeff, basisEntry_constant, b₀]
    | succ n =>
      simpa [formalCoeff, c, rotatedReadout, smul_eq_mul] using rotatedReadout_eq_coeff hz a b n
  rw [← hc]
  simpa only [actualEntry, actualSolution, b₀, c, smul_eq_mul, mul_assoc] using he

/-- All labels use the same cone radius and the same inverse bound. -/
theorem upperCone_regular (hz : 0 < z.re) (hη : 0 < η) (hi : η < z.im) :
    ∃ r δ K : ℝ, 0 < r ∧ 0 < δ ∧ δ < π ∧ 0 < K ∧
      (∀ f, ‖f‖ ≤ K * ‖rotatedOperator z 0 f‖) ∧
      ∀ u ∈ upperCone z η r, RayWindow z δ u ∧ Admissible z (u*z) ∧
        IsUnit (actualOperator z (u*z)) ∧ ∀ f, ‖f‖ ≤ K * ‖actualOperator z (u*z) f‖ := by
  obtain ⟨δ, r₀, hδ, hπ, hr₀, hw⟩ := upperCone_window hz hη hi
  obtain ⟨r₁, K, hr₁, hK, hL, hT⟩ := actualOperator_small hz hδ hπ
  refine ⟨min r₀ r₁, δ, K, lt_min hr₀ hr₁, hδ, hπ, hK, hL, ?_⟩
  rintro u ⟨hu, ha⟩
  have h := hw u ⟨(lt_min_iff.mp hu).1, ha⟩
  exact ⟨h, h.admissible hz hδ, hT u h (lt_min_iff.mp hu).2⟩

theorem actualEntry_on_cone_regular (hz : 0 < z.re) (hη : 0 < η) (hi : η < z.im) :
    ∃ r > (0 : ℝ),
      (∀ u ∈ upperCone z η r, Admissible z (u*z) ∧ IsUnit (actualOperator z (u*z))) ∧
      ∀ a b : ℕ, DifferentiableOn ℂ (fun u => actualEntry z (u*z) a b) (upperCone z η r) ∧
        HasUniformGevrey1On (upperCone z η r) (fun u => actualEntry z (u*z) a b)
          (formalCoeff (basisEntry basis a b)) := by
  obtain ⟨r, δ, K, hr, hδ, hπ, hK, hL, h⟩ := upperCone_regular hz hη hi
  refine ⟨r, hr, fun u hu => ⟨(h u hu).2.1, (h u hu).2.2.1⟩, fun a b => ⟨?_, ?_⟩⟩
  · intro u hu
    have ha := analyticAt_actualEntry (Z := fun _ => z) (P := fun w => w*z)
      (u := u) (h u hu).2.1 (h u hu).2.2.1 analyticAt_const
      (analyticAt_id.fun_mul analyticAt_const) a b
    exact ha.differentiableAt.differentiableWithinAt
  · exact actualEntry_uniform hz hδ hπ hK hL (fun u hu => (h u hu).1)
      (fun u hu => (h u hu).2.2.1) (fun u hu => (h u hu).2.2.2)
      (R := r) (fun _ hu => hu.1.le) a b

/-- Analytic and uniform Gevrey control with the original locked power series. -/
theorem actualEntry_on_cone {z : ℂ} {η : ℝ} (hz : 0 < z.re) (hη : 0 < η)
    (hi : η < z.im) (a b : ℕ) :
    ∃ r > (0 : ℝ),
      let T := {u : ℂ | ‖u‖ < r ∧ η * ‖u‖ < (u*z).im}
      DifferentiableOn ℂ (fun u => actualEntry z (u*z) a b) T ∧
      Asymptotics.HasUniformGevrey1On T (fun u => actualEntry z (u*z) a b)
        (formalCoeff (basisEntry basis a b)) := by
  obtain ⟨r, hr, _, h⟩ := actualEntry_on_cone_regular hz hη hi
  exact ⟨r, hr, h a b⟩

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
