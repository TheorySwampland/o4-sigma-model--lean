module

public import O4.Hankel.Boundary
public import O4.Contour.Rotate
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Boundary forms computed on a total set

The extra argument 'none' denotes the source on the opposite half-line.
The Fourier convention in this module has frequency ξ. Its conversion to
the Borel contour uses the Jacobian 1/(2π). The two conjugate integrals
supply the remaining factor 2.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open Complex MeasureTheory Filter Set Contour
open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section

abbrev Rate := Ioi (0 : ℝ)
abbrev Probe := Option Rate

def vector : Probe → Frequency
  | none => pole
  | some a => N (test a.property)

def rational : Probe → ℂ → ℂ
  | none, z => (1 - z)⁻¹
  | some a, z => ((a.val : ℂ) + z)⁻¹

theorem rational_star (a : Probe) (z : ℂ) : conj (rational a z) = rational a (conj z) := by
  cases a <;> simp [rational]

theorem vector_ae (a : Probe) :
    ∀ᵐ ξ : ℝ, vector a ξ = rational a (I * (angular ξ : ℂ)) := by
  cases a with
  | none => simpa only [vector, rational, one_div] using pole_ae
  | some a => exact N_test _

theorem test_operator_ext {P Q : HalfLine →L[ℂ] HalfLine}
    (h : ∀ a b : Rate, ⟪test a.property, P (test b.property)⟫_ℂ =
      ⟪test a.property, Q (test b.property)⟫_ℂ) : P = Q := by
  apply ContinuousLinearMap.ext
  intro x
  apply test_ext
  intro a ha
  have he : P.adjoint (test ha) = Q.adjoint (test ha) := by
    apply test_ext
    intro b hb
    rw [P.adjoint_inner_right, Q.adjoint_inner_right, ← inner_conj_symm (P (test hb)) (test ha),
      ← inner_conj_symm (Q (test hb)) (test ha)]
    exact congrArg (conj : ℂ → ℂ) (h ⟨a,ha⟩ ⟨b,hb⟩)
  rw [← P.adjoint_inner_left, ← Q.adjoint_inner_left, he]

def form (B : ℝ) (R : ℂ → ℂ) (a b : Probe) (z : ℂ) : ℂ :=
  exp (-(2 * (B : ℂ)) * z) * R z * rational a z * rational b z

theorem directed_angular (f : ℂ → ℂ) :
    (∫ ξ in Ioi (0 : ℝ), I * f (I * (angular ξ : ℂ))) =
      directed f I / (2 * (Real.pi : ℂ)) := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ ↦ I * f (I * (t : ℂ))) 0 Real.two_pi_pos
  rw [mul_zero, real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat, inv_mul_eq_div] at h
  exact h

/-- Integrate the negative-frequency half and use its reflected conjugate. -/
theorem real_of_reflection {g : ℝ → ℂ} (hi : Integrable g)
    (he : ∀ ξ, g ξ = conj (g (-ξ))) (f : ℂ → ℂ)
    (h : ∀ ξ > (0 : ℝ), g (-ξ) = I * f (I * (angular ξ : ℂ))) :
    (∫ ξ, g ξ) = (((directed f I / (Real.pi : ℂ)).re : ℝ) : ℂ) := by
  have h₁ : (∫ ξ in Ioi (0 : ℝ), g (-ξ)) = directed f I / (2 * (Real.pi : ℂ)) :=
    (setIntegral_congr_fun measurableSet_Ioi h).trans (directed_angular f)
  have h₂ : (∫ ξ in Ioi (0 : ℝ), g ξ) = conj (directed f I / (2 * (Real.pi : ℂ))) := by
    rw [← h₁, ← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ he ξ
  have h₃ : (∫ ξ in Iic (0 : ℝ), g ξ) = directed f I / (2 * (Real.pi : ℂ)) := by
    simpa only [integral_comp_neg_Ioi, neg_zero] using h₁
  rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi, h₂, h₃,
    show directed f I / (2 * (Real.pi : ℂ)) = (directed f I / (Real.pi : ℂ)) / 2 by ring,
    map_div₀, map_ofNat, ← add_div, add_comm, Complex.add_conj, ofReal_mul, ofReal_ofNat]
  ring

theorem pairing_of_symbol {m : ℝ → ℂ} (hm : MemLp m ∞ volume)
    (hs : ∀ ξ, m (-ξ) = conj (m ξ)) (B : ℝ) (R : ℂ → ℂ)
    (hp : ∀ ξ > (0 : ℝ), m (-ξ) =
      shift B (-angular ξ) * (I * R ((angular ξ : ℂ) * I))) (a b : Probe) :
    ⟪vector a, weightedReflection hm (vector b)⟫_ℂ =
      (((directed (form B R a b) I / (Real.pi : ℂ)).re : ℝ) : ℂ) := by
  let g := fun ξ : ℝ ↦ m ξ * rational b (-(I * (angular ξ : ℂ))) *
    rational a (-(I * (angular ξ : ℂ)))
  have he : (fun ξ : ℝ ↦ ⟪vector a ξ, weightedReflection hm (vector b) ξ⟫_ℂ)
      =ᵐ[volume] g := by
    have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [vector_ae a, hn.ae (vector_ae b), weightedReflection_apply hm (vector b)]
      with ξ ha hb hm'
    change vector b (-ξ) = rational b (I * (angular (-ξ) : ℂ)) at hb
    rw [RCLike.inner_apply, ha, hm', hb, angular_neg, ofReal_neg, mul_neg]
    simp [Complex.star_def, rational_star, g]
  rw [L2.inner_def, integral_congr_ae he]
  refine real_of_reflection ((L2.integrable_inner (𝕜 := ℂ) (vector a) (weightedReflection hm (vector b))).congr he) ?_ _ ?_
  · intro ξ
    simp [g, hs, angular_neg, rational_star]
  · intro ξ hξ
    have ht : shift B (-angular ξ) = exp (-(2 * (B : ℂ)) * (I * (angular ξ : ℂ))) := by
      rw [shift, ofReal_neg]
      congr 1
      ring
    simp only [g, hp ξ hξ, ht, form, angular_neg, ofReal_neg, mul_neg, neg_neg]
    rw [mul_comm (angular ξ : ℂ) I]
    ring

theorem pairing_at_axis (B : ℝ) (a b : Probe) :
    ⟪vector a, J B (vector b)⟫_ℂ =
      (((directed (form B gammaRatio a b) I / (Real.pi : ℂ)).re : ℝ) : ℂ) := by
  refine pairing_of_symbol (symbol_mem B) (symbol_neg B) B gammaRatio ?_ a b
  intro ξ hξ
  have h : 0 < angular ξ := mul_pos Real.two_pi_pos hξ
  simp [symbol, angular_neg, side, h, h.not_gt, phase]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
