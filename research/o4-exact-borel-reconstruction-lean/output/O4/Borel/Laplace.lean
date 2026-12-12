module

public import O4.Borel.Uniqueness
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Passage from the Bochner integral to the prescribed lateral limit

The positive-real part condition is used with the diameter of a tangent
disc, so the short interval is allowed to shrink with the angle.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

lemma ray_eq (θ t : ℝ) : ray θ t = (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [ray, mul_comm Complex.I, mul_comm]

lemma ray_tangent (θ : ℝ) : ray θ 1 = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [ray_eq, Complex.ofReal_one, one_mul]

lemma ray_norm {θ t : ℝ} (ht : 0 ≤ t) : ‖ray θ t‖ = t := by
  rw [ray_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma re_ray_quotient_gt {θ v d : ℝ} (hd : 0 < d) (hv : v ∈ Ioo 0 (Real.cos θ * d)) :
    1 / d < (Complex.exp ((θ : ℂ) * Complex.I) / (v : ℂ)).re := by
  rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re, div_lt_div_iff₀ hd hv.1, one_mul]
  exact hv.2

lemma upper_cos_pos {θ δ : ℝ} (hδ : δ ≤ Real.pi / 2) (hθ : θ ∈ Ioo 0 δ) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.trans_le hδ⟩

/-- Both tangent factors and the constant term are kept explicitly. -/
theorem tendsto_ray_integral {θ v : ℝ} {φ : ℂ → ℂ} (c : ℂ)
    (hint : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (v : ℂ))) •
        φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Ioi 0)) :
    Tendsto (fun R : ℝ => c +
      ∫ t in (0 : ℝ)..R, Complex.exp (-ray θ t / (v : ℂ)) * φ (ray θ t) * ray θ 1)
      atTop (𝓝 (c + Complex.exp ((θ : ℂ) * Complex.I) •
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (v : ℂ))) •
            φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have h' := (h.mul_const (Complex.exp ((θ : ℂ) * Complex.I))).const_add c
  simp only [ray_eq, Complex.ofReal_one, one_mul, neg_div, intervalIntegral.integral_mul_const, smul_eq_mul]
  rw [mul_comm (Complex.exp ((θ : ℂ) * Complex.I))]
  simpa only [id_eq, smul_eq_mul] using h'

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
