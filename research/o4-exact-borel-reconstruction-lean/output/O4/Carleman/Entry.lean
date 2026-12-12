module

public import O4.Carleman.Coefficient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BBV (59) as the coefficient of a bilinear pairing

The kernel degree and the rational denominator degree first combine into the
output vector. Its convolution with the solution is one degree below the
corresponding nonconstant coefficient of the entry. All moments exist as
Bochner integrals, including for an arbitrary square-integrable input.
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

open Finset

/-- Complex Hilbert space for the continued equation. -/
abbrev HC := Lp ℂ 2 μ

/-- Real input functions viewed as complex-valued functions on the same half-line. -/
def embed : H →L[ℝ] HC := Complex.ofRealCLM.compLpL 2 μ

theorem embed_apply (f : H) : ∀ᵐ x ∂μ, embed f x = (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

theorem norm_embed (f : H) : ‖embed f‖ = ‖f‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [embed_apply f] with x hx
  rw [hx, Complex.norm_real]

theorem pairing_embed (f g : H) :
    pairing (embed f) (embed g) = (pairing f g : ℂ) := by
  rw [pairing_apply, pairing_apply, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [embed_apply f, embed_apply g] with x hx hy
  rw [hx, hy, Complex.ofReal_mul]

/-- An output vector with kernel degree \(j\) and denominator degree \(r\). -/
def outputAtom (b j r : ℕ) : H :=
  (kernelCoeff j / (π * index b ^ (r + 1))) • vector (j + r)

theorem outputAtom_apply (b j r : ℕ) (f : H) :
    ∀ᵐ y ∂μ, outputAtom b j r y * f y =
      exp (-y / 2) * kernelCoeff j * y ^ j * f y * y ^ r / (π * index b ^ (r + 1)) := by
  unfold outputAtom
  filter_upwards [Lp.coeFn_smul (kernelCoeff j / (π * index b ^ (r + 1)))
    (vector (j + r)), vector_apply (j + r)] with y hy h
  rw [hy, Pi.smul_apply, smul_eq_mul, h, moment, pow_add]
  ring

theorem integrable_entry (b j r : ℕ) (f : H) :
    Integrable (fun y => exp (-y / 2) * kernelCoeff j * y ^ j * f y * y ^ r /
      (π * index b ^ (r + 1))) μ :=
  ((Lp.memLp (outputAtom b j r)).integrable_mul (Lp.memLp f)).congr
    (outputAtom_apply b j r f)

theorem outputAtom_pair (b j r : ℕ) (f : H) :
    pairing (outputAtom b j r) f =
      ∫ y in Ioi (0 : ℝ), exp (-y / 2) * kernelCoeff j * y ^ j * f y * y ^ r /
        (π * index b ^ (r + 1)) := by
  rw [pairing_apply]
  exact integral_congr_ae (outputAtom_apply b j r f)

theorem outputAtom_bound (b j r : ℕ) :
    ‖outputAtom b j r‖ ≤ (|kernelCoeff j| / π) *
      (2 ^ (j + r) * ((j + r).factorial : ℝ)) := by
  rw [outputAtom, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_pos Real.pi_pos]
  have h : π ≤ π * |index b| ^ (r+1) :=
    le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ (one_le_abs_index b))
  exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) Real.pi_pos h)
    (vector_bound _) (norm_nonneg _) (by positivity)

/-- Order \(n\) of the output vector before the external factor \(v\). -/
def outputCoefficient (b n : ℕ) : H := ∑ j ∈ range (n+1), outputAtom b j (n-j)

theorem outputCoefficient_bound (b n : ℕ) :
    ‖outputCoefficient b n‖ ≤
      (∑ j ∈ range (n+1), |kernelCoeff j| / π) * (2 ^ n * (n.factorial : ℝ)) := by
  rw [outputCoefficient, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simpa only [Nat.add_sub_of_le hj'] using outputAtom_bound b j (n-j)

/-- Reindexing a triangular sum by the output and solution degrees. -/
theorem sum_by_output_degree {E : Type*} [AddCommMonoid E] (m : ℕ) (F : ℕ → ℕ → ℕ → E) :
    (∑ j ∈ range (m+1), ∑ k ∈ range (m-j+1), F j k (m-j-k)) =
      ∑ n ∈ range (m+1), ∑ j ∈ range (n+1), F j (m-n) (n-j) := by
  calc
    _ = ∑ k ∈ range (m+1), ∑ j ∈ range (m-k+1), F j k (m-j-k) := by
      apply sum_comm'
      intro x y
      simp only [Finset.mem_range]
      omega
    _ = _ := by
      rw [← sum_range_reflect (fun k => ∑ j ∈ range (m-k+1), F j k (m-j-k)) (m+1)]
      refine sum_congr rfl ?_
      intro n hn
      have hn' := Finset.mem_range.mp hn
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega : n ≤ m)]
      refine sum_congr rfl ?_
      intro j _
      rw [show m - j - (m - n) = n - j by omega]

theorem basisEntry_constant (p : WeightedBasis) (a b : ℕ) :
    PowerSeries.coeff 0 (basisEntry p a b) = (((index a + index b)⁻¹ : ℝ) : ℂ) := by
  rw [basisEntry, PowerSeries.coeff_mk]

theorem basisEntry_succ (p : WeightedBasis) (a b m : ℕ) :
    PowerSeries.coeff (m + 1) (basisEntry p a b) =
      ((∑ n ∈ range (m + 1), pairing (outputCoefficient b n) (p a (m-n)) : ℝ) : ℂ) := by
  simp only [basisEntry, PowerSeries.coeff_mk]
  apply congrArg Complex.ofReal
  simp_rw [← outputAtom_pair]
  rw [sum_by_output_degree m (fun j k r => pairing (outputAtom b j r) (p a k))]
  refine sum_congr rfl ?_
  intro n _
  rw [outputCoefficient, map_sum, _root_.sum_apply]

theorem basisEntry_succ_complex (p : WeightedBasis) (a b m : ℕ) :
    PowerSeries.coeff (m + 1) (basisEntry p a b) =
      ∑ n ∈ range (m + 1), pairing (embed (outputCoefficient b n)) (embed (p a (m-n))) := by
  simp only [basisEntry_succ, pairing_embed, Complex.ofReal_sum]

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
