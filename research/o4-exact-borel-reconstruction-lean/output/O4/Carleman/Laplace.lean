module

public import O4.Carleman.Schur
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Factorization of the normalized Carleman kernel

The real Laplace transform is symmetric and bounded. Its square divided by
π is the integral operator with kernel \(1/(\pi(x+y))\), a positive contraction.
We establish absolute integrability before both Fubini exchanges.
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

theorem transform_congr {f g : ℝ → ℝ} (h : f =ᵐ[μ] g) (s : ℝ) :
    transform f s = transform g s :=
  integral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])

theorem transform_add {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {s : ℝ} (hs : 0 < s) :
    transform (f + g) s = transform f s + transform g s := by
  unfold transform
  simp_rw [Pi.add_apply, mul_add]
  exact integral_add (integrable_transform hf hs) (integrable_transform hg hs)

theorem transform_smul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    transform (c • f) s = c * transform f s := by
  unfold transform
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul _ _

def laplaceLinear : H →ₗ[ℝ] H where
  toFun f := (memLp_transform (Lp.memLp f)).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ae_pos, (memLp_transform (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((memLp_transform (Lp.memLp f)).toLp _)
        ((memLp_transform (Lp.memLp g)).toLp _),
      (memLp_transform (Lp.memLp f)).coeFn_toLp,
      (memLp_transform (Lp.memLp g)).coeFn_toLp] with s hs hsum hadd hf hg
    rw [hsum, hadd, Pi.add_apply, hf, hg, transform_congr (Lp.coeFn_add f g)]
    exact transform_add (Lp.memLp f) (Lp.memLp g) hs
  map_smul' c f := by
    apply Lp.ext
    change _ =ᵐ[μ] ⇑(c • ((memLp_transform (Lp.memLp f)).toLp _))
    filter_upwards [(memLp_transform (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_transform (Lp.memLp f)).toLp _),
      (memLp_transform (Lp.memLp f)).coeFn_toLp] with s hsm hmul hf
    rw [hsm, hmul, Pi.smul_apply, hf, transform_congr (Lp.coeFn_smul c f)]
    exact transform_smul _ _ _

theorem norm_sq (f : H) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [Real.inner_apply, sq]

theorem laplaceLinear_bound (f : H) : ‖laplaceLinear f‖ ≤ √π * ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq, mul_pow, Real.sq_sqrt Real.pi_pos.le, norm_sq]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_transform_sq_le (Lp.memLp f))
  exact ((memLp_transform (Lp.memLp f)).coeFn_toLp).mono fun s hs => congrArg (· ^ 2) hs

/-- The Laplace operator on the half-line. -/
def laplace : H →L[ℝ] H := laplaceLinear.mkContinuous (√π) laplaceLinear_bound

theorem laplace_apply (f : H) : ⇑(laplace f) =ᵐ[μ] transform f :=
  (memLp_transform (Lp.memLp f)).coeFn_toLp

theorem laplace_bound (f : H) : ‖laplace f‖ ≤ √π * ‖f‖ := laplaceLinear_bound f

theorem norm_laplace : ‖laplace‖ ≤ √π := laplace.opNorm_le_bound (by positivity) laplace_bound

/-- Absolute integrability of the Laplace pairing for all square-integrable inputs. -/
theorem integrable_pair {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (Function.uncurry fun x s => exp (-(x * s)) * f x * g s) (μ.prod μ) := by
  have hm : AEStronglyMeasurable
      (Function.uncurry fun x s => exp (-(x * s)) * f x * g s) (μ.prod μ) :=
    (((by fun_prop : Measurable (fun p : ℝ × ℝ => exp (-(p.1 * p.2)))).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_fst).mul hg.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_pos] with x hx
    refine ((integrable_transform hg hx).mul_const (f x)).congr (ae_of_all μ fun s => ?_)
    simp only [Function.uncurry_apply_pair, mul_comm s x]
    ring
  · refine (hf.norm.integrable_mul (memLp_transform hg.norm)).congr (ae_of_all μ fun x => ?_)
    rw [Pi.mul_apply, transform, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all μ fun s => ?_)
    simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_comm s x]
    ring

theorem laplace_symmetric (f g : H) : ⟪laplace f, g⟫ = ⟪f, laplace g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  simp_rw [Real.inner_apply]
  calc
    _ = ∫ s, ∫ x, exp (-(x * s)) * f x * g s ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [laplace_apply f] with s hs
      rw [hs, transform, integral_mul_const]
    _ = ∫ x, ∫ s, exp (-(x * s)) * f x * g s ∂μ ∂μ :=
      (integral_integral_swap (integrable_pair (Lp.memLp f) (Lp.memLp g))).symm
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [laplace_apply g] with x hx
      rw [hx, transform, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all μ fun s => ?_)
      dsimp only
      rw [mul_comm s x]
      ring

private theorem laplace_pair_row {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (a : ℝ) :
    (∫ s, exp (-(x * s)) * a * exp (-(s * z)) ∂μ) = a / (x + z) := by
  calc
    _ = ∫ s, exp (-(x + z) * s) * a ∂μ := by
      refine integral_congr_ae (ae_of_all μ fun s => ?_)
      dsimp only
      rw [mul_right_comm, ← Real.exp_add, show -(x * s) + -(s * z) = -(x + z) * s by ring]
    _ = _ := by
      rw [integral_mul_const, integral_exp_mul_Ioi (by linarith : -(x + z) < 0) 0]
      rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, mul_comm, div_eq_mul_inv]

theorem integrable_cauchy {f : ℝ → ℝ} (hf : MemLp f 2 μ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun x => f x / (x + z)) μ := by
  refine (integrable_pair hf (memLp_exponential hz)).integral_prod_left.congr ?_
  filter_upwards [ae_pos] with x hx
  exact laplace_pair_row hx hz (f x)

theorem transform_transform {f : ℝ → ℝ} (hf : MemLp f 2 μ) {z : ℝ} (hz : 0 < z) :
    transform (transform f) z = ∫ x, f x / (x + z) ∂μ := by
  calc
    _ = ∫ s, ∫ x, exp (-(x * s)) * f x * exp (-(s * z)) ∂μ ∂μ := by
      refine integral_congr_ae (ae_of_all μ fun s => ?_)
      dsimp only
      rw [integral_mul_const, mul_comm (exp (-(s * z)))]
      rfl
    _ = ∫ x, ∫ s, exp (-(x * s)) * f x * exp (-(s * z)) ∂μ ∂μ :=
      (integral_integral_swap (integrable_pair hf (memLp_exponential hz))).symm
    _ = _ := integral_congr_ae (ae_pos.mono fun x hx => laplace_pair_row hx hz (f x))

/-- The normalized Carleman operator. -/
def operator : H →L[ℝ] H := π⁻¹ • (laplace.comp laplace)

theorem operator_apply (f : H) :
    ∀ᵐ z ∂μ, operator f z = ∫ x, f x / (π * (z + x)) ∂μ := by
  filter_upwards [ae_pos, Lp.coeFn_smul π⁻¹ (laplace (laplace f)),
    laplace_apply (laplace f)] with z hz hsm hL
  change (π⁻¹ • laplace (laplace f) : H) z = _
  rw [hsm, Pi.smul_apply, smul_eq_mul, hL, transform_congr (laplace_apply f),
    transform_transform (Lp.memLp f) hz, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  dsimp only
  rw [add_comm z x, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

theorem operator_pair (f g : H) : ⟪operator f, g⟫ = π⁻¹ * ⟪laplace f, laplace g⟫ := by
  change ⟪π⁻¹ • laplace (laplace f), g⟫ = _
  rw [real_inner_smul_left, laplace_symmetric]

theorem operator_positive : operator.IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).2 ⟨?_, ?_⟩
  · intro f g
    change ⟪operator f, g⟫ = ⟪f, operator g⟫
    rw [real_inner_comm (operator g) f, operator_pair, operator_pair, real_inner_comm]
  · intro f
    rw [operator_pair, real_inner_self_eq_norm_sq]
    positivity

theorem operator_bound (f : H) : ‖operator f‖ ≤ ‖f‖ := by
  change ‖π⁻¹ • laplace (laplace f)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ π⁻¹)]
  calc
    _ ≤ π⁻¹ * (√π * (√π * ‖f‖)) := by
      exact mul_le_mul_of_nonneg_left ((laplace_bound _).trans
        (mul_le_mul_of_nonneg_left (laplace_bound f) (by positivity))) (by positivity)
    _ = ‖f‖ := by rw [← mul_assoc (√π), Real.mul_self_sqrt Real.pi_pos.le,
      inv_mul_cancel_left₀ Real.pi_pos.ne']

theorem norm_operator : ‖operator‖ ≤ 1 :=
  operator.opNorm_le_bound zero_le_one (fun f => by simpa using operator_bound f)

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
