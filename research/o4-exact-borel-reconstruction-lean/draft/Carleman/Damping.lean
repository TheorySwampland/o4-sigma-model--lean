module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import O4.Carleman.Entry
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Swapping the order of a resolvent and a uniform coercive inverse

For a symmetric contraction \(L\), a contraction \(M\) and
\(\operatorname{Re}(M^2) \ge -q\) with \(0\le q<1\), the inverse of
\(I + M L^2 M\) has norm at most \(1+(1-q)^{-1}\).
The product switch also applies to the manuscript's continuum factorization.
-/

@[expose] public section
open scoped ComplexInnerProductSpace NNReal Ring

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- Algebraic inverse identity, valid without commutativity or any norm assumption. -/
theorem swap_inverse {R : Type*} [Ring R] {X Y : R} (h : IsUnit (1 + Y * X)) :
    IsUnit (1 + X * Y) ∧ (1 + X * Y)⁻¹ʳ = 1 - X * (1 + Y * X)⁻¹ʳ * Y := by
  let Z := (1 + Y * X)⁻¹ʳ
  have hL : (1 + X * Y) * (1 - X * Z * Y) = 1 := by
    calc
      _ = 1 + X * Y - X * ((1 + Y * X) * Z) * Y := by noncomm_ring
      _ = 1 := by rw [show (1 + Y * X) * Z = 1 from Ring.mul_inverse_cancel _ h,
        mul_one, add_sub_cancel_right]
  have hR : (1 - X * Z * Y) * (1 + X * Y) = 1 := by
    calc
      _ = 1 + X * Y - X * (Z * (1 + Y * X)) * Y := by noncomm_ring
      _ = 1 := by rw [show Z * (1 + Y * X) = 1 from Ring.inverse_mul_cancel _ h,
        mul_one, add_sub_cancel_right]
  let u : Rˣ := ⟨1 + X * Y, 1 - X * Z * Y, hL, hR⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The inverse estimate gained from an accretive lower bound. -/
theorem inverse_of_inner_bound [CompleteSpace E] {A : E →L[ℂ] E} {c : ℝ} (hc : 0 < c)
    (hA : ∀ f : E, ‖f‖ ^ 2 * c ≤ (⟪A f, f⟫).re) :
    IsUnit A ∧ ‖A⁻¹ʳ‖ ≤ c⁻¹ := by
  let b : ℝ≥0 := ⟨c, hc.le⟩
  have hb : 0 < b := hc
  have h (f : E) : ‖f‖ ^ 2 * b ≤ ‖⟪A f, f⟫‖ :=
    (hA f).trans (Complex.re_le_norm _)
  have hu := A.isUnit_of_forall_le_norm_inner_map hb h
  refine ⟨hu, (A⁻¹ʳ).opNorm_le_bound (by positivity) fun x => ?_⟩
  have h₁ := (A.antilipschitz_of_forall_le_inner_map hb h).le_mul_norm
    (map_zero A) (A⁻¹ʳ x)
  have hx : A (A⁻¹ʳ x) = x :=
    congrArg (fun T : E →L[ℂ] E => T x) (Ring.mul_inverse_cancel A hu)
  rw [hx, NNReal.coe_inv] at h₁
  exact h₁

theorem swap_inverse_bound {X Y : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (h : IsUnit (1 + Y * X)) :
    IsUnit (1 + X * Y) ∧ ‖(1 + X * Y)⁻¹ʳ‖ ≤ 1 + ‖(1 + Y * X)⁻¹ʳ‖ := by
  obtain ⟨hu, heq⟩ := swap_inverse h
  refine ⟨hu, ?_⟩
  rw [heq]
  refine (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_le) ?_)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hY).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hX)

/-- A norm estimate that remains valid when neither contraction is compact. -/
theorem damped_inverse_bound [CompleteSpace E] {L M : E →L[ℂ] E} {q : ℝ}
    (hL : ‖L‖ ≤ 1) (hM : ‖M‖ ≤ 1) (hS : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫)
    (hq : 0 ≤ q) (h1 : q < 1) (hR : ∀ g : E, -q * ‖g‖ ^ 2 ≤ (⟪M (M g), g⟫).re) :
    IsUnit (1 + M * (L * L) * M) ∧
      ‖(1 + M * (L * L) * M)⁻¹ʳ‖ ≤ 1 + (1 - q)⁻¹ := by
  have hA (f : E) :
      ‖f‖ ^ 2 * (1 - q) ≤ (⟪(1 + L * M * (M * L)) f, f⟫).re := by
    change ‖f‖ ^ 2 * (1 - q) ≤ (⟪f + L (M (M (L f))), f⟫).re
    rw [inner_add_left, Complex.add_re, hS]
    have ht : (⟪f, f⟫).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
    have hn : ‖L f‖ ≤ ‖f‖ :=
      (L.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    have hqf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hq
    linarith only [ht, hqf, hR (L f)]
  have hLM : ‖L * M‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hM).trans hL)
  have hML : ‖M * L‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hL).trans hM)
  obtain ⟨hu, hb⟩ := inverse_of_inner_bound (sub_pos.mpr h1) hA
  obtain ⟨hu', hb'⟩ := swap_inverse_bound hML hLM hu
  rw [show M * (L * L) * M = (M * L) * (L * M) by simp only [mul_assoc]]
  exact ⟨hu', hb'.trans (add_le_add le_rfl hb)⟩

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
end

/-!
# Uniform estimate on the rotated leading equation

Rotating the spatial variable replaces the real damping by
\(M_z(x)=\exp(-z x/2)\), with \(\Re z>0\).
The explicit lower bound for the real part of \(M_z^2\) gives a direct
coercive argument after switching the Laplace factors. Norm-continuity
and compact-perturbation arguments are unnecessary for this step.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal Ring

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

theorem complex_norm_sq (f : HC) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (ae_of_all μ fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

/-- Rotated exponential weight. -/
def attenuation (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-z * ((x / 2 : ℝ) : ℂ))

theorem norm_attenuation (z : ℂ) (x : ℝ) :
    ‖attenuation z x‖ = Real.exp (-z.re * (x / 2)) := by
  rw [attenuation, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]

theorem attenuation_bound {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 < x) :
    ‖attenuation z x‖ ≤ 1 := by
  rw [norm_attenuation, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (by positivity)

theorem attenuation_memLp {z : ℂ} (hz : 0 < z.re) : MemLp (attenuation z) ∞ μ :=
  memLp_top_of_bound (by unfold attenuation; fun_prop) 1 (ae_pos.mono fun _ hx =>
    attenuation_bound hz hx)

theorem attenuation_sq (z : ℂ) (x : ℝ) :
    attenuation z x * attenuation z x = Complex.exp (-z * (x : ℂ)) := by
  rw [attenuation, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, add_halves]

/-- A majorant for the negative real part, uniform on vertical strips with bounded
imaginary part. -/
def loss (ε K : ℝ) := Real.exp (-(ε / (K + 1)))

theorem loss_pos (ε K : ℝ) : 0 < loss ε K := Real.exp_pos _

theorem loss_lt_one {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) : loss ε K < 1 := by
  rw [loss, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (by positivity)

theorem attenuation_sq_lower {ε K : ℝ} {z : ℂ}
    (hε : 0 < ε) (hz : ε ≤ z.re) (hi : |z.im| ≤ K) {x : ℝ} (hx : 0 < x) :
    -loss ε K ≤ (attenuation z x * attenuation z x).re := by
  have hK := (abs_nonneg _).trans hi
  have hK1 : 0 < K + 1 := by positivity
  rw [attenuation_sq, Complex.exp_re, Complex.re_mul_ofReal, Complex.im_mul_ofReal,
    Complex.neg_re, Complex.neg_im]
  by_cases h : x ≤ (K + 1)⁻¹
  · have hb : |-z.im * x| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hx]
      calc
        _ ≤ (K + 1) * (K + 1)⁻¹ :=
          mul_le_mul (by linarith) h hx.le hK1.le
        _ = 1 := mul_inv_cancel₀ hK1.ne'
        _ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact (neg_nonpos.mpr (loss_pos ε K).le).trans (mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_mem_Icc (abs_le.mp hb)))
  · have hab : Real.exp (-z.re * x) ≤ loss ε K := by
      rw [loss, Real.exp_le_exp, neg_mul, neg_le_neg_iff, div_eq_mul_inv]
      exact mul_le_mul hz (le_of_not_ge h) (by positivity) (hε.le.trans hz)
    calc
      _ ≤ -(Real.exp (-z.re * x)) := neg_le_neg hab
      _ = Real.exp (-z.re * x) * (-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (Real.exp_pos _).le

/-- The rotated multiplier, extended by zero off the open right half-plane. -/
def complexDamp (z : ℂ) : HC →L[ℂ] HC :=
  if hz : 0 < z.re then multiply (attenuation_memLp hz) else 0

theorem complexDamp_apply {z : ℂ} (hz : 0 < z.re) (f : HC) :
    ∀ᵐ x ∂μ, complexDamp z f x = attenuation z x * f x := by
  rw [complexDamp, dite_eq_left hz]
  exact multiply_apply (attenuation_memLp hz) f

theorem norm_complexDamp {z : ℂ} (hz : 0 < z.re) : ‖complexDamp z‖ ≤ 1 := by
  rw [complexDamp, dite_eq_left hz]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (multiply_bound (attenuation_memLp hz) (ae_pos.mono fun _ hx => attenuation_bound hz hx))

theorem complexDamp_sq_lower {ε K : ℝ} {z : ℂ}
    (hε : 0 < ε) (hz : ε ≤ z.re) (hi : |z.im| ≤ K) (f : HC) :
    -loss ε K * ‖f‖ ^ 2 ≤ (⟪complexDamp z (complexDamp z f), f⟫).re := by
  let g := complexDamp z (complexDamp z f)
  have hint : Integrable (fun x => (⟪g x, f x⟫).re) μ := (L2.integrable_inner g f).re
  have hre : (⟪g, f⟫).re = ∫ x, (⟪g x, f x⟫).re ∂μ := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner g f)).symm
  change -loss ε K * ‖f‖ ^ 2 ≤ (⟪g, f⟫).re
  rw [hre, complex_norm_sq, ← integral_const_mul]
  apply integral_mono_ae (((Lp.memLp f).norm.integrable_sq).const_mul _) hint
  have hpos := hε.trans_le hz
  filter_upwards [ae_pos, complexDamp_apply hpos (complexDamp z f),
    complexDamp_apply hpos f] with x hx hd hd'
  change _ ≤ (⟪complexDamp z (complexDamp z f) x, f x⟫).re
  rw [hd, hd', ← mul_assoc]
  change _ ≤ (⟪(attenuation z x * attenuation z x) • f x, f x⟫).re
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow (K := ℂ)]
  change _ ≤ (conj (attenuation z x * attenuation z x) * ((‖f x‖ ^ 2 : ℝ) : ℂ)).re
  rw [Complex.re_mul_ofReal, Complex.conj_re]
  exact mul_le_mul_of_nonneg_right (attenuation_sq_lower hε hz hi hx) (sq_nonneg _)

theorem rotated_inverse_bound {L : HC →L[ℂ] HC}
    (hL : ‖L‖ ≤ 1) (hS : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫)
    {ε K : ℝ} {z : ℂ} (hε : 0 < ε) (hz : ε ≤ z.re) (hi : |z.im| ≤ K) :
    IsUnit (1 + complexDamp z * (L * L) * complexDamp z) ∧
      ‖(1 + complexDamp z * (L * L) * complexDamp z)⁻¹ʳ‖ ≤ 1 + (1 - loss ε K)⁻¹ :=
  damped_inverse_bound hL (norm_complexDamp (hε.trans_le hz)) hS
    (loss_pos _ _).le (loss_lt_one hε ((abs_nonneg _).trans hi))
    (complexDamp_sq_lower hε hz hi)

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
