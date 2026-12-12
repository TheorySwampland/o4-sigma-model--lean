module

public import O4.Carleman.Damping
public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Laplace transform, normalized Carleman operator and the rotated inverse

The complex \(L^2\) bound is the Hilbert–Carleman inequality of PaperLib.
The real pair-integrability lemma gives the precise Fubini hypotheses for
the complex symmetric pairing and kernel identity.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal Ring Real

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- Restrict the holomorphic half-plane transform to the positive real axis. -/
def complexTransform (f : ℝ → ℂ) (s : ℝ) := Complex.halfPlaneLaplace f (s : ℂ)

theorem complexTransform_eq (f : ℝ → ℂ) (s : ℝ) :
    complexTransform f s = ∫ x, (Real.exp (-(x*s)) : ℂ) * f x ∂μ := by
  rw [complexTransform, Complex.halfPlaneLaplace_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul,
    mul_comm (s : ℂ) (x : ℂ), mul_comm (f x)]

theorem memLp_complexTransform {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    MemLp (complexTransform f) 2 μ := by
  have hm : AEStronglyMeasurable (complexTransform f) μ := by
    have hm' : AEStronglyMeasurable
        (fun p : ℝ × ℝ => f p.2 * Complex.exp (-(p.1 : ℂ) * (p.2 : ℂ))) (μ.prod μ) :=
      hf.aestronglyMeasurable.comp_snd.mul (by fun_prop)
    exact hm'.integral_prod_right'
  exact (memLp_two_iff_integrable_sq_norm hm).2
    (Complex.integrableOn_norm_halfPlaneLaplace_sq_Ioi hf)

/-- The complex half-line Laplace transform as a linear endomorphism. -/
def complexLaplaceLinear : HC →ₗ[ℂ] HC where
  toFun f := (memLp_complexTransform (Lp.memLp f)).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ae_pos, (memLp_complexTransform (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((memLp_complexTransform (Lp.memLp f)).toLp _)
        ((memLp_complexTransform (Lp.memLp g)).toLp _),
      (memLp_complexTransform (Lp.memLp f)).coeFn_toLp,
      (memLp_complexTransform (Lp.memLp g)).coeFn_toLp] with s hs hsum hadd hf hg
    rw [hsum, hadd, Pi.add_apply, hf, hg, complexTransform, complexTransform, complexTransform,
      Complex.halfPlaneLaplace_congr_ae (Lp.coeFn_add f g)]
    exact Complex.halfPlaneLaplace_add (Lp.memLp f) (Lp.memLp g)
      (Complex.mem_openRightHalfPlane_iff.mpr hs)
  map_smul' c f := by
    apply Lp.ext
    change _ =ᵐ[μ] ⇑(c • ((memLp_complexTransform (Lp.memLp f)).toLp _))
    filter_upwards [(memLp_complexTransform (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_complexTransform (Lp.memLp f)).toLp _),
      (memLp_complexTransform (Lp.memLp f)).coeFn_toLp] with s hsm hmul hf
    rw [hsm, hmul, Pi.smul_apply, hf, complexTransform, complexTransform,
      Complex.halfPlaneLaplace_congr_ae (Lp.coeFn_smul c f), Complex.halfPlaneLaplace_smul,
      smul_eq_mul]

theorem complexLaplaceLinear_bound (f : HC) :
    ‖complexLaplaceLinear f‖ ≤ √π * ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [complex_norm_sq, mul_pow, Real.sq_sqrt Real.pi_pos.le, complex_norm_sq]
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (Complex.integral_Ioi_norm_halfPlaneLaplace_sq_le (Lp.memLp f))
  exact ((memLp_complexTransform (Lp.memLp f)).coeFn_toLp).mono fun s hs =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) hs

/-- Bounded Laplace transform on complex \(L^2\). -/
def complexLaplace : HC →L[ℂ] HC :=
  complexLaplaceLinear.mkContinuous (√π) complexLaplaceLinear_bound

theorem complexLaplace_apply (f : HC) : ⇑(complexLaplace f) =ᵐ[μ] complexTransform f :=
  (memLp_complexTransform (Lp.memLp f)).coeFn_toLp

theorem norm_complexLaplace : ‖complexLaplace‖ ≤ √π :=
  complexLaplace.opNorm_le_bound (by positivity) complexLaplaceLinear_bound

theorem complexLaplace_embed (f : H) : complexLaplace (embed f) = embed (laplace f) := by
  apply Lp.ext
  filter_upwards [complexLaplace_apply (embed f), embed_apply (laplace f),
    laplace_apply f] with s hL hE h
  rw [hL, hE, h, complexTransform_eq, transform, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [embed_apply f] with x hx
  rw [hx, Complex.ofReal_mul]

theorem integrable_complex_pair {f g : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (Function.uncurry fun x s =>
      (Real.exp (-(x * s)) : ℂ) * f x * g s) (μ.prod μ) := by
  refine (integrable_pair hf.norm hg.norm).mono' ?_ ?_
  · exact (((by fun_prop : Measurable (fun p : ℝ × ℝ =>
      (Real.exp (-(p.1 * p.2)) : ℂ))).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_fst).mul hg.aestronglyMeasurable.comp_snd
  filter_upwards with p
  obtain ⟨x,s⟩ := p
  simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), le_rfl]

theorem integral_complexTransform_swap {f g : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ s, complexTransform f s * g s ∂μ) = ∫ x, f x * complexTransform g x ∂μ := by
  calc
    _ = ∫ s, ∫ x, (Real.exp (-(x * s)) : ℂ) * f x * g s ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards with s
      rw [complexTransform_eq, integral_mul_const]
    _ = ∫ x, ∫ s, (Real.exp (-(x * s)) : ℂ) * f x * g s ∂μ ∂μ :=
      (integral_integral_swap (integrable_complex_pair hf hg)).symm
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [complexTransform_eq, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with s
      rw [mul_comm s x]
      ring

theorem complexLaplace_pairing (f g : HC) :
    pairing (complexLaplace f) g = pairing f (complexLaplace g) := by
  rw [pairing_apply, pairing_apply]
  refine Eq.trans (integral_congr_ae ?_)
    ((integral_complexTransform_swap (Lp.memLp f) (Lp.memLp g)).trans (integral_congr_ae ?_))
  · filter_upwards [complexLaplace_apply f] with x hx
    rw [hx]
  · filter_upwards [complexLaplace_apply g] with x hx
    rw [hx]

theorem complexTransform_conj (f : ℝ → ℂ) (s : ℝ) :
    conj (complexTransform f s) = complexTransform (star f) s := by
  rw [complexTransform_eq, complexTransform_eq, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards with x
  change conj _ = _ * conj (f x)
  rw [map_mul, Complex.conj_ofReal]

theorem complexLaplace_symmetric (f g : HC) :
    ⟪complexLaplace f, g⟫ = ⟪f, complexLaplace g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_)
    ((integral_complexTransform_swap (Lp.memLp f).star (Lp.memLp g)).trans
      (integral_congr_ae ?_))
  · filter_upwards [complexLaplace_apply f] with x hx
    rw [RCLike.inner_apply', hx, complexTransform_conj]
  · filter_upwards [complexLaplace_apply g] with x hx
    change conj (f x) * _ = _
    rw [RCLike.inner_apply', hx]

/-- The normalized Laplace factor whose square is the normalized Carleman kernel. -/
def normalizedLaplace : HC →L[ℂ] HC :=
  (((√π)⁻¹ : ℝ) : ℂ) • complexLaplace

theorem norm_normalizedLaplace : ‖normalizedLaplace‖ ≤ 1 := by
  rw [normalizedLaplace, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left norm_complexLaplace (by positivity : 0 ≤ (√π)⁻¹)).trans_eq
    (inv_mul_cancel₀ (by positivity))

theorem normalizedLaplace_symmetric (f g : HC) :
    ⟪normalizedLaplace f, g⟫ = ⟪f, normalizedLaplace g⟫ := by
  simp only [normalizedLaplace, _root_.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    complexLaplace_symmetric]

/-- The normalized Carleman operator over the complex numbers. -/
def complexOperator : HC →L[ℂ] HC := normalizedLaplace * normalizedLaplace

theorem complexOperator_eq :
    complexOperator = ((π : ℂ)⁻¹) • (complexLaplace * complexLaplace) := by
  apply ContinuousLinearMap.ext
  intro f
  change (((√π)⁻¹ : ℝ) : ℂ) • complexLaplace ((((√π)⁻¹ : ℝ) : ℂ) • complexLaplace f) =
    (π : ℂ)⁻¹ • complexLaplace (complexLaplace f)
  rw [map_smul, smul_smul,
    ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le, Complex.ofReal_inv]

theorem norm_complexOperator : ‖complexOperator‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) norm_normalizedLaplace).trans
    norm_normalizedLaplace)

theorem complexOperator_embed (f : H) : complexOperator (embed f) = embed (operator f) := by
  rw [complexOperator_eq]
  change (π : ℂ)⁻¹ • complexLaplace (complexLaplace (embed f)) =
    embed (π⁻¹ • laplace (laplace f))
  rw [complexLaplace_embed, complexLaplace_embed]
  let g := laplace (laplace f)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (π : ℂ)⁻¹ (embed g), embed_apply g, embed_apply (π⁻¹ • g),
    Lp.coeFn_smul π⁻¹ g] with x hs he h' hs'
  change ((π : ℂ)⁻¹ • embed g) x = embed (π⁻¹ • g) x
  rw [hs, Pi.smul_apply, he, h', hs', Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv]

/-- Uniform estimate for the leading term of the rotated weighted equation. -/
theorem leading_complex_bound {ε K : ℝ} {z : ℂ}
    (hε : 0 < ε) (hz : ε ≤ z.re) (hi : |z.im| ≤ K) :
    IsUnit (1 + complexDamp z * complexOperator * complexDamp z) ∧
      ‖(1 + complexDamp z * complexOperator * complexDamp z)⁻¹ʳ‖ ≤ 1 + (1 - loss ε K)⁻¹ :=
  rotated_inverse_bound norm_normalizedLaplace normalizedLaplace_symmetric hε hz hi

theorem leading_complex_unit {z : ℂ} (hz : 0 < z.re) :
    IsUnit (1 + complexDamp z * complexOperator * complexDamp z) :=
  (leading_complex_bound hz le_rfl le_rfl).1

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
end

/-!
# Complex Carleman kernel as a genuine half-line integral

We evaluate the double transform by testing the Laplace pairing against an
exponential. The previously established absolute Fubini estimate applies,
even when the first argument is only square-integrable.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Real InnerProductSpace

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- A complex exponential test vector with positive real frequency. -/
def testExponential (z x : ℝ) : ℂ := (Real.exp (-(x*z)) : ℂ)

theorem memLp_testExponential {z : ℝ} (hz : 0 < z) : MemLp (testExponential z) 2 μ :=
  (memLp_exponential hz).ofReal

theorem complexTransform_testExponential {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    complexTransform (testExponential z) x = ((z : ℂ) + (x : ℂ))⁻¹ := by
  calc
    _ = ∫ s in Ioi (0 : ℝ), (Real.exp (-(z + x) * s) : ℂ) := by
      rw [complexTransform_eq]
      refine integral_congr_ae ?_
      filter_upwards with s
      rw [testExponential, ← Complex.ofReal_mul, ← Real.exp_add,
        show -(s * x) + -(s * z) = -(z + x) * s by ring]
    _ = _ := by
      rw [integral_complex_ofReal, integral_exp_mul_Ioi (by linarith : -(z + x) < 0) 0,
        mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, Complex.ofReal_inv,
        Complex.ofReal_add]

theorem integrable_complex_cauchy {f : ℝ → ℂ} (hf : MemLp f 2 μ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun x => f x / ((z : ℂ) + (x : ℂ))) μ := by
  refine (hf.integrable_mul (memLp_complexTransform (memLp_testExponential hz))).congr ?_
  filter_upwards [ae_pos] with x hx
  rw [Pi.mul_apply, complexTransform_testExponential hx hz, div_eq_mul_inv]

theorem complexTransform_twice {f : ℝ → ℂ} (hf : MemLp f 2 μ) {z : ℝ} (hz : 0 < z) :
    complexTransform (complexTransform f) z =
      ∫ x, f x / ((z : ℂ) + (x : ℂ)) ∂μ := by
  calc
    _ = ∫ s, complexTransform f s * testExponential z s ∂μ := by
      rw [complexTransform_eq]
      refine integral_congr_ae ?_
      filter_upwards with s
      rw [testExponential, mul_comm]
    _ = ∫ x, f x * complexTransform (testExponential z) x ∂μ :=
      integral_complexTransform_swap hf (memLp_testExponential hz)
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_pos] with x hx
      rw [complexTransform_testExponential hx hz, div_eq_mul_inv]

theorem complexOperator_apply (f : HC) :
    ∀ᵐ z ∂μ, complexOperator f z =
      ∫ x, f x / ((π : ℂ) * ((z : ℂ) + (x : ℂ))) ∂μ := by
  rw [complexOperator_eq]
  filter_upwards [ae_pos, Lp.coeFn_smul (π : ℂ)⁻¹ (complexLaplace (complexLaplace f)),
    complexLaplace_apply (complexLaplace f)] with z hz hsm hL
  change ((π : ℂ)⁻¹ • complexLaplace (complexLaplace f) : HC) z = _
  have he : complexTransform (complexLaplace f) z = complexTransform (complexTransform f) z :=
    congrFun (Complex.halfPlaneLaplace_congr_ae (complexLaplace_apply f)) (z : ℂ)
  rw [hsm, Pi.smul_apply, smul_eq_mul, hL, he, complexTransform_twice (Lp.memLp f) hz,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem complexOperator_pairing (f g : HC) :
    pairing (complexOperator f) g =
      (π : ℂ)⁻¹ * pairing (complexLaplace f) (complexLaplace g) := by
  rw [complexOperator_eq]
  change pairing ((π : ℂ)⁻¹ • complexLaplace (complexLaplace f)) g = _
  rw [map_smul, _root_.smul_apply, smul_eq_mul, complexLaplace_pairing]

theorem complexOperator_symmetric (f g : HC) :
    ⟪complexOperator f, g⟫_ℂ = ⟪f, complexOperator g⟫_ℂ := by
  change ⟪normalizedLaplace (normalizedLaplace f), g⟫_ℂ =
    ⟪f, normalizedLaplace (normalizedLaplace g)⟫_ℂ
  rw [normalizedLaplace_symmetric, normalizedLaplace_symmetric]

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
