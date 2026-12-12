module

public import O4.Sector.Contour
public import O4.Carleman.Multiplier
public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
import O4.Bethe.Plancherel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplace factors on a tilted ray

For `0 < ρ.re` the restriction of PaperLib's unilateral transform to `ρ ℝ₊`
maps the half-line Hilbert space to itself. Domination by the real transform
and dilation give the bound `√(π / ρ.re)`. The symmetry used for factor
exchange is complex bilinear.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open MeasureTheory Filter Set Carleman
open scoped Real InnerProductSpace ComplexConjugate ENNReal
noncomputable section

/-- Exponential along the ray, with the half-line parameter first. -/
def rayExp (ρ : ℂ) (s t : ℝ) : ℂ := Complex.exp (-(ρ * (s : ℂ)) * (t : ℂ))

theorem rayExp_comm (ρ : ℂ) (s t : ℝ) : rayExp ρ s t = rayExp ρ t s := by
  unfold rayExp
  congr 1
  ring

theorem rayExp_norm (ρ : ℂ) (s t : ℝ) :
    ‖rayExp ρ s t‖ = Real.exp (-(t * (ρ.re * s))) := by
  rw [rayExp, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
    Complex.re_mul_ofReal]
  rw [neg_mul, mul_comm (ρ.re * s) t]

variable {ρ : ℂ} {s t : ℝ} {f g : ℝ → ℂ}

theorem ray_point (hρ : 0 < ρ.re) (hs : 0 < s) :
    ρ * (s : ℂ) ∈ Complex.openRightHalfPlane := by
  rw [Complex.mem_openRightHalfPlane_iff, Complex.re_mul_ofReal]
  exact mul_pos hρ hs

theorem rayExp_mem (hρ : 0 < ρ.re) (hs : 0 < s) : MemLp (rayExp ρ s) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm (by unfold rayExp; fun_prop)).mpr ?_
  simp_rw [rayExp_norm]
  exact (memLp_exponential (mul_pos hρ hs)).integrable_sq

theorem rayExp_integral_sq (hρ : 0 < ρ.re) (hs : 0 < s) :
    (∫ t, ‖rayExp ρ s t‖ ^ 2 ∂μ) = (2 * (ρ.re * s))⁻¹ := by
  have h (x : ℝ) : ‖rayExp ρ s x‖ ^ 2 = Real.exp (-(2 * (ρ.re * s)) * x) := by
    rw [rayExp_norm, sq, ← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos (by positivity : 0 < 2 * (ρ.re * s))) 0]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- Canonical pointwise value before taking the half-line equivalence class. -/
def tiltedTransform (ρ : ℂ) (f : ℝ → ℂ) (s : ℝ) :=
  Complex.halfPlaneLaplace f (ρ * (s : ℂ))

theorem tiltedTransform_eq (ρ : ℂ) (f : ℝ → ℂ) (s : ℝ) :
    tiltedTransform ρ f s = ∫ t, f t * rayExp ρ s t ∂μ := rfl

theorem tiltedTransform_bound (ρ : ℂ) (f : ℝ → ℂ) (s : ℝ) :
    ‖tiltedTransform ρ f s‖ ≤ transform (fun t => ‖f t‖) (ρ.re * s) := by
  rw [tiltedTransform_eq, transform]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards with t
  rw [norm_mul, rayExp_norm, mul_comm]

theorem transform_dilation {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun s => transform f (a * s)) 2 μ := by
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => Real.exp (-(p.2 * (a * p.1))) * f p.2) (μ.prod μ) :=
    ((by fun_prop : Measurable (fun p : ℝ × ℝ =>
      Real.exp (-(p.2 * (a * p.1))))).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_snd
  refine (memLp_two_iff_integrable_sq hm.integral_prod_right').2 ?_
  apply (integrableOn_Ioi_comp_mul_left_iff (fun s => transform f s ^ 2) 0 ha).mpr
  rw [mul_zero]
  exact (memLp_transform hf).integrable_sq

theorem tiltedTransform_mem (hρ : 0 < ρ.re) (hf : MemLp f 2 μ) :
    MemLp (tiltedTransform ρ f) 2 μ := by
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => f p.2 * rayExp ρ p.1 p.2) (μ.prod μ) :=
    hf.aestronglyMeasurable.comp_snd.mul (by unfold rayExp; fun_prop)
  refine (memLp_two_iff_integrable_sq_norm hm.integral_prod_right').mpr ?_
  refine (transform_dilation hρ hf.norm).integrable_sq.mono'
    ((hm.integral_prod_right'.norm).pow 2) ?_
  filter_upwards with s
  change ‖‖tiltedTransform ρ f s‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (tiltedTransform_bound _ _ _) 2

/-- Tilted Laplace factor before introducing its norm bound. -/
def tiltedLinear (hρ : 0 < ρ.re) : Continuum →ₗ[ℂ] Continuum where
  toFun f := (tiltedTransform_mem hρ (Lp.memLp f)).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ae_pos, (tiltedTransform_mem hρ (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((tiltedTransform_mem hρ (Lp.memLp f)).toLp _)
        ((tiltedTransform_mem hρ (Lp.memLp g)).toLp _),
      (tiltedTransform_mem hρ (Lp.memLp f)).coeFn_toLp,
      (tiltedTransform_mem hρ (Lp.memLp g)).coeFn_toLp] with s hs hsum hadd hf hg
    rw [hsum, hadd, Pi.add_apply, hf, hg, tiltedTransform, tiltedTransform, tiltedTransform,
      Complex.halfPlaneLaplace_congr_ae (Lp.coeFn_add f g)]
    exact Complex.halfPlaneLaplace_add (Lp.memLp f) (Lp.memLp g) (ray_point hρ hs)
  map_smul' c f := by
    apply Lp.ext
    change _ =ᵐ[μ] ⇑(c • ((tiltedTransform_mem hρ (Lp.memLp f)).toLp _))
    filter_upwards [(tiltedTransform_mem hρ (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((tiltedTransform_mem hρ (Lp.memLp f)).toLp _),
      (tiltedTransform_mem hρ (Lp.memLp f)).coeFn_toLp] with s hsm hmul hf
    rw [hsm, hmul, Pi.smul_apply, hf, tiltedTransform, tiltedTransform,
      Complex.halfPlaneLaplace_congr_ae (Lp.coeFn_smul c f), Complex.halfPlaneLaplace_smul,
      smul_eq_mul]

theorem tiltedLinear_bound (hρ : 0 < ρ.re) (f : Continuum) :
    ‖tiltedLinear hρ f‖ ≤ √(ρ.re⁻¹ * π) * ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [Bethe.lp_norm_sq_eq_integral, mul_pow, Real.sq_sqrt (by positivity),
    Bethe.lp_norm_sq_eq_integral]
  have hL := Lp.memLp (tiltedLinear hρ f)
  have hD := transform_dilation hρ (Lp.memLp f).norm
  refine le_trans (integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL)
    hD.integrable_sq ?_) ?_
  · filter_upwards [(tiltedTransform_mem hρ (Lp.memLp f)).coeFn_toLp] with s hs
    change tiltedLinear hρ f s = _ at hs
    rw [hs]
    exact pow_le_pow_left₀ (norm_nonneg _) (tiltedTransform_bound _ _ _) 2
  · rw [integral_comp_mul_left_Ioi (fun s => (transform (fun t => ‖f t‖) s) ^ 2) 0 hρ,
      mul_zero, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_transform_sq_le (Lp.memLp f).norm) (by positivity)

/-- Bounded Laplace factor in the contour equation. -/
def tiltedLaplace (hρ : 0 < ρ.re) : Continuum →L[ℂ] Continuum :=
  (tiltedLinear hρ).mkContinuous (√(ρ.re⁻¹ * π)) (tiltedLinear_bound hρ)

theorem tiltedLaplace_apply (hρ : 0 < ρ.re) (f : Continuum) :
    ⇑(tiltedLaplace hρ f) =ᵐ[μ] tiltedTransform ρ f :=
  (tiltedTransform_mem hρ (Lp.memLp f)).coeFn_toLp

theorem norm_tiltedLaplace (hρ : 0 < ρ.re) :
    ‖tiltedLaplace hρ‖ ≤ √(ρ.re⁻¹ * π) :=
  (tiltedLaplace hρ).opNorm_le_bound (by positivity) (tiltedLinear_bound hρ)

theorem tilted_integrable_pair (hρ : 0 < ρ.re) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (Function.uncurry fun s t => f t * rayExp ρ s t * g s) (μ.prod μ) := by
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => f p.2 * rayExp ρ p.1 p.2 * g p.1) (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_snd.mul (by unfold rayExp; fun_prop)).mul
      hg.aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_pos] with s hs
    exact (hf.integrable_mul (rayExp_mem hρ hs)).mul_const (g s)
  · refine ((transform_dilation hρ hf.norm).integrable_mul hg.norm).congr ?_
    filter_upwards with s
    change transform (fun t => ‖f t‖) (ρ.re * s) * ‖g s‖ =
      ∫ t, ‖f t * rayExp ρ s t * g s‖ ∂μ
    rw [transform, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards with t
    rw [norm_mul, norm_mul, rayExp_norm, mul_comm ‖f t‖]

theorem tiltedLaplace_pairing (hρ : 0 < ρ.re) (f g : Continuum) :
    pairing (tiltedLaplace hρ f) g = pairing f (tiltedLaplace hρ g) := by
  rw [pairing_apply, pairing_apply]
  calc
    _ = ∫ s, ∫ t, f t * rayExp ρ s t * g s ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [tiltedLaplace_apply hρ f] with s hs
      rw [hs, tiltedTransform_eq, integral_mul_const]
    _ = ∫ t, ∫ s, f t * rayExp ρ s t * g s ∂μ ∂μ :=
      integral_integral_swap (tilted_integrable_pair hρ (Lp.memLp f) (Lp.memLp g))
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [tiltedLaplace_apply hρ g] with t ht
      rw [ht, tiltedTransform_eq, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with s
      rw [rayExp_comm ρ s t, mul_assoc, mul_comm _ (g s)]

/-- Once the Laplace factor is separated, the ray multiplier is the only input. -/
def weightedLaplace (hρ : 0 < ρ.re) {w : ℝ → ℂ} (hw : MemLp w ∞ μ) :
    Continuum →L[ℂ] Continuum := tiltedLaplace hρ ∘L multiply hw

/-- Evaluate the bounded transform of an arbitrary bounded weight. -/
def rayKernel (ρ : ℂ) (w : ℝ → ℂ) (t : ℝ) := ∫ s, w s * rayExp ρ t s ∂μ

variable {w : ℝ → ℂ}

theorem weightedLaplace_apply (hρ : 0 < ρ.re) (hw : MemLp w ∞ μ) (x : Continuum) :
    ⇑(weightedLaplace hρ hw x) =ᵐ[μ] rayKernel ρ (fun s => w s * x s) := by
  filter_upwards [tiltedLaplace_apply hρ (multiply hw x)] with t ht
  refine ht.trans (integral_congr_ae ?_)
  filter_upwards [multiply_apply hw x] with s hs
  rw [hs]
  rfl

theorem rayExp_add (ρ : ℂ) (s t x : ℝ) :
    rayExp ρ (s + t) x = rayExp ρ s x * rayExp ρ t x := by
  unfold rayExp
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

/-- The exponential representing the point evaluation of the tilted transform. -/
def rayColumn (hρ : 0 < ρ.re) (ht : 0 < t) : Continuum := (rayExp_mem hρ ht).toLp _

theorem rayColumn_apply (hρ : 0 < ρ.re) (ht : 0 < t) :
    ⇑(rayColumn hρ ht) =ᵐ[μ] rayExp ρ t := (rayExp_mem hρ ht).coeFn_toLp

theorem rayColumn_pairing (hρ : 0 < ρ.re) (ht : 0 < t) (x : Continuum) :
    pairing (rayColumn hρ ht) x = tiltedTransform ρ x t := by
  rw [pairing_apply, tiltedTransform_eq]
  refine integral_congr_ae ?_
  filter_upwards [rayColumn_apply hρ ht] with s hs
  rw [hs, mul_comm]

theorem weightedLaplace_column (hρ : 0 < ρ.re) (hw : MemLp w ∞ μ) (ht : 0 < t) :
    ⇑(weightedLaplace hρ hw (rayColumn hρ ht)) =ᵐ[μ]
      fun s => rayKernel ρ w (t + s) := by
  filter_upwards [weightedLaplace_apply hρ hw (rayColumn hρ ht)] with s hs
  rw [hs, rayKernel, rayKernel]
  refine integral_congr_ae ?_
  filter_upwards [rayColumn_apply hρ ht] with x hx
  rw [hx, rayExp_add, mul_assoc]

theorem rayKernel_mem (hρ : 0 < ρ.re) (hw : MemLp w ∞ μ) (ht : 0 < t) :
    MemLp (fun s => rayKernel ρ w (t + s)) 2 μ :=
  (Lp.memLp (weightedLaplace hρ hw (rayColumn hρ ht))).ae_eq
    (weightedLaplace_column hρ hw ht)

theorem weightedLaplace_kernel (hρ : 0 < ρ.re) (hw : MemLp w ∞ μ) :
    HasHankelKernel (weightedLaplace hρ hw ∘L tiltedLaplace hρ) (rayKernel ρ w) := by
  intro x
  filter_upwards [weightedLaplace_apply hρ hw (tiltedLaplace hρ x), ae_pos] with t ht ht₀
  rw [ContinuousLinearMap.comp_apply, ht]
  calc
    _ = pairing (multiply hw (rayColumn hρ ht₀)) (tiltedLaplace hρ x) := by
      rw [pairing_apply, rayKernel]
      refine integral_congr_ae ?_
      filter_upwards [multiply_apply hw (rayColumn hρ ht₀),
        rayColumn_apply hρ ht₀] with s hs he
      rw [hs, he]
      ring
    _ = pairing (weightedLaplace hρ hw (rayColumn hρ ht₀)) x :=
      (tiltedLaplace_pairing hρ _ x).symm
    _ = _ := by
      rw [pairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [weightedLaplace_column hρ hw ht₀] with s hs
      rw [hs]

theorem rayExp_integral {z : ℂ} (hz : 0 < z.re) :
    (∫ t, Complex.exp (-z * (t : ℂ)) ∂μ) = z⁻¹ := by
  rw [integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

theorem tiltedLaplace_column (hρ : 0 < ρ.re) (ht : 0 < t) :
    ⇑(tiltedLaplace hρ (rayColumn hρ ht)) =ᵐ[μ] fun s => (ρ * ((t : ℂ) + s))⁻¹ := by
  filter_upwards [tiltedLaplace_apply hρ (rayColumn hρ ht), ae_pos] with s hs hs₀
  rw [hs, tiltedTransform_eq, ← Complex.ofReal_add, ← rayExp_integral
    (Complex.mem_openRightHalfPlane_iff.mp (ray_point hρ (add_pos ht hs₀)))]
  refine integral_congr_ae ?_
  filter_upwards [rayColumn_apply hρ ht] with x hx
  rw [hx, ← rayExp_add]
  rfl

/-- The factor product on the contour side has the Cauchy kernel. -/
theorem tiltedLaplace_cauchy (hρ : 0 < ρ.re) (hw : MemLp w ∞ μ) (x : Continuum) :
    ⇑(tiltedLaplace hρ (weightedLaplace hρ hw x)) =ᵐ[μ]
      fun t => ∫ s, (ρ * ((t : ℂ) + s))⁻¹ * (w s * x s) ∂μ := by
  filter_upwards [tiltedLaplace_apply hρ (weightedLaplace hρ hw x), ae_pos] with t ht ht₀
  rw [ht, ← rayColumn_pairing hρ ht₀]
  change pairing (rayColumn hρ ht₀) (tiltedLaplace hρ (multiply hw x)) = _
  rw [← tiltedLaplace_pairing, pairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [tiltedLaplace_column hρ ht₀, multiply_apply hw x] with s hs hw'
  rw [hs, hw']

theorem tiltedLaplace_mode (hρ : 0 < ρ.re) (j : ℕ) :
    ⇑(tiltedLaplace hρ (mode j)) =ᵐ[μ] fun s => ((rate j : ℂ) + ρ * s)⁻¹ := by
  filter_upwards [tiltedLaplace_apply hρ (mode j), ae_pos] with s hs hs₀
  have hz : 0 < ((rate j : ℂ) + ρ * s).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    exact add_pos (rate_pos j) (Complex.mem_openRightHalfPlane_iff.mp (ray_point hρ hs₀))
  rw [hs, tiltedTransform_eq, ← rayExp_integral hz]
  refine integral_congr_ae ?_
  filter_upwards [mode_apply j] with t ht
  rw [ht, modeFn, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, rayExp,
    ← Complex.exp_add]
  congr 1
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
