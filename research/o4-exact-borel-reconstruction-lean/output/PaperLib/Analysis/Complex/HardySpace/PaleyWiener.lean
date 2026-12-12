module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.JacobianOneDim

/- Modified excerpt of google-deepmind/formal-papers 6fbdced1 (Apache-2.0).
   Keep the right half-plane Laplace transform, its derivative and its
   sharp L² inequality. Avoid importing the moment-determinacy solver. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace Complex

section Helpers
private lemma integral_mul_le_sqrt_mul_sqrt_gen {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hfm := (memLp_two_iff_integrable_sq_norm hf).mpr (by simpa [sq_abs] using hf2)
  have hgm := (memLp_two_iff_integrable_sq_norm hg).mpr (by simpa [sq_abs] using hg2)
  have hinner : ∫ x, f x * g x ∂μ = ⟪hfm.toLp f, hgm.toLp g⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hfm.coeFn_toLp, hgm.coeFn_toLp] with x hx hy
    simp [hx, hy, RCLike.inner_apply, mul_comm]
  have hns : ∀ {u : ℝ → ℝ} (hu : MemLp u 2 μ),
      ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := fun hu ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ by dsimp only; simp [hx, sq])
  refine (le_of_eq_of_le hinner (real_inner_le_norm (hfm.toLp f) (hgm.toLp g))).trans_eq ?_
  rw [← Real.sqrt_sq (norm_nonneg (hfm.toLp f)), ← Real.sqrt_sq (norm_nonneg (hgm.toLp g)),
    hns hfm, hns hgm]
private lemma integral_norm_mul_le_rpow {μ : Measure ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : ∫ t, ‖f t * g t‖ ∂μ ≤
      (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫ t, ‖g t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  simpa only [norm_mul, Real.sqrt_eq_rpow] using
    integral_mul_le_sqrt_mul_sqrt_gen hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
private lemma integrable_sq_of_memLp_Ioi {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun t : ℝ ↦ ‖σ t‖ ^ 2) (Ioi (0 : ℝ)) :=
  (memLp_two_iff_integrable_sq_norm hσ.aestronglyMeasurable).mp hσ
end Helpers

/-! ### Unilateral Laplace transform on `L²(0, ∞)` -/

section HalfPlaneLaplace

/-- The unilateral Laplace transform `(ℒσ)(z) = ∫₀^∞ σ(t) e^{-zt} dt`. -/
def halfPlaneLaplace (σ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), σ t * exp (-z * (t : ℂ))
theorem halfPlaneLaplace_def (σ : ℝ → ℂ) (z : ℂ) :
    halfPlaneLaplace σ z = ∫ t in Ioi (0 : ℝ), σ t * exp (-z * (t : ℂ)) := rfl
@[simp] theorem halfPlaneLaplace_zero (z : ℂ) : halfPlaneLaplace (0 : ℝ → ℂ) z = 0 := by
  simp [halfPlaneLaplace_def]
@[simp] theorem halfPlaneLaplace_smul (c : ℂ) (σ : ℝ → ℂ) (z : ℂ) :
    halfPlaneLaplace (c • σ) z = c * halfPlaneLaplace σ z := by
  simp only [halfPlaneLaplace_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← integral_const_mul]
@[simp] theorem halfPlaneLaplace_neg (σ : ℝ → ℂ) (z : ℂ) :
    halfPlaneLaplace (-σ) z = -halfPlaneLaplace σ z := by
  simp only [halfPlaneLaplace_def, Pi.neg_apply, neg_mul, integral_neg]
theorem halfPlaneLaplace_congr_ae {σ μ : ℝ → ℂ} (h : σ =ᵐ[volume.restrict (Ioi 0)] μ) :
    halfPlaneLaplace σ = halfPlaneLaplace μ := by
  ext z; exact integral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])

private lemma norm_exp_neg_sq (z : ℂ) :
    (fun t : ℝ ↦ ‖exp (-z * (t : ℂ))‖ ^ 2) =
      fun t : ℝ ↦ Real.exp ((-2 * z.re) * t) := by
  ext t; rw [norm_exp, ← Real.exp_nat_mul]
  simp only [neg_mul, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re, Nat.cast_ofNat]
  ring_nf
private lemma memLp_exp_neg_Ioi {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    MemLp (fun t : ℝ ↦ exp (-z * (t : ℂ))) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hz0 : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
  rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop)),
    norm_exp_neg_sq]
  exact integrableOn_exp_mul_Ioi (by linarith) 0
private lemma integral_exp_neg_sq_Ioi {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    ∫ t in Ioi (0 : ℝ), ‖exp (-z * (t : ℂ))‖ ^ 2 = (2 * z.re)⁻¹ := by
  have hz0 : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
  rw [norm_exp_neg_sq, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hz0.ne']

/-- For `σ ∈ L²(0, ∞)` and `z ∈ openRightHalfPlane`, `t ↦ σ(t) e^{-zt}` is integrable on
`(0, ∞)`. -/
theorem integrableOn_mul_exp_neg_of_memLp {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    IntegrableOn (fun t : ℝ ↦ σ t * exp (-z * (t : ℂ))) (Ioi (0 : ℝ)) :=
  hσ.integrable_mul (memLp_exp_neg_Ioi hz)
@[simp] theorem halfPlaneLaplace_add {σ μ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hμ : MemLp μ 2 (volume.restrict (Ioi (0 : ℝ)))) {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    halfPlaneLaplace (σ + μ) z = halfPlaneLaplace σ z + halfPlaneLaplace μ z := by
  simp only [halfPlaneLaplace_def, Pi.add_apply, add_mul]
  exact integral_add (integrableOn_mul_exp_neg_of_memLp hσ hz)
    (integrableOn_mul_exp_neg_of_memLp hμ hz)
@[simp] theorem halfPlaneLaplace_sub {σ μ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hμ : MemLp μ 2 (volume.restrict (Ioi (0 : ℝ)))) {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    halfPlaneLaplace (σ - μ) z = halfPlaneLaplace σ z - halfPlaneLaplace μ z := by
  simp only [halfPlaneLaplace_def, Pi.sub_apply, sub_mul]
  exact integral_sub (integrableOn_mul_exp_neg_of_memLp hσ hz)
    (integrableOn_mul_exp_neg_of_memLp hμ hz)

/-- Cauchy–Schwarz pointwise bound for the unilateral Laplace transform on `L²(0, ∞)`. -/
theorem norm_halfPlaneLaplace_le {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    ‖halfPlaneLaplace σ z‖ ≤
      (2 * z.re) ^ (-(1 / 2 : ℝ)) * (∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hz0 : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
  have hcs := integral_norm_mul_le_rpow hσ (memLp_exp_neg_Ioi hz)
  rw [integral_exp_neg_sq_Ioi hz, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), mul_comm] at hcs
  exact (norm_integral_le_integral_norm _).trans hcs

/-- Holomorphicity of `halfPlaneLaplace σ` on `openRightHalfPlane` for `σ ∈ L²(0, ∞)`. -/
theorem differentiableOn_halfPlaneLaplace {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    DifferentiableOn ℂ (halfPlaneLaplace σ) openRightHalfPlane := by
  intro z₀ hz₀; have hz0 : 0 < z₀.re := mem_openRightHalfPlane_iff.mp hz₀
  let w : ℝ → ℂ := fun t ↦ (t : ℂ) * exp (-((z₀.re / 2 : ℝ) : ℂ) * (t : ℂ))
  have hw_norm : ∀ {t : ℝ}, 0 < t →
      ‖w t‖ = t * Real.exp (-(z₀.re / 2) * t) := fun ht ↦ by
    simp [w, Real.norm_of_nonneg ht.le, norm_exp]
  have hw_mem : MemLp w 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))]
    refine ((integrableOn_exp_mul_Ioi (a := -(z₀.re / 2)) (by linarith) 0).const_mul
      ((4 / z₀.re) ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have ht_le : t ≤ (4 / z₀.re) * Real.exp ((z₀.re / 4) * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hz0]; linarith [Real.add_one_le_exp ((z₀.re / 4) * t)]
    have ht2 : t ^ 2 ≤ (4 / z₀.re) ^ 2 * Real.exp ((z₀.re / 2) * t) :=
      (pow_le_pow_left₀ ht.le ht_le 2).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring)
    rw [Real.norm_of_nonneg (sq_nonneg _), hw_norm ht, mul_pow, ← Real.exp_nat_mul]
    exact (mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z t ↦ σ t * exp (-z * (t : ℂ)))
    (F' := fun z t ↦ -(t : ℂ) * σ t * exp (-z * (t : ℂ)))
    (bound := fun t ↦ ‖σ t‖ * ‖w t‖) (ball_mem_nhds z₀ (half_pos hz0))
    (Eventually.of_forall fun _ ↦
      hσ.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (integrableOn_mul_exp_neg_of_memLp hσ hz₀)
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hσ.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    (by simpa [norm_mul] using (hσ.integrable_mul hw_mem).norm) ?_
  · exact hderiv.2.differentiableAt.differentiableWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) z hz ↦ ?_
    have hre : z₀.re / 2 < z.re := by
      have h := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by simpa [Complex.dist_eq] using hz)
      simp only [sub_re] at h; linarith [(abs_lt.mp h).1]
    rw [show ‖-(t : ℂ) * σ t * exp (-z * (t : ℂ))‖ =
        t * ‖σ t‖ * Real.exp (-z.re * t) by
      simp [Real.norm_of_nonneg ht0.le, norm_exp], hw_norm ht0]
    have hexp := Real.exp_le_exp.mpr (by nlinarith : -z.re * t ≤ -(z₀.re / 2) * t)
    nlinarith [mul_nonneg ht0.le (norm_nonneg (σ t))]
  · refine ae_of_all _ fun t z _ ↦ ?_
    have hd : HasDerivAt (fun z ↦ exp (-z * (t : ℂ)))
        (-(t : ℂ) * exp (-z * (t : ℂ))) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp
    simpa [mul_assoc, mul_left_comm] using hd.const_mul (σ t)


end HalfPlaneLaplace

/-! ### Sharp Hilbert/Carleman `L²` bound (`lem:HL2`) -/

section HilbertCarlemanBound

private lemma integral_rpow_neg_half_mul_exp_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t)) (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t) =
        Real.sqrt (Real.pi / c) := by
  have hf' : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * u) (Ioi (0 : ℝ)) u := fun u _ ↦
    ((hasDerivAt_pow 2 u).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have hsq : u₁ ^ 2 = u₂ ^ 2 := h; nlinarith [mem_Ioi.mp hu₁, mem_Ioi.mp hu₂]
  have himg : (fun u : ℝ ↦ u ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; refine ⟨fun ⟨u, hu, ht⟩ ↦ ht ▸ sq_pos_of_pos hu,
      fun ht ↦ ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩⟩
  have hpow : ∀ {u : ℝ}, 0 < u → (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := fun {u} hu ↦ by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hu.le]; norm_num
    exact Real.rpow_neg_one u
  have hgauss : IntegrableOn (fun u : ℝ ↦ 2 * Real.exp (-c * u ^ 2)) (Ioi (0 : ℝ)) :=
    (((integrable_cexp_neg_mul_sq (b := (c : ℂ)) (by simpa using hc)).norm.const_mul
      2).integrableOn).congr_fun
      (fun u _ ↦ by simp [Complex.norm_exp, ← Complex.ofReal_pow]) measurableSet_Ioi
  refine ⟨by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hinj]
    exact hgauss.congr_fun (fun u (hu : 0 < u) ↦ by
      rw [smul_eq_mul, abs_of_pos (by linarith), hpow hu]; field_simp) measurableSet_Ioi, ?_⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj,
    show ∫ u in Ioi (0 : ℝ), |2 * u| • ((u ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * u ^ 2)) =
      2 * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u ^ 2) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        rw [smul_eq_mul, abs_of_pos (by linarith), hpow hu]; field_simp [hu.ne'],
    integral_gaussian_Ioi c]
  ring
private lemma rpow_half_mul_exp_neg_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    t ^ (1 / 2 : ℝ) * Real.exp (-x * t) ≤ 1 + x⁻¹ := by
  have ht12 : t ^ (1 / 2 : ℝ) ≤ 1 + t := by
    rcases le_or_gt t 1 with h1 | h1
    · exact (Real.rpow_le_one ht.le h1 (by positivity)).trans (by linarith)
    · linarith [Real.rpow_one t ▸ Real.rpow_le_rpow_of_exponent_le h1.le
        (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hexp_le : t * Real.exp (-x * t) ≤ x⁻¹ := by
    rw [show -x * t = -(x * t) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    calc t = x⁻¹ * (x * t) := by rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
      _ ≤ x⁻¹ * Real.exp (x * t) := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (x * t)]) (by positivity)
  calc t ^ (1 / 2 : ℝ) * Real.exp (-x * t)
      ≤ (1 + t) * Real.exp (-x * t) := mul_le_mul_of_nonneg_right ht12 (Real.exp_pos _).le
    _ = Real.exp (-x * t) + t * Real.exp (-x * t) := by ring
    _ ≤ 1 + x⁻¹ := add_le_add (Real.exp_le_one_iff.mpr (by nlinarith)) hexp_le
private lemma norm_halfPlaneLaplace_sq_le_weighted {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {x : ℝ} (hx : 0 < x)
    (hint_t : IntegrableOn (fun t : ℝ ↦ ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.exp (-x * t))
      (Ioi (0 : ℝ))) :
    ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2 ≤ Real.sqrt Real.pi * (x ^ (-(1 / 2 : ℝ)) *
      ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.exp (-x * t)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ := fun t ↦ ‖σ t‖ * t ^ (1 / 4 : ℝ) * Real.exp (-(x * t) / 2)
  let g : ℝ → ℝ := fun t ↦ t ^ (-(1 / 4 : ℝ)) * Real.exp (-(x * t) / 2)
  have hf_sq : EqOn (fun t ↦ f t ^ 2)
      (fun t ↦ ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.exp (-x * t))
      (Ioi (0 : ℝ)) := fun t (ht : 0 < t) ↦ by
    have hr1 : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul ht.le]; norm_num
    have he : Real.exp (-(x * t) / 2) ^ 2 = Real.exp (-x * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [f]; rw [mul_pow, mul_pow, hr1, he]
  have hg_sq : EqOn (fun t ↦ g t ^ 2) (fun t ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-x * t))
      (Ioi (0 : ℝ)) := fun t (ht : 0 < t) ↦ by
    have hr2 : (t ^ (-(1 / 4 : ℝ))) ^ 2 = t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul ht.le]; norm_num
    have he : Real.exp (-(x * t) / 2) ^ 2 = Real.exp (-x * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [g]; rw [mul_pow, hr2, he]
  have hf_meas : AEStronglyMeasurable f μ₀ :=
    (hσ.norm.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hg_meas : AEStronglyMeasurable g μ₀ :=
    ((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
      (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi
  have hcs := integral_mul_le_sqrt_mul_sqrt_gen hf_meas hg_meas
    (hint_t.congr_fun hf_sq.symm measurableSet_Ioi)
    ((integral_rpow_neg_half_mul_exp_Ioi hx).1.congr_fun hg_sq.symm measurableSet_Ioi)
  have hfg_eq : ∫ t in Ioi (0 : ℝ), f t * g t =
      ∫ t in Ioi (0 : ℝ), ‖σ t‖ * Real.exp (-x * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      have hrp : t ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) = 1 := by rw [← Real.rpow_add ht]; simp
      have hexp : Real.exp (-(x * t) / 2) * Real.exp (-(x * t) / 2) = Real.exp (-x * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc f t * g t = ‖σ t‖ * (t ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ))) *
            (Real.exp (-(x * t) / 2) * Real.exp (-(x * t) / 2)) := by dsimp only [f, g]; ring
        _ = ‖σ t‖ * Real.exp (-x * t) := by rw [hrp, mul_one, hexp]
  have hnorm_le : ‖halfPlaneLaplace σ (x : ℂ)‖ ≤ ∫ t in Ioi (0 : ℝ), f t * g t := by
    rw [hfg_eq, halfPlaneLaplace_def]
    exact (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Complex.norm_exp])
  have hfg0 : 0 ≤ ∫ t in Ioi (0 : ℝ), f t * g t :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.le _))
        (Real.exp_pos _).le) (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))
  refine ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
    ((pow_le_pow_left₀ hfg0 hcs 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]))).trans_eq ?_
  rw [setIntegral_congr_fun measurableSet_Ioi hf_sq, setIntegral_congr_fun measurableSet_Ioi hg_sq,
    (integral_rpow_neg_half_mul_exp_Ioi hx).2, Real.sqrt_div Real.pi_pos.le,
    show Real.sqrt Real.pi / Real.sqrt x = Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) by
      rw [Real.sqrt_eq_rpow x, div_eq_mul_inv, Real.rpow_neg hx.le]]
  ring
private lemma integrableOn_norm_halfPlaneLaplace_sq_Ioi_and_le {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun x : ℝ ↦ ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) (Ioi (0 : ℝ)) ∧
      ∫ x in Ioi (0 : ℝ), ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2 ≤
        Real.pi * ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have haes :
      AEStronglyMeasurable (fun x : ℝ ↦ ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) μ₀ :=
    (((differentiableOn_halfPlaneLaplace hσ).continuousOn.comp continuous_ofReal.continuousOn
      fun x hx ↦ by simpa [mem_openRightHalfPlane_iff] using hx).norm.pow 2).aestronglyMeasurable
      measurableSet_Ioi
  have hint_t : ∀ {x : ℝ}, 0 < x → IntegrableOn (fun t : ℝ ↦
      ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.exp (-x * t)) (Ioi (0 : ℝ)) :=
    fun {x} hx ↦ ((integrable_sq_of_memLp_Ioi hσ).const_mul (1 + x⁻¹)).mono'
      (((integrable_sq_of_memLp_Ioi hσ).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))).mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le), mul_assoc, mul_comm (1 + x⁻¹)]
        exact mul_le_mul_of_nonneg_left (rpow_half_mul_exp_neg_le hx ht) (sq_nonneg _))
  let σm : ℝ → ℂ := hσ.aestronglyMeasurable.mk σ
  have hσ_ae : σ =ᵐ[μ₀] σm := hσ.aestronglyMeasurable.ae_eq_mk
  let Φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.1 ^ (-(1 / 2 : ℝ)) *
    (‖σm p.2‖ ^ 2 * p.2 ^ (1 / 2 : ℝ) * Real.exp (-p.1 * p.2)))
  have hΦ_meas : Measurable Φ :=
    ENNReal.continuous_ofReal.measurable.comp ((measurable_fst.pow_const _).mul
      ((((hσ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
        measurable_snd).norm.pow_const 2).mul (measurable_snd.pow_const _)).mul
        (measurable_fst.neg.mul measurable_snd).exp))
  have hlint :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) ≤
        ENNReal.ofReal Real.pi * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2) := by
    have hle1 :
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) ≤
          ENNReal.ofReal (Real.sqrt Real.pi) *
            ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), Φ (x, t) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x (hx : 0 < x) ↦ ?_)
      refine (ENNReal.ofReal_le_ofReal (norm_halfPlaneLaplace_sq_le_weighted hσ hx
        (hint_t hx))).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
        ofReal_integral_eq_lintegral_ofReal (hint_t hx)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; refine lintegral_congr_ae ?_
      filter_upwards [hσ_ae, ae_restrict_mem measurableSet_Ioi] with t ht _
      simp only [Φ, ht]; rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    have hinner : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), Φ (x, t) =
        ENNReal.ofReal (Real.sqrt Real.pi) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hσ_ae, ae_restrict_mem measurableSet_Ioi] with t ht (ht0 : 0 < t)
      rw [show ∫⁻ x in Ioi (0 : ℝ), Φ (x, t) =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)) * Real.exp (-t * x)) from
        setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          simp only [Φ, ← ht]
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht0.le _)),
            show -t * x = -x * t by ring]
          congr 1; ring,
        lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (integral_rpow_neg_half_mul_exp_Ioi ht0).1
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
            mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le),
        (integral_rpow_neg_half_mul_exp_Ioi ht0).2,
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht0.le _)),
        show ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.sqrt (Real.pi / t) =
          Real.sqrt Real.pi * ‖σ t‖ ^ 2 by
          rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow t]
          field_simp [(Real.rpow_pos_of_pos ht0 (1 / 2 : ℝ)).ne'],
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine hle1.trans ?_
    rw [lintegral_lintegral_swap hΦ_meas.aemeasurable, hinner, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt Real.pi_pos.le]
  have hfin_σ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2) < ⊤ := by
    have he := (integrable_sq_of_memLp_Ioi hσ).hasFiniteIntegral
    rwa [← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine ⟨⟨haes, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_σ)
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) haes,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (integrable_sq_of_memLp_Ioi hσ).aestronglyMeasurable,
      ← ENNReal.toReal_ofReal Real.pi_pos.le, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_σ.ne) hlint

/-- Integrability of `x ↦ ‖(ℒσ)(x)‖²` on `(0, ∞)` for `σ ∈ L²(0, ∞)`. -/
theorem integrableOn_norm_halfPlaneLaplace_sq_Ioi {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun x : ℝ ↦ ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) (Ioi (0 : ℝ)) :=
  (integrableOn_norm_halfPlaneLaplace_sq_Ioi_and_le hσ).1
/-- **Carleman / Hilbert `L²` inequality** for the unilateral Laplace transform on `(0, ∞)`. -/
theorem integral_Ioi_norm_halfPlaneLaplace_sq_le {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫ x in Ioi (0 : ℝ), ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2 ≤
      Real.pi * ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 :=
  (integrableOn_norm_halfPlaneLaplace_sq_Ioi_and_le hσ).2
/-- Integrability of `x ↦ ‖(ℒσ)(x)‖²` on `(0, 1)` for `σ ∈ L²(0, ∞)`. -/
theorem integrableOn_norm_halfPlaneLaplace_sq_Ioo {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun x : ℝ ↦ ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) (Ioo (0 : ℝ) 1) :=
  (integrableOn_norm_halfPlaneLaplace_sq_Ioi hσ).mono_set Ioo_subset_Ioi_self

end HilbertCarlemanBound

end Complex
