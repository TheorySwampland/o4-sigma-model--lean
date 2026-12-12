module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.Resummation
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.MeasureTheory.Integral.RpowLaplace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/- Modified for Lean 4.37.0-rc1. Extract of the directional integral section
   from PaperLib (Apache-2.0). Excludes the separate power-series API. -/
@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped Topology BigOperators ENNReal NNReal
/-! ### Directional Rays, Directional Borel Sum, Holomorphy, and Sectorial Gluing -/

namespace Asymptotics

section DirectionalRaysAndSums

/-- The closed half-line ray $\{t u : t \ge 0\} \subset \mathbb{C}$ in direction $u \in \mathbb{C}$.
-/
def directionalRay (u : ℂ) : Set ℂ :=
  {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = (t : ℂ) * u}

/-- Definitional unfolding of `directionalRay`. -/
lemma directionalRay_def :
    directionalRay = fun u : ℂ ↦ {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = (t : ℂ) * u} := rfl

/-- Membership characterization for `directionalRay u`. -/
@[simp, grind =]
lemma mem_directionalRay_iff {u w : ℂ} :
    w ∈ directionalRay u ↔ ∃ t : ℝ, 0 ≤ t ∧ w = (t : ℂ) * u := Iff.rfl

/-- The origin belongs to every directional ray. -/
lemma zero_mem_directionalRay (u : ℂ) : (0 : ℂ) ∈ directionalRay u := ⟨0, le_rfl, by simp⟩

/-- The ray in direction $-1$ is the closed negative real axis $\mathbb{R}_{\le 0}$. -/
lemma directionalRay_neg_one : directionalRay (-1 : ℂ) = {w : ℂ | w.re ≤ 0 ∧ w.im = 0} := by
  ext w
  simp only [mem_directionalRay_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩; simp [ht]
  · rintro ⟨hre, him⟩; refine ⟨-w.re, neg_nonneg.mpr hre, Complex.ext ?_ ?_⟩ <;> simp [him]

/-- The closed half-line ray at angle $\theta \in \mathbb{R}$, namely
`directionalRay (Complex.exp (θ * Complex.I))`. -/
noncomputable def directionalRayAngle (θ : ℝ) : Set ℂ :=
  directionalRay (Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `directionalRayAngle`. -/
lemma directionalRayAngle_def :
    directionalRayAngle = fun θ : ℝ ↦ directionalRay (Complex.exp ((θ : ℂ) * Complex.I)) := rfl

/-- Membership characterization for `directionalRayAngle θ`. -/
@[simp, grind =]
lemma mem_directionalRayAngle_iff {θ : ℝ} {w : ℂ} :
    w ∈ directionalRayAngle θ ↔
      ∃ t : ℝ, 0 ≤ t ∧ w = (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := Iff.rfl

/-- The origin belongs to `directionalRayAngle θ` for every $\theta \in \mathbb{R}$. -/
lemma zero_mem_directionalRayAngle (θ : ℝ) : (0 : ℂ) ∈ directionalRayAngle θ :=
  zero_mem_directionalRay _

/-- At angle $\pi$, `directionalRayAngle π` equals the negative real axis `directionalRay (-1)`. -/
lemma directionalRayAngle_pi : directionalRayAngle Real.pi = directionalRay (-1 : ℂ) := by
  rw [directionalRayAngle_def]; dsimp only; rw [Complex.exp_pi_mul_I]

/-- The *directional Borel–Laplace sum* along angle $\theta$ evaluated at $z \in \mathbb{C}$:
$$(\mathcal{L}_\theta B)(z) = \frac{e^{i\theta}}{z} \int_0^\infty e^{-t e^{i\theta} / z}
B(t e^{i\theta})\,dt.$$ -/
noncomputable def directionalBorelSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ℂ → E) (θ : ℝ) (z : ℂ) : E :=
  (Complex.exp ((θ : ℂ) * Complex.I) / z) •
    ∫ t in Ioi (0 : ℝ),
      Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
        B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `directionalBorelSum`. -/
lemma directionalBorelSum_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    directionalBorelSum (E := E) = fun (B : ℂ → E) (θ : ℝ) (z : ℂ) ↦
      (Complex.exp ((θ : ℂ) * Complex.I) / z) •
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
            B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := rfl

/-- Evaluation formula for `directionalBorelSum B θ z`. -/
@[simp, grind =]
lemma directionalBorelSum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ℂ → E) (θ : ℝ) (z : ℂ) :
    directionalBorelSum B θ z =
      (Complex.exp ((θ : ℂ) * Complex.I) / z) •
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
            B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := rfl

/-- At $\theta = 0$, `directionalBorelSum` reduces to the positive-real-axis Laplace integral. -/
lemma directionalBorelSum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : ℂ → E) (z : ℂ) :
    directionalBorelSum B 0 z =
      z⁻¹ • ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) / z) • B (t : ℂ) := by
  simp [directionalBorelSum_apply, neg_div]

/-- Bochner integrability on $(0, \infty)$ of the directional Borel–Laplace integrand whenever
$t \mapsto B(t e^{i\theta})$ is strongly measurable on $(0, \infty)$ and satisfies
$\|B(t e^{i\theta})\| \le M e^{\sigma t}$ ($t \ge 0$), at every $z \ne 0$ with
$\sigma < \mathrm{Re}(e^{i\theta} / z)$. -/
theorem integrableOn_directionalBorelSum_integrand {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {B : ℂ → E} {θ M σ : ℝ} {z : ℂ}
    (hB_meas :
      AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t →
      ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t))
    (hz_re : σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re) :
    IntegrableOn
      (fun t : ℝ ↦
        Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)) •
          B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Ioi 0) volume := by
  let a : ℝ := (Complex.exp ((θ : ℂ) * Complex.I) / z).re - σ
  have ha : 0 < a := sub_pos.mpr hz_re
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hB_exp 0 le_rfl)
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul M).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z))).aestronglyMeasurable.smul
      hB_meas
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hre : (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z)).re =
        -(Complex.exp ((θ : ℂ) * Complex.I) / z).re * t := by
      rw [show -((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z) =
        -(Complex.exp ((θ : ℂ) * Complex.I) / z) * (t : ℂ) by ring,
        Complex.re_mul_ofReal, Complex.neg_re]
    rw [norm_smul, Complex.norm_exp, hre]
    calc Real.exp (-(Complex.exp ((θ : ℂ) * Complex.I) / z).re * t) *
            ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
        ≤ Real.exp (-(Complex.exp ((θ : ℂ) * Complex.I) / z).re * t) * (M * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left (hB_exp t ht.le) (Real.exp_pos _).le
      _ = M * Real.exp (-a * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [a]; ring

private lemma aestronglyMeasurable_ray_of_differentiableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {B : ℂ → E} {U : Set ℂ} {θ : ℝ}
    (hray : directionalRayAngle θ ⊆ U) (hB : DifferentiableOn ℂ B U) :
    AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Ioi 0) :=
    hB.continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ ↦
        (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).continuousOn
      fun t (ht : 0 < t) ↦ hray ⟨t, ht.le, rfl⟩
  exact hcont.aestronglyMeasurable measurableSet_Ioi

private lemma exponential_shift_integrableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • f t) (Ioi 0) volume := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bound 0 le_rfl)
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).const_mul M).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ))).aestronglyMeasurable.smul hf_meas
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_smul, Complex.norm_exp, show -s * (t : ℂ) = (-s) * (t : ℂ) by ring,
      Complex.re_mul_ofReal, Complex.neg_re, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf_bound t ht.le) (Real.exp_pos _).le

/-- **Holomorphy of the directional Borel–Laplace sum**: if $B : \mathbb{C} \to E$ into a complex
normed space is strongly measurable along the ray $t \mapsto t e^{i\theta}$ ($t > 0$) and
satisfies $\|B(t e^{i\theta})\| \le M e^{\sigma t}$ for $t \ge 0$, then `directionalBorelSum B θ`
is complex differentiable on the half-plane $\{z \ne 0 : \sigma < \mathrm{Re}(e^{i\theta} / z)\}$.
-/
theorem differentiableOn_directionalBorelSum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {B : ℂ → E} {θ M σ : ℝ}
    (hB_meas :
      AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t →
      ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t)) :
    DifferentiableOn ℂ (directionalBorelSum B θ)
      {z : ℂ | z ≠ 0 ∧ σ < (Complex.exp ((θ : ℂ) * Complex.I) / z).re} := by
  let f : ℝ → E := fun t ↦
    Complex.exp (-(σ : ℂ) * (t : ℂ)) • B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(σ : ℂ) * (t : ℂ))).aestronglyMeasurable.smul hB_meas
  have hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M := fun t ht ↦ by
    dsimp [f]
    rw [norm_smul, Complex.norm_exp, show -(σ : ℂ) * (t : ℂ) = ((-(σ * t) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
    calc Real.exp (-(σ * t)) * ‖B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
        ≤ Real.exp (-(σ * t)) * (M * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left (hB_exp t ht) (Real.exp_pos _).le
      _ = M := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  let L : ℂ → E := fun s ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • f t
  have hL_diff : ∀ s₀ : ℂ, 0 < s₀.re → DifferentiableAt ℂ L s₀ := by
    intro s₀ hs₀
    let δ : ℝ := s₀.re / 2
    have hδ : 0 < δ := half_pos hs₀
    let F : ℂ → ℝ → E := fun s t ↦ Complex.exp (-s * (t : ℂ)) • f t
    let F' : ℂ → ℝ → E := fun s t ↦ (-(t : ℂ) * Complex.exp (-s * (t : ℂ))) • f t
    have hbound_int : IntegrableOn (fun t : ℝ ↦ M * t * Real.exp (-(δ * t))) (Ioi 0) volume :=
      IntegrableOn.congr_fun
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := δ)
          zero_lt_two hδ).const_mul M)
        (fun t _ ↦ by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc])
        measurableSet_Ioi
    have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) :=
      Eventually.of_forall fun s ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-s * (t : ℂ))).aestronglyMeasurable.smul hf_meas
    have hF_int : Integrable (F s₀) (volume.restrict (Ioi 0)) :=
      exponential_shift_integrableOn hf_meas hf_bound hs₀
    have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi 0)) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        -(t : ℂ) * Complex.exp (-s₀ * (t : ℂ))).aestronglyMeasurable.smul hf_meas
    have h_bound : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball s₀ δ,
        ‖F' s t‖ ≤ M * t * Real.exp (-(δ * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s hs
      have hsub : |s.re - s₀.re| < δ := by
        simpa using (Complex.abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.mp hs)
      have hsre : δ < s.re := by
        have h1 : s₀.re - δ < s.re := by linarith [(abs_lt.mp hsub).1]
        have hδ_eq : s₀.re - δ = δ := by change s₀.re - s₀.re / 2 = s₀.re / 2; ring
        linarith
      dsimp [F']
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
        Complex.norm_exp, show -s * (t : ℂ) = (-s) * (t : ℂ) by ring, Complex.re_mul_ofReal,
        Complex.neg_re]
      calc t * Real.exp (-s.re * t) * ‖f t‖
          ≤ t * Real.exp (-(δ * t)) * M := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ht.le)
              (hf_bound t ht.le) (norm_nonneg _) (by positivity)
            nlinarith [ht.le, hsre]
        _ = M * t * Real.exp (-(δ * t)) := by ring
    have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball s₀ δ,
        HasDerivAt (F · t) (F' s t) s := by
      filter_upwards with t s _
      convert ((hasDerivAt_id' s).neg.mul_const (t : ℂ)).cexp.smul_const (f t) using 1
      simp [F', mul_comm]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hδ)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt
  intro z hz
  let φ : ℂ → ℂ := fun w ↦ Complex.exp ((θ : ℂ) * Complex.I) / w - (σ : ℂ)
  have hφ_diff : DifferentiableAt ℂ φ z :=
    ((differentiableAt_const _).div differentiableAt_id hz.1).sub_const _
  have hLφ : DifferentiableAt ℂ (fun w ↦ L (φ w)) z :=
    (hL_diff (φ z) (by simpa [φ] using sub_pos.mpr hz.2)).comp z hφ_diff
  have hpref : DifferentiableAt ℂ (fun w ↦ Complex.exp ((θ : ℂ) * Complex.I) / w) z :=
    (differentiableAt_const _).div differentiableAt_id hz.1
  have heq : directionalBorelSum B θ =
      fun w ↦ (Complex.exp ((θ : ℂ) * Complex.I) / w) • L (φ w) := by
    ext w; rw [directionalBorelSum_apply]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [L, φ, f]; rw [smul_smul, ← Complex.exp_add]; congr 2; ring
  rw [heq]
  exact (hpref.smul hLφ).differentiableWithinAt


end DirectionalRaysAndSums
end Asymptotics
