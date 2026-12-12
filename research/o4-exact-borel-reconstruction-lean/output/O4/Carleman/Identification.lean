module

public import O4.Carleman.ComplexLaplace
public import O4.Carleman.Rotation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Linarith

/-!
# Positive dilations of the half-line

For each positive real \(r\), \((D_r f)(x)=f(rx)\) defines an actual
bounded linear operator on the half-line \(L^2\) quotient.
It commutes with the Carleman operator and changes the bilinear pairing
by precisely the inverse Jacobian. These statements allow continuation
in a complex dilation parameter without deforming a singular integral.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Real Ring ENNReal

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

variable {r : ℝ} (hr : 0 < r)
include hr

theorem ae_scale {P : ℝ → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, P (r * x) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at h ⊢
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hr.ne').ae h]
    with x hx hx'
  exact hx (mul_pos hr hx')

theorem memLp_scale (f : HC) : MemLp (fun x => f (r * x)) 2 μ := by
  have hm : StronglyMeasurable (fun x => f (r * x)) :=
    (Lp.stronglyMeasurable f).comp_measurable (by fun_prop : Measurable (fun x => r * x))
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  apply (integrableOn_Ioi_comp_mul_left_iff (fun x => ‖f x‖ ^ 2) 0 hr).2
  rw [mul_zero]
  exact (Lp.memLp f).norm.integrable_sq

/-- Composition with multiplication by a positive real on representatives. -/
def dilationLinear : HC →ₗ[ℂ] HC where
  toFun f := (memLp_scale hr f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_scale hr (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_scale hr f).toLp _) ((memLp_scale hr g).toLp _),
      (memLp_scale hr f).coeFn_toLp, (memLp_scale hr g).coeFn_toLp,
      ae_scale hr (Lp.coeFn_add f g)] with x hfg hadd hf hg hs
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    exact hs
  map_smul' c f := by
    apply Lp.ext
    change _ =ᵐ[μ] ⇑(c • ((memLp_scale hr f).toLp _))
    filter_upwards [(memLp_scale hr (c • f)).coeFn_toLp, Lp.coeFn_smul c ((memLp_scale hr f).toLp _),
      (memLp_scale hr f).coeFn_toLp, ae_scale hr (Lp.coeFn_smul c f)] with x hcf hsm hf hs
    rw [hcf, hsm, Pi.smul_apply, hf]
    exact hs

theorem dilationLinear_norm_sq (f : HC) :
    ‖dilationLinear hr f‖ ^ 2 = r⁻¹ * ‖f‖ ^ 2 := by
  rw [complex_norm_sq, complex_norm_sq]
  calc
    _ = ∫ x in Ioi (0 : ℝ), ‖f (r * x)‖ ^ 2 := by
      exact integral_congr_ae ((memLp_scale hr f).coeFn_toLp.mono fun x hx =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
    _ = _ := by
      rw [integral_comp_mul_left_Ioi (fun x => ‖f x‖ ^ 2) _ hr, mul_zero, smul_eq_mul]

theorem dilationLinear_norm (f : HC) :
    ‖dilationLinear hr f‖ = √(r⁻¹) * ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [dilationLinear_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]

/-- The unnormalized dilation. It is bounded, but for general \(r\) not isometric. -/
def dilation : HC →L[ℂ] HC :=
  (dilationLinear hr).mkContinuous (√(r⁻¹)) (fun f => (dilationLinear_norm hr f).le)

theorem dilation_apply (f : HC) : ∀ᵐ x ∂μ, dilation hr f x = f (r*x) :=
  (memLp_scale hr f).coeFn_toLp

theorem dilation_norm (f : HC) : ‖dilation hr f‖ = √(r⁻¹) * ‖f‖ :=
  dilationLinear_norm hr f

theorem pairing_dilation (f g : HC) :
    (r : ℂ) * pairing (dilation hr f) (dilation hr g) = pairing f g := by
  rw [pairing_apply, pairing_apply]
  calc
    _ = r • ∫ x in Ioi (0 : ℝ), f (r*x) * g (r*x) := by
      rw [← Complex.coe_smul, smul_eq_mul]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [dilation_apply hr f, dilation_apply hr g] with x hx hy
      rw [hx, hy]
    _ = _ := by
      rw [integral_comp_mul_left_Ioi' (fun x => f x * g x) 0 hr, mul_zero]

theorem dilation_eq_of_ae {u v : HC} {f g : ℝ → ℂ}
    (hu : ⇑u =ᵐ[μ] f) (hv : ⇑v =ᵐ[μ] g)
    (h : ∀ x : ℝ, 0 < x → g x = f (r*x)) : v = dilation hr u := by
  apply Lp.ext
  filter_upwards [ae_pos, hv, dilation_apply hr u, ae_scale hr hu] with x hx hv' hd hu'
  rw [hv', hd, hu', h x hx]

theorem dilation_multiplication {w w' : Lp ℂ ∞ μ} {f g : ℝ → ℂ}
    (hw : ⇑w =ᵐ[μ] f) (hw' : ⇑w' =ᵐ[μ] g)
    (h : ∀ x : ℝ, 0 < x → g x = f (r*x)) (u : HC) :
    multiplication w' (dilation hr u) = dilation hr (multiplication w u) := by
  apply Lp.ext
  filter_upwards [ae_pos, multiplication_apply w' (dilation hr u),
    dilation_apply hr (multiplication w u), ae_scale hr (multiplication_apply w u),
    hw', ae_scale hr hw, dilation_apply hr u] with x hx hm hd h' hw₁ hw₂ hu
  rw [hm, hd, h', hw₁, hw₂, hu, h x hx]

/-- Transport the exact resolvent whenever the two operators are invertible.
Only the positive real dilation is applied to the half-line data. -/
theorem dilation_inverse {A A' : HC →L[ℂ] HC}
    (hu : IsUnit A) (hu' : IsUnit A')
    (h : ∀ u, A' (dilation hr u) = dilation hr (A u)) (f : HC) :
    A'⁻¹ʳ (dilation hr f) = dilation hr (A⁻¹ʳ f) := by
  have hx : A (A⁻¹ʳ f) = f :=
    congrArg (fun T : HC →L[ℂ] HC => T f) (Ring.mul_inverse_cancel _ hu)
  have hy (g : HC) : A'⁻¹ʳ (A' g) = g :=
    congrArg (fun T : HC →L[ℂ] HC => T g) (Ring.inverse_mul_cancel _ hu')
  have h' := h (A⁻¹ʳ f)
  rw [hx] at h'
  rw [← h', hy]

theorem dilation_operator (f : HC) :
    complexOperator (dilation hr f) = dilation hr (complexOperator f) := by
  apply Lp.ext
  filter_upwards [complexOperator_apply (dilation hr f), dilation_apply hr (complexOperator f),
    ae_scale hr (complexOperator_apply f)] with z hL hD hR
  rw [hL, hD, hR]
  let G : ℝ → ℂ := fun t => f t / ((π : ℂ) * (((r*z : ℝ) : ℂ) + (t : ℂ)))
  have hchange : (r : ℂ) * (∫ x, G (r*x) ∂μ) = ∫ t, G t ∂μ := by
    rw [← smul_eq_mul, Complex.coe_smul, integral_comp_mul_left_Ioi' G 0 hr, mul_zero]
  change _ = ∫ t, G t ∂μ
  rw [← hchange, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [dilation_apply hr f] with x hx
  rw [hx]
  unfold G
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← mul_add, mul_left_comm (π : ℂ),
    div_mul_eq_div_div_swap (f (r*x)) (r : ℂ), mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
end

/-!
# The rotated equation computes the pinned BBV coefficients

Positive dilations intertwine the leading inverse, every subsequent
operator coefficient and each solution vector. The Jacobian cancels the
change of scale in the output pairing. The analytic identity principle
extends the coefficient identity to every parameter in the open right
half-plane. This avoids deducing square integrability from a borderline
pointwise estimate at the contour origin.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped Real Topology

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

section Scaling

variable {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : 0 < z.re)

theorem attenuation_scale (z : ℂ) (r x : ℝ) :
    attenuation (z * (r : ℂ)) x = attenuation z (r*x) := by
  unfold attenuation
  congr 1
  push_cast
  ring

theorem rotatedMoment_scale (z : ℂ) (r : ℝ) (j : ℕ) (x : ℝ) :
    rotatedMoment (z * (r : ℂ)) j x = rotatedMoment z j (r*x) := by
  rw [rotatedMoment, rotatedMoment, attenuation_scale, Complex.ofReal_mul, mul_assoc]

include hr hz

theorem scaled_re_pos : 0 < (z * (r : ℂ)).re := by
  rw [Complex.re_mul_ofReal]
  exact mul_pos hz hr

theorem rotatedVector_scale (j : ℕ) :
    rotatedVector (z * (r : ℂ)) j = dilation hr (rotatedVector z j) := by
  exact dilation_eq_of_ae hr (rotatedVector_apply hz j) (rotatedVector_apply (scaled_re_pos hr hz) j)
    (fun x _ => rotatedMoment_scale z r j x)

theorem rotatedDamp_scale (j : ℕ) (f : HC) :
    rotatedDamp (z * (r : ℂ)) j (dilation hr f) = dilation hr (rotatedDamp z j f) := by
  apply Lp.ext
  filter_upwards [rotatedDamp_apply (scaled_re_pos hr hz) j (dilation hr f),
    dilation_apply hr (rotatedDamp z j f), ae_scale hr (rotatedDamp_apply hz j f),
    dilation_apply hr f] with x hm hd h hf
  rw [hm, hd, h, hf, rotatedMoment_scale]

theorem complexDamp_scale (f : HC) :
    complexDamp (z * (r : ℂ)) (dilation hr f) = dilation hr (complexDamp z f) := by
  simpa only [rotatedDamp_zero] using rotatedDamp_scale hr hz 0 f

theorem rotatedKernel_scale (j : ℕ) (f : HC) :
    rotatedKernel (z * (r : ℂ)) j (dilation hr f) = dilation hr (rotatedKernel z j f) := by
  change (kernelCoeff j : ℂ) • complexDamp (z * (r : ℂ))
    (complexOperator (rotatedDamp (z * (r : ℂ)) j (dilation hr f))) =
      dilation hr ((kernelCoeff j : ℂ) • complexDamp z (complexOperator (rotatedDamp z j f)))
  rw [rotatedDamp_scale hr hz, dilation_operator, complexDamp_scale hr hz, map_smul]

theorem rotatedOperator_scale (j : ℕ) (f : HC) :
    rotatedOperator (z * (r : ℂ)) j (dilation hr f) = dilation hr (rotatedOperator z j f) := by
  by_cases h : j = 0
  · simp [rotatedOperator, h, rotatedKernel_scale hr hz]
  · simp [rotatedOperator, h, rotatedKernel_scale hr hz]

theorem rotatedSource_scale (a m : ℕ) :
    rotatedSource (z * (r : ℂ)) a m = dilation hr (rotatedSource z a m) := by
  rw [rotatedSource, rotatedSource, rotatedVector_scale hr hz, map_smul]

theorem rotatedOutput_scale (b n : ℕ) :
    rotatedOutput (z * (r : ℂ)) b n = dilation hr (rotatedOutput z b n) := by
  simp only [rotatedOutput, rotatedVector_scale hr hz, map_sum, map_smul]

theorem rotatedBasis_scale (a m : ℕ) :
    rotatedBasis (z * (r : ℂ)) a m = dilation hr (rotatedBasis z a m) := by
  have hs : O4.Gevrey.Solves (rotatedOperator (z * (r : ℂ)))
      (rotatedSource (z * (r : ℂ)) a) (fun n => dilation hr (rotatedBasis z a n)) := by
    intro n
    simp only [rotatedOperator_scale hr hz, rotatedSource_scale hr hz, ← map_sum,
      (rotatedBasis_solves hz a) n]
  exact (congrFun (rotatedBasis_unique (scaled_re_pos hr hz) hs) m).symm

theorem rotatedReadout_scale (a b m : ℕ) :
    rotatedReadout (z * (r : ℂ)) a b m = rotatedReadout z a b m := by
  unfold rotatedReadout O4.Gevrey.conv
  rw [mul_assoc, Finset.mul_sum (a := (r : ℂ))]
  refine congrArg (z * ·) (sum_congr rfl ?_)
  intro j _
  rw [rotatedOutput_scale hr hz, rotatedBasis_scale hr hz, pairing_dilation]

end Scaling

section AtOne

theorem attenuation_one (x : ℝ) : attenuation 1 x = (Real.exp (-x/2) : ℂ) := by
  rw [attenuation, neg_one_mul, neg_div, Complex.ofReal_exp, Complex.ofReal_neg]

theorem rotatedMoment_one (j : ℕ) (x : ℝ) :
    rotatedMoment 1 j x = (moment j x : ℂ) := by
  rw [rotatedMoment, one_mul, attenuation_one, moment, Complex.ofReal_mul, Complex.ofReal_pow]

theorem rotatedVector_one (j : ℕ) : rotatedVector 1 j = embed (vector j) := by
  apply Lp.ext
  filter_upwards [rotatedVector_apply (z := 1) (by simp) j,
    embed_apply (vector j), vector_apply j] with x hx he hv
  rw [hx, he, hv, rotatedMoment_one]

theorem rotatedDamp_one (j : ℕ) (f : H) :
    rotatedDamp 1 j (embed f) = embed (damp j f) := by
  apply Lp.ext
  filter_upwards [rotatedDamp_apply (z := 1) (by simp) j (embed f), embed_apply f,
    embed_apply (damp j f), damp_apply j f] with x hm he hd h
  rw [hm, he, hd, h, rotatedMoment_one, Complex.ofReal_mul]

theorem embed_real_smul (r : ℝ) (g : H) : (r : ℂ) • embed g = embed (r • g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (r : ℂ) (embed g), embed_apply g, embed_apply (r • g),
    Lp.coeFn_smul r g] with x hs he h' hs'
  rw [hs, Pi.smul_apply, he, h', hs', Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Complex.ofReal_mul]

theorem rotatedKernel_one (j : ℕ) (f : H) :
    rotatedKernel 1 j (embed f) = embed (coefficient j f) := by
  change (kernelCoeff j : ℂ) • complexDamp 1
    (complexOperator (rotatedDamp 1 j (embed f))) =
      embed (kernelCoeff j • damp 0 (operator (damp j f)))
  rw [rotatedDamp_one, complexOperator_embed, ← rotatedDamp_zero, rotatedDamp_one,
    embed_real_smul]

theorem rotatedSource_one (a m : ℕ) :
    rotatedSource 1 a m = embed (source a m) := by
  rw [rotatedSource, rotatedVector_one, source, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, embed_real_smul]

theorem rotatedOutput_one (b n : ℕ) :
    rotatedOutput 1 b n = embed (outputCoefficient b n) := by
  rw [rotatedOutput, outputCoefficient, map_sum]
  refine sum_congr rfl ?_
  intro j hj
  have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [outputAtom, Nat.add_sub_of_le h, rotatedVector_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, embed_real_smul]

theorem rotatedBasis_one (a m : ℕ) : rotatedBasis 1 a m = embed (basis a m) := by
  have hs : O4.Gevrey.Solves (rotatedOperator 1) (rotatedSource 1 a)
      (fun n => embed (basis a n)) := by
    apply solves_of_triangular
    intro n
    have h := congrArg embed (basis_recurrence a n)
    rw [leading_apply, map_add, map_sub, map_sum] at h
    simpa only [rotatedOperator, ite_true, ite_eq_right (Nat.succ_ne_zero _), zero_add,
      _root_.add_apply, one_apply_eq_self, rotatedKernel_one,
      rotatedSource_one] using h
  exact (congrFun (rotatedBasis_unique (z := 1) (by simp) hs) m).symm

theorem rotatedReadout_one (a b m : ℕ) :
    rotatedReadout 1 a b m = PowerSeries.coeff (m+1) (basisEntry basis a b) := by
  simp only [rotatedReadout, O4.Gevrey.conv, one_mul, rotatedOutput_one, rotatedBasis_one,
    basisEntry_succ_complex]

end AtOne

/-- For any connected analytic domain it suffices to prove invariance under
positive real dilations near one point. No invariance of the entire domain
under dilation is required. -/
theorem eqOn_of_real_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {U : Set ℂ} {z₀ : ℂ}
    (hF : AnalyticOnNhd ℂ F U) (hU : IsPreconnected U) (h₀ : z₀ ∈ U) (hne : z₀ ≠ 0)
    (hs : ∀ᶠ r : ℝ in 𝓝 1, F (z₀ * (r : ℂ)) = F z₀) :
    EqOn F (fun _ => F z₀) U := by
  have ht : Tendsto (fun r : ℝ => z₀ * (r : ℂ)) (𝓝[≠] 1) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ => z₀ * (r : ℂ)) 1 := by fun_prop
      have ht' : Tendsto (fun r : ℝ => z₀ * (r : ℂ)) (𝓝 1) (𝓝 z₀) := by
        simpa only [Complex.ofReal_one, mul_one] using hc.tendsto
      exact ht'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      change z₀ * (r : ℂ) ≠ z₀
      intro h
      have he : (r : ℂ) = 1 := mul_left_cancel₀ hne (h.trans (mul_one z₀).symm)
      exact hr (show r = 1 by simpa using congrArg Complex.re he)
  refine hF.eqOn_of_preconnected_of_frequently_eq (fun _ _ => analyticAt_const)
    hU h₀ (ht.frequently ?_)
  exact (hs.filter_mono (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))).frequently

/-- Constancy in a complex dilation follows from invariance under positive real
scaling and the identity principle on the open right half-plane. -/
theorem constant_of_scale {F : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ F z)
    (hr : ∀ r : ℝ, 0 < r → F (r : ℂ) = F 1) {z : ℂ} (hz : 0 < z.re) : F z = F 1 := by
  have hf : AnalyticOnNhd ℂ F {w : ℂ | 0 < w.re} := hF
  refine eqOn_of_real_scale hf (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ {w : ℂ | 0 < w.re} by simp) one_ne_zero ?_ hz
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with r hr'
  simpa only [one_mul] using hr r hr'

/-- All orders of the output on every admissible rotated axis agree with the
fixed real half-line solution of BBV (57), and with its original pairing (59). -/
theorem rotatedReadout_eq_coeff {z : ℂ} (hz : 0 < z.re) (a b m : ℕ) :
    rotatedReadout z a b m = PowerSeries.coeff (m+1) (basisEntry basis a b) := by
  refine Eq.trans (constant_of_scale (F := fun w => rotatedReadout w a b m)
    (fun _ h => analyticAt_rotatedReadout h a b m) ?_ hz) (rotatedReadout_one a b m)
  intro r hr
  simpa only [one_mul] using rotatedReadout_scale (z := 1) hr (by simp) a b m

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
