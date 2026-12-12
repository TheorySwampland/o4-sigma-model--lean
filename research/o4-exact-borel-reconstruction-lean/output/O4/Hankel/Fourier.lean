module

public import O4.Hankel.Compression
public import O4.Hankel.Projection
public import O4.Hardy.Trace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Ring

/-!
# The positive half-line as a subspace of Fourier boundary values

Frequency ξ uses the Fourier convention of Mathlib. The Bethe angular
frequency is 2πξ. Reflection is linear and involves no conjugation.
The conjugation in energy pairings comes from the first inner-product slot.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open MeasureTheory Filter Set Complex SchwartzMap
open scoped InnerProductSpace FourierTransform SchwartzMap
noncomputable section

abbrev Frequency := Lp ℂ 2 (volume : Measure ℝ)

def angular (ξ : ℝ) : ℝ := 2 * Real.pi * ξ

def extend (f : HalfLine) : Frequency :=
  ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (Lp.memLp f)).toLp _

theorem extend_ae (f : HalfLine) :
    ⇑(extend f) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) :=
  ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (Lp.memLp f)).coeFn_toLp

theorem extend_toLp {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    extend (hf.toLp f) = ((memLp_indicator_iff_restrict
      measurableSet_Ioi.nullMeasurableSet).mpr hf).toLp _ := by
  apply Lp.ext
  exact (extend_ae _).trans (((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).mp
    hf.coeFn_toLp).trans (MemLp.coeFn_toLp _).symm)

theorem extend_inner (f g : HalfLine) : ⟪extend f, extend g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [extend_ae f, extend_ae g] with t hf hg
  by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [hf, hg, ht]

def inclusion : HalfLine →ₗᵢ[ℂ] Frequency where
  toFun := extend
  map_add' f g := by
    apply Lp.ext
    refine (extend_ae (f + g)).trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).mp (Lp.coeFn_add f g)).trans ?_
    change _ =ᵐ[volume] ⇑(extend f + extend g)
    filter_upwards [Lp.coeFn_add (extend f) (extend g), extend_ae f, extend_ae g] with t he hf hg
    rw [he, Pi.add_apply, hf, hg]
    by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht]
  map_smul' c f := by
    apply Lp.ext
    refine (extend_ae (c • f)).trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).mp (Lp.coeFn_smul c f)).trans ?_
    change _ =ᵐ[volume] ⇑(c • extend f)
    filter_upwards [Lp.coeFn_smul c (extend f), extend_ae f] with t he hf
    by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [he, ht, hf]
  norm_map' f := by
    exact (sq_eq_sq₀ (norm_nonneg (extend f)) (norm_nonneg f)).mp
      (by rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), extend_inner])

def reflect : Frequency →ₗᵢ[ℂ] Frequency :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg volume)

theorem reflect_ae (f : Frequency) : ∀ᵐ ξ : ℝ, reflect f ξ = f (-ξ) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

theorem reflect_ae_of_eq {f : Frequency} {g : ℝ → ℂ} (h : ⇑f =ᵐ[volume] g) :
    ∀ᵐ ξ : ℝ, reflect f ξ = g (-ξ) := by
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [reflect_ae f, hn.ae h] with ξ hr he
  exact hr.trans he

theorem reflect_reflect (f : Frequency) : reflect (reflect f) = f := by
  apply Lp.ext
  filter_upwards [reflect_ae_of_eq (reflect_ae f)] with ξ hξ
  simpa using hξ

theorem reflect_fourier (f : Frequency) : reflect (𝓕 f) = 𝓕⁻ f := by
  let d : 𝓢(ℝ, ℂ) →L[ℝ] Frequency := SchwartzMap.toLpCLM ℝ ℂ 2 volume
  have hd : DenseRange d := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hd.induction_on f (isClosed_eq
    (show Continuous (fun v : Frequency ↦ reflect (𝓕 v)) from
      reflect.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous) ?_
  intro φ
  change reflect (𝓕 (φ.toLp 2)) = 𝓕⁻ (φ.toLp 2)
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourierInv_eq]
  refine Lp.ext ?_
  filter_upwards [reflect_ae_of_eq ((𝓕 φ).coeFn_toLp 2 volume),
    (𝓕⁻ φ).coeFn_toLp 2 volume] with ξ h h'
  rw [h, h', SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg]

theorem fourier_reflect (f : Frequency) : 𝓕 (reflect f) = reflect (𝓕 f) := by
  have h := reflect_fourier (𝓕⁻ f)
  rw [FourierInvPair.fourier_fourierInv_eq] at h
  rw [h, FourierInvPair.fourier_fourierInv_eq, reflect_fourier]

def N : HalfLine →L[ℂ] Frequency :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    inclusion.toContinuousLinearMap

theorem N_apply (f : HalfLine) : N f = 𝓕 (extend f) := rfl

theorem N_inner (f g : HalfLine) : ⟪N f, N g⟫_ℂ = ⟪f,g⟫_ℂ := by
  rw [N_apply, N_apply, Lp.inner_fourier_eq, extend_inner]

theorem N_norm (f : HalfLine) : ‖N f‖ = ‖f‖ := by
  rw [N_apply, Lp.norm_fourier_eq]
  exact inclusion.norm_map f

theorem N_isometry (x : HalfLine) : N.adjoint (N x) = x :=
  ext_inner_left ℂ fun v ↦ (N.adjoint_inner_right v (N x)).trans (N_inner v x)

theorem N_orthogonal (x : HalfLine) : N.adjoint (reflect (N x)) = 0 := by
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [N.adjoint_inner_right, N_apply, N_apply, ← fourier_reflect,
    Lp.inner_fourier_eq, inner_zero_right, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [extend_ae v, reflect_ae_of_eq (extend_ae x)] with t hv hx
  by_cases ht : 0 < t
  · have h' : -t ∉ Ioi (0 : ℝ) := not_lt.mpr (neg_nonpos.mpr ht.le)
    simp [hx, h']
  · simp [hv, ht]

/-- Paley–Wiener in ordinary frequency. The test at one and the boundary
value are obtained from the same representative. -/
theorem N_of_hardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ∃ x : HalfLine, (∀ z ∈ openRightHalfPlane, F z = halfPlaneLaplace x z) ∧
      ∀ᵐ ξ : ℝ, N x ξ = F (I * (angular ξ : ℂ)) := by
  obtain ⟨σ,hσ,hrep,_,hbdry,_⟩ := paleyWiener_converse hF
  refine ⟨hσ.toLp σ, fun z hz ↦ ?_, ?_⟩
  · rw [halfPlaneLaplace_congr_ae hσ.coeFn_toLp, hrep z hz]
  have hq : QuasiMeasurePreserving angular volume volume := by
    refine ⟨(continuous_const.mul continuous_id).measurable.aemeasurable, ?_⟩
    rw [show angular = fun ξ : ℝ ↦ (2 * Real.pi) • ξ from rfl,
      Measure.map_addHaar_smul volume Real.two_pi_pos.ne']
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  rw [N_apply, extend_toLp]
  filter_upwards [hq.ae hbdry] with ξ h
  change F (I * (angular ξ : ℂ)) = halfPlaneLaplaceExt σ (I * (angular ξ : ℂ)) at h
  rw [h, halfPlaneLaplaceExt_imagAxisParam, halfPlaneLaplaceBoundary, dite_eq_left hσ,
    angular, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- A decaying test vector. These vectors form a total set. -/
def test {a : ℝ} (ha : 0 < a) : HalfLine :=
  (memLp_exp_neg_Ioi (z := a) (by simpa using ha)).toLp _

theorem test_ae {a : ℝ} (ha : 0 < a) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), test ha t = exp (-(a : ℂ) * (t : ℂ)) :=
  (memLp_exp_neg_Ioi (z := a) (by simpa using ha)).coeFn_toLp

theorem test_inner {a : ℝ} (ha : 0 < a) (x : HalfLine) :
    ⟪test ha, x⟫_ℂ = halfPlaneLaplace x a := by
  rw [L2.inner_def, halfPlaneLaplace_def]
  refine integral_congr_ae ?_
  filter_upwards [test_ae ha] with t ht
  rw [ht, RCLike.inner_apply]
  simp [← Complex.exp_conj]

theorem test_gram {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ⟪test ha, test hb⟫_ℂ = ((a : ℂ) + b)⁻¹ := by
  rw [test_inner, halfPlaneLaplace_def]
  have h : (-(a + (b : ℂ))).re < 0 := by simp; linarith
  calc
    _ = ∫ t in Ioi (0 : ℝ), exp (-((a : ℂ) + b) * (t : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [test_ae hb] with t ht
      rw [ht, ← Complex.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi h 0]
      rw [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, one_div]

theorem test_ext {x y : HalfLine} (h : ∀ a : ℝ, ∀ ha : 0 < a,
    ⟪test ha, x⟫_ℂ = ⟪test ha, y⟫_ℂ) : x = y := by
  have he := ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero (Lp.memLp (x-y))
    (fun w hw ↦ by rw [← test_inner hw, inner_sub_right, h w hw, sub_self])
  have hz : x-y = 0 := Lp.ext (he.trans (Lp.coeFn_zero _ _ _).symm)
  exact sub_eq_zero.mp hz

theorem N_test {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ξ : ℝ, N (test ha) ξ = ((a : ℂ) + I * (angular ξ : ℂ))⁻¹ := by
  let f := (Ioi (0 : ℝ)).indicator fun t : ℝ ↦ exp (-(a : ℂ) * (t : ℂ))
  have hi : Integrable f volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos ha) 0)
  have ha' : (a : ℂ) ∈ openRightHalfPlane := by simpa using ha
  have hm : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (memLp_exp_neg_Ioi ha')
  rw [N_apply, test, extend_toLp]
  filter_upwards [Bethe.coeFn_fourier_toLp hi hm] with ξ hξ
  rw [hξ, fourier_exp_neg_Ioi ha' ξ]
  unfold angular
  push_cast
  ring

def pole : Frequency := reflect (N (test zero_lt_one))

theorem pole_ae : ∀ᵐ ξ : ℝ, pole ξ = 1 / (1 - I * (angular ξ : ℂ)) := by
  filter_upwards [reflect_ae_of_eq (N_test zero_lt_one)] with ξ hξ
  simpa [pole, angular, sub_eq_add_neg, one_div] using hξ

theorem pole_mass : ⟪pole, pole⟫_ℂ = 1 / 2 := by
  rw [pole, reflect.inner_map_map, N_inner, test_gram]
  norm_num

theorem pole_orthogonal : N.adjoint pole = 0 := N_orthogonal _

theorem pole_eval (y : HalfLine) :
    ⟪pole, reflect (N y)⟫_ℂ = halfPlaneLaplace y 1 := by
  rw [pole, reflect.inner_map_map, N_inner, test_inner, Complex.ofReal_one]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
