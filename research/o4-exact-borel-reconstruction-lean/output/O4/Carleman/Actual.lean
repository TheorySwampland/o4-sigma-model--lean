module

public import O4.Carleman.Identification
public import O4.Carleman.ProfileLp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

/-!
# The exact equation on an upper ray

The scalar multiplication, source, and output are elements of their
respective function spaces. On the domain where the bounded equation
is invertible we obtain the actual solution and the scalar response.
The dependence on the two complex parameters is analytic along analytic
curves. Dilation identifies the response on overlapping ray domains.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Real Topology ENNReal Ring

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

def weightFn (z ρ : ℂ) (s : ℝ) : ℂ :=
  attenuation z s * complexKernelGerm (ρ * (s : ℂ))

def weightLp (z ρ : ℂ) : Lp ℂ ∞ μ := profileLp ∞ complexKernelGerm z ρ

def actualWeight (z ρ : ℂ) : HC →L[ℂ] HC := multiplication (weightLp z ρ)

def actualOperator (z ρ : ℂ) : HC →L[ℂ] HC :=
  1 + complexDamp z * complexOperator * actualWeight z ρ

def actualSource (z ρ : ℂ) (a : ℕ) : HC := profileLp 2 (sourceProfile a) z ρ

def actualOutput (z ρ : ℂ) (b : ℕ) : HC := profileLp 2 (outputProfile b) z ρ

def actualSolution (z ρ : ℂ) (a : ℕ) : HC := (actualOperator z ρ)⁻¹ʳ (actualSource z ρ a)

/-- BBV (59) with the original constant term and the ray Jacobian. -/
def actualEntry (z ρ : ℂ) (a b : ℕ) : ℂ :=
  (((index a + index b)⁻¹ : ℝ) : ℂ) +
    ρ * pairing (actualOutput z ρ b) ((actualOperator z ρ)⁻¹ʳ (actualSource z ρ a))

variable {z ρ : ℂ}

theorem weightFn_mem (h : Admissible z ρ) : MemLp (weightFn z ρ) ∞ μ :=
  kernel_profile.memLp (.inr rfl) h

theorem weightLp_apply (h : Admissible z ρ) : ⇑(weightLp z ρ) =ᵐ[μ] weightFn z ρ :=
  kernel_profile.apply (.inr rfl) h

theorem actualWeight_apply (h : Admissible z ρ) (f : HC) :
    ∀ᵐ s ∂μ, actualWeight z ρ f s = weightFn z ρ s * f s := by
  unfold actualWeight
  filter_upwards [multiplication_apply (weightLp z ρ) f, weightLp_apply h] with s hs hq
  rw [hs, hq]

theorem actualSource_apply (h : Admissible z ρ) (a : ℕ) :
    ∀ᵐ x ∂μ, actualSource z ρ a x = attenuation z x / ((index a : ℂ) - ρ * (x : ℂ)) := by
  unfold actualSource
  filter_upwards [(source_profile a).apply (Or.inl rfl) h] with x hx
  rw [hx, profileFn, sourceProfile, div_eq_mul_inv]

theorem actualOutput_apply (h : Admissible z ρ) (b : ℕ) :
    ∀ᵐ x ∂μ, actualOutput z ρ b x =
      weightFn z ρ x / ((π : ℂ) * ((index b : ℂ) - ρ * (x : ℂ))) := by
  unfold actualOutput
  filter_upwards [(output_profile b).apply (Or.inl rfl) h] with x hx
  rw [hx, profileFn, outputProfile, sourceProfile, weightFn, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

theorem actualSolution_eq (hu : IsUnit (actualOperator z ρ)) (a : ℕ) :
    actualOperator z ρ (actualSolution z ρ a) = actualSource z ρ a :=
  congrArg (fun T : HC →L[ℂ] HC => T (actualSource z ρ a)) (Ring.mul_inverse_cancel _ hu)

section Analytic

variable {Z P : ℂ → ℂ} {u : ℂ}

theorem analyticAt_actualWeight (h : Admissible (Z u) (P u))
    (hZ : AnalyticAt ℂ Z u) (hP : AnalyticAt ℂ P u) :
    AnalyticAt ℂ (fun w => actualWeight (Z w) (P w)) u :=
  ((multiplication (𝕜 := ℂ)).analyticAt _).comp
    (kernel_profile.analyticAt_lp (.inr rfl) h hZ hP)

theorem analyticAt_actualOperator (h : Admissible (Z u) (P u))
    (hZ : AnalyticAt ℂ Z u) (hP : AnalyticAt ℂ P u) :
    AnalyticAt ℂ (fun w => actualOperator (Z w) (P w)) u :=
  analyticAt_const.fun_add ((((analyticAt_complexDamp h.hz).comp hZ).fun_mul analyticAt_const).fun_mul
    (analyticAt_actualWeight h hZ hP))

theorem analyticAt_actualSource (h : Admissible (Z u) (P u))
    (hZ : AnalyticAt ℂ Z u) (hP : AnalyticAt ℂ P u) (a : ℕ) :
    AnalyticAt ℂ (fun w => actualSource (Z w) (P w) a) u :=
  (source_profile a).analyticAt_lp (.inl rfl) h hZ hP

theorem analyticAt_actualOutput (h : Admissible (Z u) (P u))
    (hZ : AnalyticAt ℂ Z u) (hP : AnalyticAt ℂ P u) (b : ℕ) :
    AnalyticAt ℂ (fun w => actualOutput (Z w) (P w) b) u :=
  (output_profile b).analyticAt_lp (.inl rfl) h hZ hP

theorem analyticAt_actualSolution (h : Admissible (Z u) (P u))
    (hu : IsUnit (actualOperator (Z u) (P u))) (hZ : AnalyticAt ℂ Z u)
    (hP : AnalyticAt ℂ P u) (a : ℕ) :
    AnalyticAt ℂ (fun w => actualSolution (Z w) (P w) a) u := by
  have hinv : AnalyticAt ℂ (fun w => (actualOperator (Z w) (P w))⁻¹ʳ) u :=
    (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq (analyticAt_actualOperator h hZ hP) rfl
  exact analyticAt_operator_apply hinv (analyticAt_actualSource h hZ hP a)

theorem analyticAt_actualEntry (h : Admissible (Z u) (P u))
    (hu : IsUnit (actualOperator (Z u) (P u))) (hZ : AnalyticAt ℂ Z u)
    (hP : AnalyticAt ℂ P u) (a b : ℕ) :
    AnalyticAt ℂ (fun w => actualEntry (Z w) (P w) a b) u :=
  analyticAt_const.fun_add (hP.fun_mul (((pairing (𝕜 := ℂ)).analyticAt_bilinear _).comp₂
    (analyticAt_actualOutput h hZ hP b) (analyticAt_actualSolution h hu hZ hP a)))

end Analytic

section Dilation

variable {r : ℝ}

theorem profileFn_scale (g : ℂ → ℂ) (z ρ : ℂ) (r x : ℝ) :
    profileFn g (z * (r : ℂ)) (ρ * (r : ℂ)) x = profileFn g z ρ (r*x) := by
  rw [profileFn, profileFn, attenuation_scale, Complex.ofReal_mul, mul_assoc ρ]

theorem HasProfile.scale_vector {g : ℂ → ℂ} {c : ℕ → ℂ} (hg : HasProfile g c)
    (hr : 0 < r) (h : Admissible z ρ) (h' : Admissible (z * (r : ℂ)) (ρ * (r : ℂ))) :
    profileLp 2 g (z * (r : ℂ)) (ρ * (r : ℂ)) = dilation hr (profileLp 2 g z ρ) :=
  dilation_eq_of_ae hr (hg.apply (.inl rfl) h) (hg.apply (.inl rfl) h')
    (fun x _ => profileFn_scale g z ρ r x)

theorem actualWeight_scale (hr : 0 < r) (h : Admissible z ρ)
    (h' : Admissible (z * (r : ℂ)) (ρ * (r : ℂ))) (f : HC) :
    actualWeight (z * (r : ℂ)) (ρ * (r : ℂ)) (dilation hr f) =
      dilation hr (actualWeight z ρ f) :=
  dilation_multiplication hr (weightLp_apply h) (weightLp_apply h')
    (fun x _ => profileFn_scale complexKernelGerm z ρ r x) f

theorem actualOperator_scale (hr : 0 < r) (h : Admissible z ρ)
    (h' : Admissible (z * (r : ℂ)) (ρ * (r : ℂ))) (f : HC) :
    actualOperator (z * (r : ℂ)) (ρ * (r : ℂ)) (dilation hr f) =
      dilation hr (actualOperator z ρ f) := by
  change dilation hr f + complexDamp (z * (r : ℂ))
    (complexOperator (actualWeight (z * (r : ℂ)) (ρ * (r : ℂ)) (dilation hr f))) =
      dilation hr (f + complexDamp z (complexOperator (actualWeight z ρ f)))
  rw [actualWeight_scale hr h h', dilation_operator, complexDamp_scale hr h.hz, map_add]

theorem actualEntry_scale (hr : 0 < r) (h : Admissible z ρ)
    (h' : Admissible (z * (r : ℂ)) (ρ * (r : ℂ))) (hu : IsUnit (actualOperator z ρ))
    (hu' : IsUnit (actualOperator (z * (r : ℂ)) (ρ * (r : ℂ)))) (a b : ℕ) :
    actualEntry (z * (r : ℂ)) (ρ * (r : ℂ)) a b = actualEntry z ρ a b := by
  unfold actualEntry actualOutput actualSource
  rw [(output_profile b).scale_vector hr h h', (source_profile a).scale_vector hr h h',
    dilation_inverse hr hu hu' (actualOperator_scale hr h h'), mul_assoc ρ, pairing_dilation]

/-- For fixed coupling, the exact scalar response is constant across any
connected family of admissible invertible dilations. -/
theorem actualEntry_eqOn {u z₀ : ℂ} {U : Set ℂ} (hU : IsPreconnected U) (h₀ : U ∈ 𝓝 z₀)
    (h : ∀ w ∈ U, Admissible w (u * w) ∧ IsUnit (actualOperator w (u * w))) (a b : ℕ) :
    EqOn (fun w => actualEntry w (u * w) a b) (fun _ => actualEntry z₀ (u * z₀) a b) U := by
  have hz := mem_of_mem_nhds h₀
  obtain ⟨ha, hu⟩ := h z₀ hz
  have hn : z₀ ≠ 0 := by
    intro he
    have := ha.hz
    simp [he] at this
  refine eqOn_of_real_scale (fun w hw => ?_) hU hz hn ?_
  · exact analyticAt_actualEntry (Z := id) (P := fun w => u * w) (h w hw).1 (h w hw).2
      analyticAt_id (analyticAt_const.fun_mul analyticAt_id) a b
  · have hc : ContinuousAt (fun r : ℝ => z₀ * (r : ℂ)) 1 := by fun_prop
    have he : ∀ᶠ r : ℝ in 𝓝 1, z₀ * (r : ℂ) ∈ U :=
      hc.eventually_mem (by simpa using h₀)
    filter_upwards [he, lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with r hr' hr
    have h' := h _ hr'
    rw [← mul_assoc u z₀] at h' ⊢
    exact actualEntry_scale hr ha h'.1 hu h'.2 a b

end Dilation

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
