module

public import O4.Bethe.Boundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
## Logarithmic estimate for the physical bracket at the origin

For 0 < r ≤ 1/2 the rational majorant (1−r)/((1+t)(1+rt)) has integral
−log r. It controls the Laplace increment of every tail bounded by M/(1+t)².
This gives the manuscript's sharper estimate on the whole closed half-plane.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Filter Set Complex
open scoped Topology

noncomputable section

private def majorant (r t : ℝ) := (1 - r) / ((t + 1) * (r * t + 1))

private theorem majorant_integral {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    IntegrableOn (majorant r) (Ioi 0) ∧ (∫ t in Ioi 0, majorant r t) = -Real.log r := by
  let F := fun t : ℝ => Real.log ((t + 1) / (r * t + 1))
  have hd : ∀ t ∈ Ici 0, HasDerivAt F (majorant r t) t := by
    intro t ht
    have ht' := mem_Ici.mp ht
    have hv := ((hasDerivAt_id' t).add_const 1).div
      (((hasDerivAt_id' t).const_mul r).add_const 1) (by positivity)
    convert! hv.log (by positivity) using 1
    unfold majorant
    field_simp
    <;> ring
  have hn : ∀ t ∈ Ioi 0, 0 ≤ majorant r t := by
    intro t ht
    have ht' := mem_Ioi.mp ht
    exact div_nonneg (by linarith) (by positivity)
  have hl : Tendsto (fun t : ℝ => (t + 1) / (r * t + 1)) atTop (𝓝 (1 / r)) := by
    have ht : Tendsto (fun t : ℝ => r * t + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_id.const_mul_atTop hr)
    have h₀ := (tendsto_const_nhds (x := (1 - r) / r)).div_atTop ht
    have h := (tendsto_const_nhds (x := 1 / r)).sub h₀
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t (ht' : 0 ≤ t)
    field_simp
    <;> ring
  have htop : Tendsto F atTop (𝓝 (-Real.log r)) := by
    simpa [F, one_div, Real.log_inv] using hl.log (by positivity)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn htop, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn htop]
  simp [F]

private theorem damped_diff_le {s : ℂ} (hs : 0 ≤ s.re) (hr : ‖s‖ ≤ 1 / 2)
    {f : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) (hf : ‖f t‖ ≤ M / (t + 1) ^ 2) :
    ‖damped f 0 s t - damped f 0 0 t‖ ≤ 8 * ‖s‖ * M * majorant ‖s‖ t := by
  have he : ‖exp (-s * t) - 1‖ * (‖s‖ * t + 1) ≤ 4 * ‖s‖ * (t + 1) := by
    rcases le_total (‖-s * t‖) 1 with h | h
    · have h₁ := norm_exp_sub_one_le h
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht] at h h₁
      exact (mul_le_mul h₁ (by linarith : ‖s‖ * t + 1 ≤ 2) (by positivity)
        (by positivity)).trans (by linarith [norm_nonneg s])
    · have h₁ : ‖exp (-s * t)‖ ≤ 1 := by
        rw [norm_exp, re_mul_ofReal, neg_re]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht)
      have h₂ : ‖exp (-s * t) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht] at h
      exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (by linarith [norm_nonneg s])
  simp only [damped, add_zero, neg_zero, zero_mul, exp_zero, ← mul_sub, norm_mul, norm_real]
  refine (mul_le_mul hf ((le_div_iff₀ (by positivity)).mpr he)
    (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (4 * ‖s‖ * M) / ((t + 1) * (‖s‖ * t + 1)) := by field_simp; ring
    _ ≤ _ := by
      rw [majorant, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : 4 ≤ 8 * (1 - ‖s‖) := by linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (norm_nonneg s)) hM).trans_eq (by ring)

variable {B : ℝ}

theorem exteriorMoment_log (χ : RapiditySpace B) :
    ∃ A ≥ (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re → 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      ‖exteriorMoment χ s - exteriorMoment χ 0‖ ≤ A * ‖s‖ * (-Real.log ‖s‖) := by
  obtain ⟨M, hM, hm⟩ := tail_decay χ
  refine ⟨8 * M, by positivity, fun s hs h0 hr => ?_⟩
  obtain ⟨hi, he⟩ := majorant_integral h0 hr
  have h₀ : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t + 0 := fun t ht => by simpa using (mem_Ioi.mp ht).le
  rw [exteriorMoment, exteriorMoment, transform, transform,
    ← integral_sub (integrable_damped (integrable_tail χ) measurableSet_Ioi h₀ hs)
      (integrable_damped (integrable_tail χ) measurableSet_Ioi h₀ (by simp : 0 ≤ (0 : ℂ).re)),
    mul_right_comm 8 M ‖s‖, ← he, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact damped_diff_le hs hr ht.le hM.le (hm t ht.le)

/-- The bracket vanishes as O(r log(1/r)), uniformly in the closed half-plane. -/
theorem physical_bracket_near (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    ∃ A ≥ (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re → 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      ‖scaledExterior χ s + 1 / (1 - s)‖ ≤ A * ‖s‖ * (1 - Real.log ‖s‖) := by
  obtain ⟨M, hM, hm⟩ := exteriorMoment_log χ
  let C := ‖2 * exp (-(B : ℂ))‖ * M
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C + 2, by positivity, fun s hs h0 hr => ?_⟩
  have hd : 1 / 2 ≤ ‖1 - s‖ := by
    have h := norm_sub_norm_le 1 s
    rw [norm_one] at h
    linarith
  have hn : 1 - s ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1 : ‖scaledExterior χ s - scaledExterior χ 0‖ ≤ C * ‖s‖ * (-Real.log ‖s‖) := by
    rw [scaledExterior, scaledExterior, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hm s hs h0 hr) (norm_nonneg _)).trans_eq (by unfold C; ring)
  have h2 : ‖s / (1 - s)‖ ≤ 2 * ‖s‖ := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left h0.le (by norm_num) hd).trans_eq (by ring)
  rw [show scaledExterior χ s + 1 / (1 - s) =
      scaledExterior χ s - scaledExterior χ 0 + s / (1 - s) by
        rw [scaledExterior_zero hB hχ]; field_simp; ring]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hl := Real.log_nonpos h0.le (show ‖s‖ ≤ 1 by linarith)
  nlinarith [mul_nonneg hC h0.le, mul_nonpos_of_nonneg_of_nonpos h0.le hl]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

/-!
## Endpoint estimates for Q
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open Complex

noncomputable section

variable {B : ℝ}

private theorem sqrt_product_bound {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    (1 + r ^ (-(1 : ℝ) / 2)) * r ≤ 2 * Real.sqrt r := by
  have hp := Real.sqrt_pos.mpr hr
  have h : (Real.sqrt r)⁻¹ * r = Real.sqrt r :=
    (inv_mul_eq_iff_eq_mul₀ hp.ne').mpr (Real.mul_self_sqrt hr.le).symm
  rw [neg_div, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, add_mul, one_mul, h]
  linarith [Real.le_sqrt_self_iff.mpr (show r ≤ 1 by linarith)]

/-- The physical Q is O(√r (1−log r)) all the way to the imaginary axis. -/
theorem physicalQ_near (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    ∃ A ≥ (0 : ℝ), ∀ s : ℂ, 0 ≤ s.re → 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      ‖physicalQ χ s‖ ≤ A * Real.sqrt ‖s‖ * (1 - Real.log ‖s‖) := by
  obtain ⟨M, hM, hm⟩ := physical_bracket_near hB hχ
  obtain ⟨C, hC, hc⟩ := whGPlus_I_mul_norm_bound
  refine ⟨2 * C * M / ‖laplaceFactor 1‖, by positivity, fun s hs h0 hr => ?_⟩
  have hl := Real.log_nonpos h0.le (show ‖s‖ ≤ 1 by linarith)
  rw [physicalQ, norm_div, norm_mul]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (hc s hs) (hm s hs h0 hr) (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans ?_
  have hp := mul_le_mul_of_nonneg_right (sqrt_product_bound h0 hr)
    (show 0 ≤ C * M * (1 - Real.log ‖s‖) by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (by linarith)))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  linarith

theorem physicalQ_far (hB : 0 < B) {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    ∃ A : ℝ, ∀ s : ℂ, 0 ≤ s.re → 2 ≤ ‖s‖ → ‖physicalQ χ s‖ ≤ A / (1 + ‖s‖) := by
  obtain ⟨A, hA⟩ := (regularQ_decay hB hχ).decay
  refine ⟨A + 3, fun s hs hr => ?_⟩
  have hne : s ≠ 1 := by intro h; simp [h] at hr
  have hp : ‖1 / (1 - s)‖ ≤ 3 / (1 + ‖s‖) := by
    have h := norm_sub_norm_le s 1
    rw [norm_one, norm_sub_rev] at h
    rw [norm_div, norm_one, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  rw [physicalQ_eq_regular χ hne, add_div]
  exact (norm_add_le _ _).trans (add_le_add (hA s (mem_closedRightHalfPlane_iff.mpr hs)) hp)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
