module

public import O4.Gamma.Taylor
public import PaperLib.Analysis.SpecialFunctions.GammaRatio
public import TauCeti.Analysis.Complex.SectorBounds

/-!
# Gamma quotient on closed upper angular sectors

For positive angular separation from both real rays, the two shifted ratios
at ±z/2 satisfy the sectorial estimates in PaperLib with opposite exponents.
The compact remainder, including the vertex, is handled in polar coordinates.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Set Finset

noncomputable section

/-- The closed angular sector with vertex included, separated from both real rays. -/
def InUpperSector (δ : ℝ) (z : ℂ) : Prop :=
  z = 0 ∨ z.arg ∈ Icc δ (Real.pi - δ)

theorem im_pos_of_arg_mem {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z.arg ∈ Icc δ (Real.pi - δ)) : 0 < z.im := by
  have h₁ : 0 < z.arg := hδ.trans_le hz.1
  have h₂ : z.arg < Real.pi := hz.2.trans_lt (sub_lt_self _ hδ)
  refine lt_of_le_of_ne (arg_nonneg_iff.mp h₁.le) ?_
  intro h
  rcases le_or_gt 0 z.re with hr | hr
  · exact h₁.ne (arg_eq_zero_iff.mpr ⟨hr, h.symm⟩).symm
  · exact h₂.ne (arg_eq_pi_iff.mpr ⟨hr, h.symm⟩)

theorem InUpperSector.abs_arg_bounds {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    {z : ℂ} (hz : InUpperSector δ z) :
    |z.arg| ≤ Real.pi - δ ∧ |(-z).arg| ≤ Real.pi - δ := by
  rcases hz with rfl | hz
  · simp [sub_nonneg.mpr hπ.le]
  have h₁ : 0 ≤ z.arg := hδ.le.trans hz.1
  rw [abs_of_nonneg h₁, arg_neg_eq_arg_sub_pi_of_im_pos (im_pos_of_arg_mem hδ hz),
    abs_of_nonpos (sub_nonpos.mpr (arg_le_pi z))]
  exact ⟨hz.2, by linarith [hz.1]⟩

theorem analyticAt_gammaRatio_upper {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : InUpperSector δ z) : AnalyticAt ℂ gammaRatio z := by
  rcases hz with rfl | hz
  · exact analyticAt_gammaRatio_strip (by simp) (by simp)
  · exact analyticAt_gammaRatio_off_real (im_pos_of_arg_mem hδ hz).ne'

theorem gammaRatio_shifted_product (z : ℂ) :
    gammaRatio z =
      (Gamma (-z / 2 + 1) / Gamma (-z / 2 + 1 / 2)) *
        (Gamma (z / 2 + 1 / 2) / Gamma (z / 2 + 1)) := by
  rw [gammaRatio, div_mul_div_comm, show -z / 2 + 1 = 1 - z / 2 by ring,
    show -z / 2 + 1 / 2 = (1 - z) / 2 by ring,
    show z / 2 + 1 / 2 = (1 + z) / 2 by ring, add_comm (z / 2) 1, mul_comm (Gamma ((1 - z) / 2))]

/-- Uniform boundedness outside a compact disc. The two exponents add to zero. -/
theorem gammaRatio_bound_at_infty {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ R > (0 : ℝ), ∃ M > (0 : ℝ), ∀ z : ℂ, InUpperSector δ z →
      R ≤ ‖z‖ → ‖gammaRatio z‖ ≤ M := by
  obtain ⟨R₁, hR₁, M₁, hM₁, h₁⟩ :=
    Complex.exists_norm_Gamma_add_div_Gamma_add_le hδ hπ 1 (1 / 2)
  obtain ⟨R₂, hR₂, M₂, hM₂, h₂⟩ :=
    Complex.exists_norm_Gamma_add_div_Gamma_add_le hδ hπ (1 / 2) 1
  refine ⟨2 * max R₁ R₂, by positivity, M₁ * M₂, by positivity, fun z hz hR => ?_⟩
  obtain ⟨ha, hb⟩ := hz.abs_arg_bounds hδ hπ
  have h₃ : R₁ ≤ ‖z / 2‖ := by
    rw [norm_div, Complex.norm_two]
    linarith [le_max_left R₁ R₂]
  have h₄ : R₂ ≤ ‖z / 2‖ := by
    rw [norm_div, Complex.norm_two]
    linarith [le_max_right R₁ R₂]
  have hb₁ := h₁ (-z / 2) (by rw [arg_div_ofNat]; exact hb)
    (by rw [neg_div, norm_neg]; exact h₃)
  have hb₂ := h₂ (z / 2) (by rw [arg_div_ofNat]; exact ha) h₄
  rw [gammaRatio_shifted_product, norm_mul]
  refine (mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [neg_div, norm_neg, mul_mul_mul_comm, ← Real.rpow_add (hR₁.trans_le h₃),
    sub_add_sub_cancel, sub_self, Real.rpow_zero, mul_one]

theorem gammaRatio_bound_on_disc {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, z.arg ∈ Icc δ (Real.pi - δ) → ‖z‖ ≤ R → ‖gammaRatio z‖ ≤ M := by
  let S := Icc 0 R ×ˢ Icc δ (Real.pi - δ)
  let p := fun u : ℝ × ℝ => (u.1 : ℂ) * Complex.exp ((u.2 : ℂ) * I)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hp : Continuous p := by unfold p; fun_prop
  have H : ContinuousOn (fun u => gammaRatio (p u)) S := by
    intro u hu
    have ha : AnalyticAt ℂ gammaRatio (p u) := by
      rcases hu.1.1.eq_or_lt with he | ht
      · have hpu : p u = 0 := by simp [p, ← he]
        rw [hpu]
        exact analyticAt_gammaRatio_strip (by simp) (by simp)
      · have hi : 0 < (p u).im := by
          rw [show p u = (u.1 : ℂ) * Complex.exp ((u.2 : ℂ) * I) by rfl, im_ofReal_mul,
            exp_ofReal_mul_I_im]
          exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi (hδ.trans_le hu.2.1)
            (hu.2.2.trans_lt (sub_lt_self _ hδ)))
        exact analyticAt_gammaRatio_off_real hi.ne'
    exact (ha.continuousAt.comp hp.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn H
  refine ⟨M, fun z hz hr => ?_⟩
  simpa only [p, norm_mul_exp_arg_mul_I] using
    hM (‖z‖, z.arg) ⟨⟨norm_nonneg z, hr⟩, hz⟩

/-- The bound is allowed to vary with the angular margin. -/
theorem gammaRatio_bound_upper {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ M > (0 : ℝ), ∀ z : ℂ, InUpperSector δ z → ‖gammaRatio z‖ ≤ M := by
  obtain ⟨R, _, C, hC, hlarge⟩ := gammaRatio_bound_at_infty hδ hπ
  obtain ⟨D, hsmall⟩ := gammaRatio_bound_on_disc hδ R
  refine ⟨max 1 (max C D), by positivity, fun z hz => ?_⟩
  rcases le_total R ‖z‖ with h | h
  · exact (hlarge z hz h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rcases hz with rfl | hz
    · simpa only [gammaRatio_zero, norm_one] using le_max_left (1 : ℝ) (max C D)
    · exact (hsmall z hz h).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem complexKernelGerm_bound_upper {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ M > (0 : ℝ), ∀ z : ℂ, InUpperSector δ z →
      ‖complexKernelGerm z‖ ≤ M * Real.exp (2 * Real.log 2 * ‖z‖) := by
  obtain ⟨M, hM, h⟩ := gammaRatio_bound_upper hδ hπ
  refine ⟨M, hM, fun z hz => ?_⟩
  rw [complexKernelGerm, norm_mul, Complex.norm_exp, mul_comm, ← ofReal_ofNat,
    ← ofReal_mul, re_ofReal_mul]
  exact mul_le_mul (h z hz) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (re_le_norm z) (by positivity))) (Real.exp_pos _).le hM.le

/-- Global Taylor remainder on the contour sectors prior to the weighted L² bound. -/
theorem complexKernelGerm_remainder_upper {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ∀ z : ℂ, InUpperSector δ z →
      ‖complexKernelGerm z - ∑ j ∈ range n, z ^ j • (kernelCoeff j : ℂ)‖ ≤
        C * 2 ^ n * ‖z‖ ^ n * Real.exp (2 * Real.log 2 * ‖z‖) := by
  obtain ⟨M, hM, h⟩ := complexKernelGerm_bound_upper hδ hπ
  refine ⟨M + ∑' k, halfMajorant (fun j => (kernelCoeff j : ℂ)) k,
    add_pos_of_pos_of_nonneg hM (tsum_nonneg (halfMajorant_nonneg _)), fun n z hz => ?_⟩
  exact norm_taylor_remainder_le_of_exp complexKernelGerm_series hM.le (by positivity) (h z hz) n

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
