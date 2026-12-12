module

public import O4.Carleman.Entry
public import O4.Gamma.Sector
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar functions in the damped equation

The kernel, rational input, and rational output use the same weighted
Taylor estimate. We first identify their actual scalar coefficients and
their growth on closed subsectors of the upper half-plane.
-/

@[expose] public section

open Set Finset
open scoped Real

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- Scalar data used before applying the exponential damping. -/
structure HasProfile (g : ℂ → ℂ) (c : ℕ → ℂ) : Prop where
  analytic : ∀ t : ℂ, 0 < t.im → AnalyticAt ℂ g t
  expansion : ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun j => t ^ j • c j) (g t)
  growth : ∀ δ : ℝ, 0 < δ → δ < π →
    ∃ M > (0 : ℝ), ∀ t : ℂ, InUpperSector δ t →
      ‖g t‖ ≤ M * Real.exp (2 * Real.log 2 * ‖t‖)

theorem kernel_profile : HasProfile complexKernelGerm (fun j => (kernelCoeff j : ℂ)) where
  analytic _ ht := analyticAt_complexKernelGerm (analyticAt_gammaRatio_off_real ht.ne')
  expansion := complexKernelGerm_series
  growth _ := complexKernelGerm_bound_upper

/-- A nonzero real index has modulus at least one. This is the only property
of the discrete labels used for the source pole estimate. -/
theorem norm_index_lower (a : ℕ) : 1 ≤ ‖(index a : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact one_le_abs_index a

theorem index_ne_zero (a : ℕ) : (index a : ℂ) ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (norm_index_lower a))

theorem pole_lower {δ : ℝ} (hδ : 0 < δ) (hπ : δ < π) (a : ℕ) {t : ℂ}
    (ht : InUpperSector δ t) : sectorMargin δ ≤ ‖(index a : ℂ) - t‖ := by
  obtain ⟨hp, hn⟩ := ht.abs_arg_bounds hδ hπ
  have hm := sectorMargin_pos hδ hπ
  have ha := one_le_abs_index a
  rcases le_total 0 (index a) with h | h
  · rw [abs_of_nonneg h] at ha
    rw [sub_eq_add_neg, add_comm]
    exact (le_mul_of_one_le_right hm.le
      (ha.trans (le_add_of_nonneg_left (norm_nonneg _)))).trans (sector_translate hδ hn h)
  · rw [abs_of_nonpos h] at ha
    have hx := sector_translate hδ hp (neg_nonneg.mpr h)
    rw [Complex.ofReal_neg, ← sub_eq_add_neg t, norm_sub_rev] at hx
    exact (le_mul_of_one_le_right hm.le
      (ha.trans (le_add_of_nonneg_left (norm_nonneg _)))).trans hx

def sourceProfile (a : ℕ) (t : ℂ) : ℂ := ((index a : ℂ) - t)⁻¹

def sourceProfileCoeff (a j : ℕ) : ℂ := ((index a : ℂ) ^ (j + 1))⁻¹

theorem norm_sourceProfile {δ : ℝ} (hδ : 0 < δ) (hπ : δ < π) (a : ℕ) {t : ℂ}
    (ht : InUpperSector δ t) : ‖sourceProfile a t‖ ≤ (sectorMargin δ)⁻¹ := by
  rw [sourceProfile, norm_inv]
  exact inv_anti₀ (sectorMargin_pos hδ hπ) (pole_lower hδ hπ a ht)

theorem sourceProfile_series (a : ℕ) (t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun j => t ^ j • sourceProfileCoeff a j) (sourceProfile a t) := by
  have hI := index_ne_zero a
  have hr : ‖t / (index a : ℂ)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hI)]
    exact ht.trans_le (norm_index_lower a)
  have hh := (hasSum_geometric_of_norm_lt_one hr).mul_right (index a : ℂ)⁻¹
  rw [← mul_inv, sub_mul, one_mul, div_mul_cancel₀ _ hI] at hh
  refine hh.congr_fun fun j => ?_
  rw [sourceProfileCoeff, div_pow, pow_succ, smul_eq_mul, mul_inv, div_eq_mul_inv, mul_assoc]

theorem source_profile (a : ℕ) : HasProfile (sourceProfile a) (sourceProfileCoeff a) where
  analytic t ht := by
    have h : (index a : ℂ) - t ≠ 0 := by
      intro he
      have hh := congrArg Complex.im (sub_eq_zero.mp he)
      exact ht.ne (by simpa using hh)
    exact (analyticAt_const.fun_sub analyticAt_id).fun_inv h
  expansion := sourceProfile_series a
  growth δ hδ hπ := by
    have h := sectorMargin_pos hδ hπ
    refine ⟨(sectorMargin δ)⁻¹, by positivity, fun t ht => ?_⟩
    exact (norm_sourceProfile hδ hπ a ht).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

def outputProfile (b : ℕ) (t : ℂ) : ℂ :=
  complexKernelGerm t * sourceProfile b t / (π : ℂ)

def outputProfileCoeff (b n : ℕ) : ℂ :=
  ∑ j ∈ range (n+1), (kernelCoeff j : ℂ) / ((π : ℂ) * (index b : ℂ) ^ (n-j+1))

theorem outputProfile_series (b : ℕ) (t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun n => t ^ n • outputProfileCoeff b n) (outputProfile b t) := by
  have hk := complexKernelGerm_series t ht
  have hs := sourceProfile_series b t ht
  have hp := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_iff.mpr hk.summable) (summable_norm_iff.mpr hs.summable)
  rw [hk.tsum_eq, hs.tsum_eq] at hp
  refine (hp.div_const (π : ℂ)).congr_fun fun n => ?_
  rw [Finset.sum_div, outputProfileCoeff, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : t ^ j * t ^ (n-j) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le h]
  simp only [sourceProfileCoeff, smul_eq_mul, div_eq_mul_inv, mul_inv]
  rw [mul_mul_mul_comm, he]
  ring

theorem output_profile (b : ℕ) : HasProfile (outputProfile b) (outputProfileCoeff b) where
  analytic t ht := by
    exact ((kernel_profile.analytic t ht).fun_mul ((source_profile b).analytic t ht)).div_const
  expansion := outputProfile_series b
  growth δ hδ hπ := by
    obtain ⟨M, hM, hb⟩ := kernel_profile.growth δ hδ hπ
    have hm := sectorMargin_pos hδ hπ
    refine ⟨M * (sectorMargin δ)⁻¹ / π, by positivity, fun t ht => ?_⟩
    rw [outputProfile, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (hb t ht) (norm_sourceProfile hδ hπ b ht) (norm_nonneg _) (by positivity))
      Real.pi_pos.le).trans_eq (by ring)

theorem HasProfile.estimate {g : ℂ → ℂ} {c : ℕ → ℂ} (hg : HasProfile g c)
    {δ : ℝ} (hδ : 0 < δ) (hπ : δ < π) :
    ∃ A > (0 : ℝ), (∀ n, ‖c n‖ ≤ A * 2 ^ n) ∧
      ∀ n : ℕ, ∀ t : ℂ, InUpperSector δ t →
        ‖g t - ∑ j ∈ range n, t ^ j • c j‖ ≤
          A * 2 ^ n * ‖t‖ ^ n * Real.exp (2 * Real.log 2 * ‖t‖) := by
  obtain ⟨M, hM, hb⟩ := hg.growth δ hδ hπ
  have hs := summable_halfMajorant_of_hasSum (hg.expansion (1/2) (by norm_num))
  refine ⟨M + ∑' k, halfMajorant c k,
    add_pos_of_pos_of_nonneg hM (tsum_nonneg (halfMajorant_nonneg _)), ?_, ?_⟩
  · intro n
    exact (halfMajorant_coeff_bound hs n).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hM.le) (by positivity))
  · intro n t ht
    exact norm_taylor_remainder_le_of_exp hg.expansion hM.le (by positivity) (hb t ht) n

theorem upper_arg_bounds {ρ : ℂ} (hρ : 0 < ρ.im) : 0 < ρ.arg ∧ ρ.arg < π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hρ.le) ?_,
    Complex.arg_lt_pi_iff.mpr (.inr hρ.ne')⟩
  intro he
  exact hρ.ne' (Complex.arg_eq_zero_iff.mp he.symm).2

theorem upper_sector_exists {ρ : ℂ} (hρ : 0 < ρ.im) :
    ∃ δ : ℝ, 0 < δ ∧ δ < π ∧ ρ.arg ∈ Icc δ (π-δ) := by
  obtain ⟨hl, hr⟩ := upper_arg_bounds hρ
  refine ⟨min ρ.arg (π - ρ.arg), lt_min hl (sub_pos.mpr hr),
    (min_le_left _ _).trans_lt hr, min_le_left _ _, ?_⟩
  exact le_sub_comm.mp (min_le_right _ _)

theorem upper_scale {δ : ℝ} {ρ : ℂ} (ha : ρ.arg ∈ Icc δ (π-δ)) {x : ℝ} (hx : 0 < x) :
    InUpperSector δ (ρ * (x : ℂ)) := by
  right
  rwa [Complex.arg_mul_ofReal _ hx]

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
