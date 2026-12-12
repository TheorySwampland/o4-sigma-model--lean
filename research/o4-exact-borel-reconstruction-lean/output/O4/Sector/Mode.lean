module

public import O4.Sector.Reconstruction
public import O4.Carleman.Schur
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The concrete O(4) exponential modes

All synthesis operators below converge in operator norm for every positive
rapidity. Their evaluation on a vector agrees with the pointwise series
almost everywhere. The half-line measure is ordinary Lebesgue measure.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal lp
noncomputable section

/-- The complex Hankel space. -/
abbrev Continuum := Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))

/-- Positive pole attached to discrete coordinate `j`. -/
def rate (j : ℕ) : ℝ := 2 * ((j : ℝ) + 1)

theorem rate_pos (j : ℕ) : 0 < rate j := by unfold rate; positivity

/-- Representative of the decaying exponential for node `j+1`. -/
def modeFn (j : ℕ) (t : ℝ) : ℂ := Real.exp (-(t * rate j))

theorem modeFn_mem (j : ℕ) : MemLp (modeFn j) 2 Carleman.μ :=
  (Carleman.memLp_exponential (rate_pos j)).ofReal

/-- Exponential vector in the Hankel Hilbert space. -/
def mode (j : ℕ) : Continuum := (modeFn_mem j).toLp _

theorem mode_apply (j : ℕ) : ⇑(mode j) =ᵐ[Carleman.μ] modeFn j :=
  (modeFn_mem j).coeFn_toLp

theorem mode_gram (j k : ℕ) :
    ⟪mode j, mode k⟫_ℂ = ((rate j + rate k)⁻¹ : ℝ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ t in Ioi (0 : ℝ), (Real.exp (-(rate j + rate k) * t) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [mode_apply j, mode_apply k] with t hj hk
      rw [hj, hk, RCLike.inner_apply]
      simp only [modeFn, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [show -(t * rate k) + -(t * rate j) = -(rate j + rate k) * t by ring]
    _ = _ := by
      rw [integral_complex_ofReal, integral_exp_mul_Ioi
        (neg_neg_of_pos (add_pos (rate_pos j) (rate_pos k))) 0]
      rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

theorem mode_norm_sq (j : ℕ) : ‖mode j‖ ^ 2 = (4 * ((j : ℝ) + 1))⁻¹ := by
  have h := congrArg Complex.re (mode_gram j j)
  rw [show (⟪mode j, mode j⟫_ℂ).re = ‖mode j‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _, Complex.ofReal_re] at h
  rw [h, show rate j + rate j = 4 * ((j : ℝ) + 1) by unfold rate; ring]

theorem mode_norm_le (j : ℕ) : ‖mode j‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [mode_norm_sq, one_pow]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])

/-- Scalar integral of a mode against a vector, with no conjugation on the vector. -/
theorem mode_inner (x : Continuum) (j : ℕ) :
    ⟪mode j, x⟫_ℂ = ∫ t in Ioi (0 : ℝ), modeFn j t * x t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mode_apply j] with t ht
  rw [ht, RCLike.inner_apply']
  simp only [modeFn, Complex.conj_ofReal]

variable {B : ℝ}

theorem residueWeight_summable (hB : 0 < B) : Summable (fun j => ‖residueWeight B j‖) := by
  have h0 : 0 ≤ nu B := (Real.exp_pos _).le
  have h1 : nu B < 1 := by rw [nu, Real.exp_lt_one_iff]; linarith
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_residueWeight_le B)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1))

/-- Individual rank-one term of the weighted synthesis operator. -/
def synthesisTerm (B : ℝ) (j : ℕ) : Channel →L[ℂ] Continuum :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).smulRight (residueWeight B j • mode j)

/-- The map denoted by `V_B` in the analytic argument. -/
def synthesis (B : ℝ) : Channel →L[ℂ] Continuum := ∑' j, synthesisTerm B j

theorem synthesisTerm_apply (B : ℝ) (j : ℕ) (y : Channel) :
    synthesisTerm B j y = (y j * residueWeight B j) • mode j := by
  change y j • residueWeight B j • mode j = _
  rw [smul_smul]

theorem synthesisTerm_norm (B : ℝ) (j : ℕ) :
    ‖synthesisTerm B j‖ ≤ ‖residueWeight B j‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rw [synthesisTerm_apply, norm_smul, norm_mul]
  calc
    _ ≤ (‖y j‖ * ‖residueWeight B j‖) * 1 :=
      mul_le_mul_of_nonneg_left (mode_norm_le j) (by positivity)
    _ ≤ _ := by
      rw [mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm two_ne_zero y j) (norm_nonneg _)

theorem synthesis_summable (hB : 0 < B) : Summable (synthesisTerm B) :=
  Summable.of_norm_bounded (residueWeight_summable hB) (synthesisTerm_norm B)

theorem synthesis_hasSum (hB : 0 < B) (y : Channel) :
    HasSum (fun j => (y j * residueWeight B j) • mode j) (synthesis B y) := by
  have h := (ContinuousLinearMap.apply ℂ Continuum y).hasSum
    (synthesis_summable hB).hasSum
  simpa only [ContinuousLinearMap.apply_apply, synthesisTerm_apply, synthesis] using h

theorem synthesis_unit (hB : 0 < B) (j : ℕ) :
    synthesis B (unitVector j) = residueWeight B j • mode j := by
  rw [← (synthesis_hasSum hB (unitVector j)).tsum_eq, tsum_eq_single j]
  · rw [unitVector, lp.single_apply_self, one_mul]
  · intro k hk
    rw [unitVector, lp.single_apply_ne _ _ _ hk, zero_mul, zero_smul]

theorem synthesis_adjoint (hB : 0 < B) (x : Continuum) (j : ℕ) :
    (synthesis B).adjoint x j =
      residueWeight B j * ∫ t in Ioi (0 : ℝ), modeFn j t * x t := by
  rw [adjoint_entry (synthesis_unit hB), mode_inner]

theorem synthesis_ae (hB : 0 < B) (y : Channel) :
    ∀ᵐ t ∂Carleman.μ, HasSum (fun j => y j * residueWeight B j * modeFn j t)
      (synthesis B y t) := by
  let v : ℕ → Continuum := fun j => (y j * residueWeight B j) • mode j
  have hv : Summable (fun j => ‖v j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((residueWeight_summable hB).mul_left ‖y‖)
    intro j
    rw [show v j = synthesisTerm B j y from (synthesisTerm_apply B j y).symm, mul_comm ‖y‖]
    exact ((synthesisTerm B j).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (synthesisTerm_norm B j) (norm_nonneg _))
  have he : ∀ᵐ t ∂Carleman.μ, ∀ j, v j t = y j * residueWeight B j * modeFn j t := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [mode_apply j, Lp.coeFn_smul (y j * residueWeight B j) (mode j)] with t ht hs
    change ((y j * residueWeight B j) • mode j : Continuum) t = _
    rw [hs, Pi.smul_apply, ht, smul_eq_mul]
  have hs : (∑' j, v j) = synthesis B y := (synthesis_hasSum hB y).tsum_eq
  rw [← hs]
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hv), he] with t ht he'
  exact ht.congr_fun fun j => (he' j).symm

/-- The weighted even-node source before applying the contour resolvent. -/
def poleVector (B : ℝ) : Channel := ∑' j, (residueWeight B j * poleValue j) • unitVector j

theorem poleVector_hasSum (hB : 0 < B) :
    HasSum (fun j => (residueWeight B j * poleValue j) • unitVector j) (poleVector B) := by
  refine Summable.hasSum (Summable.of_norm_bounded (residueWeight_summable hB) fun j => ?_)
  have hunit : ‖unitVector j‖ = 1 := by
    rw [unitVector, lp.norm_single (by simp), norm_one]
  rw [norm_smul, norm_mul, hunit, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_poleValue_le j)

theorem poleVector_apply (hB : 0 < B) (j : ℕ) :
    poleVector B j = residueWeight B j * poleValue j := by
  have h := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).hasSum (poleVector_hasSum hB)
  change HasSum (fun k => ((residueWeight B k * poleValue k) • unitVector k : Channel) j)
    (poleVector B j) at h
  rw [← h.tsum_eq, tsum_eq_single j]
  · rw [lp.coeFn_smul, Pi.smul_apply, unitVector, lp.single_apply_self, smul_eq_mul, mul_one]
  · intro k hk
    rw [lp.coeFn_smul, Pi.smul_apply, unitVector, lp.single_apply_ne _ _ _ (Ne.symm hk), smul_zero]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

/-!
# The three residue corrections

At order `j+1`, the kernel, source and direct scalar respectively have zero,
one and two powers of the source denominator. Their Hilbert-space realizations
are `V V†`, `V d` and `⟪d,d⟫`. The kernel calculation uses two successive
Hilbert pairings, avoiding an exchange of a conditional sum and an integral.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- Positive residue with its physical exponential suppression. -/
def residueMass (B : ℝ) (j : ℕ) : ℂ :=
  (nu B : ℂ) ^ (2 * (j + 1)) * residue (j + 1)

/-- Discrete correction to the real-part Hankel kernel. -/
def dampingKernel (B t : ℝ) : ℂ :=
  ∑' j, residueMass B j * modeFn j t

/-- Discrete correction to the positive-label source. -/
def sourceCorrection (B t : ℝ) : ℂ :=
  ∑' j, residueMass B j * poleValue j * modeFn j t

/-- Discrete correction to the direct term with two positive labels. -/
def scalarCorrection (B : ℝ) : ℂ :=
  ∑' j, residueMass B j * poleValue j ^ 2

variable {B t : ℝ}

theorem weight_sq (B : ℝ) (j : ℕ) : residueWeight B j ^ 2 = residueMass B j := by
  rw [residueWeight_sq, residueMass, pow_mul]

@[simp] theorem conj_residueMass (B : ℝ) (j : ℕ) :
    conj (residueMass B j) = residueMass B j := by rw [← weight_sq, map_pow, conj_residueWeight]

@[simp] theorem conj_modeFn (j : ℕ) (t : ℝ) : conj (modeFn j t) = modeFn j t := by
  simp only [modeFn, Complex.conj_ofReal]

@[simp] theorem conj_dampingKernel (B t : ℝ) :
    conj (dampingKernel B t) = dampingKernel B t := by
  simp [dampingKernel, Complex.conj_tsum]

@[simp] theorem conj_sourceCorrection (B t : ℝ) :
    conj (sourceCorrection B t) = sourceCorrection B t := by
  simp [sourceCorrection, Complex.conj_tsum]

@[simp] theorem conj_scalarCorrection (B : ℝ) : conj (scalarCorrection B) = scalarCorrection B := by
  simp [scalarCorrection, Complex.conj_tsum]

theorem modeFn_add (j : ℕ) (t s : ℝ) :
    modeFn j (t + s) = modeFn j t * modeFn j s := by
  rw [modeFn, modeFn, modeFn, ← Complex.ofReal_mul, ← Real.exp_add, add_mul, neg_add]

theorem modeFn_norm_le (j : ℕ) (ht : 0 ≤ t) : ‖modeFn j t‖ ≤ 1 := by
  rw [modeFn, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht (rate_pos _).le)

theorem mass_summable (hB : 0 < B) : Summable (fun j => ‖residueMass B j‖) := by
  simpa only [← weight_sq, norm_pow] using norm_sq_summable (residueWeight_summable hB)

theorem dampingKernel_summable (hB : 0 < B) (ht : 0 ≤ t) :
    Summable (fun j => ‖residueMass B j * modeFn j t‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (mass_summable hB)
  intro j
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (modeFn_norm_le _ ht)

theorem sourceCorrection_summable (hB : 0 < B) (ht : 0 ≤ t) :
    Summable (fun j => ‖residueMass B j * poleValue j * modeFn j t‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (mass_summable hB)
  intro j
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (modeFn_norm_le _ ht)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_poleValue_le _))

theorem scalarCorrection_hasSum (hB : 0 < B) :
    HasSum (fun j => residueMass B j * poleValue j ^ 2) ⟪poleVector B, poleVector B⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (poleVector B) (poleVector B)).congr_fun fun j => ?_
  rw [RCLike.inner_apply, poleVector_apply hB, map_mul, conj_poleValue, conj_residueWeight,
    ← weight_sq]
  ring

theorem scalarCorrection_eq (hB : 0 < B) :
    scalarCorrection B = ⟪poleVector B, poleVector B⟫_ℂ :=
  (scalarCorrection_hasSum hB).tsum_eq

theorem synthesis_pole_ae (hB : 0 < B) :
    ⇑(synthesis B (poleVector B)) =ᵐ[Carleman.μ] sourceCorrection B := by
  filter_upwards [synthesis_ae hB (poleVector B)] with t ht
  refine (ht.tsum_eq.symm.trans (tsum_congr fun j => ?_))
  rw [poleVector_apply hB, ← weight_sq]
  ring

theorem probe_exists (hB : 0 < B) (ht : 0 ≤ t) :
    ∃ y : Channel, ∀ j, y j = residueWeight B j * modeFn j t := by
  let a := fun j => residueWeight B j * modeFn j t
  have ha : Summable (fun j => ‖a j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (residueWeight_summable hB)
    intro j
    unfold a
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (modeFn_norm_le _ ht)
  exact ⟨⟨a, channel_mem (norm_sq_summable ha)⟩, fun _ => rfl⟩

theorem probe_inner {y : Channel} (hy : ∀ j, y j = residueWeight B j * modeFn j t)
    (w : Channel) :
    HasSum (fun j => w j * residueWeight B j * modeFn j t) ⟪y, w⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) y w).congr_fun fun j => ?_
  rw [RCLike.inner_apply, hy j, map_mul, conj_residueWeight, conj_modeFn, mul_assoc]

theorem probe_synthesis (hB : 0 < B) {y : Channel}
    (hy : ∀ j, y j = residueWeight B j * modeFn j t) :
    ⇑(synthesis B y) =ᵐ[Carleman.μ] fun s => dampingKernel B (t + s) := by
  filter_upwards [synthesis_ae hB y] with s hs
  refine hs.tsum_eq.symm.trans (tsum_congr fun j => ?_)
  rw [hy j, modeFn_add, ← weight_sq]
  ring

/-- Realization of the imaginary boundary correction as a bounded Hankel operator. -/
theorem dampingKernel_apply (hB : 0 < B) (x : Continuum) :
    ⇑(synthesis B ((synthesis B).adjoint x)) =ᵐ[Carleman.μ]
      fun t => ∫ s in Ioi (0 : ℝ), dampingKernel B (t + s) * x s := by
  filter_upwards [synthesis_ae hB ((synthesis B).adjoint x), Carleman.ae_pos] with t ht ht₀
  obtain ⟨y, hy⟩ := probe_exists hB ht₀.le
  rw [ht.unique (probe_inner hy _), adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [probe_synthesis hB hy] with s hs
  rw [RCLike.inner_apply', hs, conj_dampingKernel]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
