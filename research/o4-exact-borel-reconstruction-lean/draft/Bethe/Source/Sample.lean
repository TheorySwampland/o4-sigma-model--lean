module

public import O4.Bethe.Boundary
public import O4.Sector.Mode
public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener

/-!
# Weighted even-node samples of the physical transform

Index j corresponds to the positive even node 2(j+1). The weighted samples
are absolutely summable. If u represents U on the positive half-line, the
sampled vector is the difference of the source vector and the adjoint applied
to u. Both statements concern the independently defined physical density.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe

open MeasureTheory Set Complex Sector

noncomputable section

variable {B : ℝ}

def weightedSample (χ : RapiditySpace B) (j : ℕ) : ℂ :=
  residueWeight B j * physicalQ χ (rate j)

theorem weightedSample_summable (hB : 0 < B) {χ : RapiditySpace B}
    (hχ : IsRapidityDensity B χ) :
    Summable (fun j => ‖weightedSample χ j‖) := by
  obtain ⟨A, hA⟩ := physicalQ_far hB hχ
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((residueWeight_summable hB).mul_right |A|)
  intro j
  have hr : 2 ≤ rate j := by unfold rate; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs : 2 ≤ ‖(rate j : ℂ)‖ := hr.trans ((ofReal_re _).symm.le.trans (re_le_norm _))
  rw [weightedSample, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hA _ (by rw [ofReal_re]; exact (rate_pos j).le) hs).trans
    ((div_le_div_of_nonneg_right (le_abs_self A) (by positivity)).trans
      (div_le_self (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))))

theorem weightedSample_mem (hB : 0 < B) {χ : RapiditySpace B}
    (hχ : IsRapidityDensity B χ) : Memℓp (weightedSample χ) 2 :=
  channel_mem (norm_sq_summable (weightedSample_summable hB hχ))

theorem synthesis_adjoint_laplace (hB : 0 < B) (u : Continuum) (j : ℕ) :
    (synthesis B).adjoint u j = residueWeight B j * halfPlaneLaplace u (rate j) := by
  rw [synthesis_adjoint hB, halfPlaneLaplace_def]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [modeFn, ofReal_exp, ofReal_neg, ofReal_mul, neg_mul]
  rw [mul_comm (t : ℂ), mul_comm]

theorem weightedSample_eq_vector (hB : 0 < B) (χ : RapiditySpace B)
    (u : Continuum) (hu : ∀ s ∈ openRightHalfPlane, -regularQ χ s = halfPlaneLaplace u s) :
    weightedSample χ = ⇑(poleVector B - (synthesis B).adjoint u) := by
  funext j
  change weightedSample χ j = poleVector B j - (synthesis B).adjoint u j
  have hr : 2 ≤ rate j := by unfold rate; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs : (rate j : ℂ) ∈ openRightHalfPlane := by simpa using rate_pos j
  have hne : (rate j : ℂ) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [ofReal_re, one_re] at h'
    linarith
  have hp : poleValue j = 1 / (1 - (rate j : ℂ)) := by
    rw [poleValue, rate, ofReal_inv, ofReal_sub, ofReal_one, one_div]
  rw [weightedSample, poleVector_apply hB, synthesis_adjoint_laplace hB, ← hu _ hs,
    physicalQ_eq_regular χ hne, hp]
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Bethe
