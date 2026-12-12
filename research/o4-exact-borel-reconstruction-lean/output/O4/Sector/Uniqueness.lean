module

public import O4.Sector.Readout
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniqueness for the discrete equation

Only squared summability of the candidate solutions is needed here. Passing the
finite-section bound to the limit keeps the same strict contraction constant.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open Finset Filter
open scoped Topology
noncomputable section

variable {T : ℕ → ℕ → ℂ} {p y w : ℕ → ℂ} {q : ℝ}

theorem norm_sq_summable (h : Summable (fun j => ‖y j‖)) :
    Summable (fun j => ‖y j‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    (h.mul_left (∑' j, ‖y j‖))
  intro j
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h.le_tsum j (fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem diff_sq_summable (hy : Summable (fun j => ‖y j‖ ^ 2))
    (hw : Summable (fun j => ‖w j‖ ^ 2)) :
    Summable (fun j => ‖y j - w j‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ ((hy.add hw).mul_left 2)
  intro j
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖y j‖ - ‖w j‖)]

/-- The finite-section estimate implies the `ℓ²` estimate for a matrix sum. -/
theorem TransferBound.limit (ht : TransferBound T 1 q)
    (hy : Summable (fun j => ‖y j‖ ^ 2))
    (hr : ∀ j, Summable (fun k => T j k * y k)) :
    (∑' j, ‖∑' k, T j k * y k‖ ^ 2) ≤ q * ∑' k, ‖y k‖ ^ 2 := by
  refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun N => ?_
  have hl : Tendsto (fun m => ∑ j ∈ range N, ‖∑ k ∈ range m, T j k * y k‖ ^ 2)
      atTop (𝓝 (∑ j ∈ range N, ‖∑' k, T j k * y k‖ ^ 2)) :=
    tendsto_finsetSum _ fun j _ => (hr j).hasSum.tendsto_sum_nat.norm.pow 2
  refine le_of_tendsto_of_tendsto hl (hy.hasSum.tendsto_sum_nat.const_mul q) ?_
  exact Eventually.of_forall fun m => by simpa using ht N m y

/-- Difference of two solutions with the same source. -/
theorem IsSolution.sub (h : IsSolution T p y) (h' : IsSolution T p w) :
    IsSolution T 0 (fun j => y j - w j) := by
  constructor
  · intro j
    simpa only [mul_sub] using (h.row j).sub (h'.row j)
  · intro j
    simp only [mul_sub, (h.row j).tsum_sub (h'.row j), Pi.zero_apply]
    linear_combination h.eqn j - h'.eqn j

theorem IsSolution.eq_zero (h : IsSolution T 0 y)
    (hy : Summable (fun j => ‖y j‖ ^ 2)) (ht : TransferBound T 1 q) (hq : q < 1) :
    y = 0 := by
  have hnorm (j : ℕ) : ‖y j‖ ^ 2 = ‖∑' k, T j k * y k‖ ^ 2 := by
    have hyj : y j = -(Complex.I * ∑' k, T j k * y k) :=
      eq_neg_of_add_eq_zero_left (h.eqn j)
    rw [hyj, norm_neg, norm_mul, Complex.norm_I, one_mul]
  have hsum : (∑' j, ‖y j‖ ^ 2) ≤ q * ∑' j, ‖y j‖ ^ 2 :=
    (tsum_congr hnorm).le.trans (ht.limit hy h.row)
  have hn : (∑' j, ‖y j‖ ^ 2) ≤ 0 := by
    by_contra! hpos
    have hlt := mul_lt_mul_of_pos_right hq hpos
    rw [one_mul] at hlt
    exact hlt.not_ge hsum
  funext j
  have hsq := (hy.le_tsum j (fun _ _ => sq_nonneg _)).trans hn
  exact norm_eq_zero.mp (le_antisymm (Real.le_sqrt_of_sq_le hsq |>.trans_eq Real.sqrt_zero)
    (norm_nonneg _))

/-- Any separately constructed square-summable solution must equal the summed response. -/
theorem IsSolution.unique (h : IsSolution T p y) (h' : IsSolution T p w)
    (hy : Summable (fun j => ‖y j‖ ^ 2)) (hw : Summable (fun j => ‖w j‖ ^ 2))
    (ht : TransferBound T 1 q) (hq : q < 1) : y = w := by
  have he := (h.sub h').eq_zero (diff_sq_summable hy hw) ht hq
  exact funext fun j => sub_eq_zero.mp (congrFun he j)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
