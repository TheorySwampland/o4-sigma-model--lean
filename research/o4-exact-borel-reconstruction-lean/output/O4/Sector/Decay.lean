module

public import O4.Sector.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Obtaining the exponential bounds from the split weights

A single pointwise bound on the numerical edge array and an exponential
majorant for the split factors suffice for every weighted estimate apart
from the strict contraction at radius one.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open Finset
noncomputable section

variable {A : ℕ → ℕ → ℂ} {r : ℕ → ℂ} {R P M a : ℝ}

/-- A coordinatewise geometric majorant gives an exponential square-summability margin. -/
theorem endpoint_of_decay (hr : ∀ j, ‖r j‖ ≤ a ^ (j + 1)) (ha : 0 < a) (ha1 : a < 1) :
    ∃ R > (1 : ℝ), ∃ P : ℝ, EndpointBound r R P := by
  obtain ⟨R, hR, hR'⟩ := exists_between ((one_lt_inv₀ ha).mpr ha1)
  have hR0 := zero_lt_one.trans hR
  have hRa : R * a < 1 := (lt_div_iff₀ ha).mp (by simpa only [one_div] using hR')
  have h0 : 0 ≤ R * a := (mul_pos hR0 ha).le
  have hs : Summable (fun j : ℕ => ((R * a) ^ (j + 1)) ^ 2) := by
    have hsq : (R * a) ^ 2 < 1 := by
      simpa using (sq_lt_sq₀ h0 zero_le_one).mpr hRa
    have hg := (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (sq_nonneg (R * a)) hsq)
    simpa only [← pow_mul, Nat.mul_comm 2] using hg
  refine ⟨R, hR, ∑' j : ℕ, ((R * a) ^ (j + 1)) ^ 2, fun N => ?_⟩
  refine le_trans (sum_le_sum fun j _ => ?_) (hs.sum_le_tsum (range N) fun j _ => sq_nonneg _)
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hr j) 2) (sq_nonneg _)

lemma outgoing_bound (hA : ∀ i j, ‖A i j‖ ≤ M) (hr : EndpointBound r R P) :
    EndpointBound (outgoing A r) R (P * M ^ 2) := by
  intro N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr N) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [outgoing, norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA _ _) _) (sq_nonneg _))
    (sq_nonneg _)

lemma incoming_bound (hA : ∀ i j, ‖A i j‖ ≤ M) (hr : EndpointBound r 1 P) (j : ℕ) :
    ‖incoming A r j‖ ≤ M * Real.sqrt P := by
  rw [incoming, norm_mul]
  exact mul_le_mul (hA _ _) (Real.le_sqrt_of_sq_le (hr.entry_sq j)) (norm_nonneg _)
    ((norm_nonneg _).trans (hA 0 0))

lemma interaction_row (hA : ∀ i j, ‖A i j‖ ≤ M) (hr : EndpointBound r 1 P) (j m : ℕ) :
    ∑ k ∈ range m, ‖interaction A r j k‖ ^ 2 ≤ ‖r j‖ ^ 2 * M ^ 2 * P := by
  have hm : ∑ k ∈ range m, ‖r k‖ ^ 2 ≤ P := by simpa using hr m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ‖r j‖ ^ 2 * M ^ 2))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [interaction, norm_neg, norm_mul, norm_mul, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA _ _) _) (sq_nonneg _))
    (sq_nonneg _)

/-- An explicit finite bound on the weighted interaction, without any unbounded
operator multiplication. -/
theorem interaction_bound (hA : ∀ i j, ‖A i j‖ ≤ M)
    (hr : EndpointBound r R P) (hR : 1 ≤ R) :
    TransferBound (interaction A r) R (P * M ^ 2 * P) := by
  have hr₁ := hr.mono zero_le_one hR
  apply TransferBound.of_sq_sum
  intro N m
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hr N) (sq_nonneg _)) hr.nonneg)
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (interaction_row hA hr₁ j m) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
