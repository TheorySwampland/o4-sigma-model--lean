module

public import O4.Sector.Bound
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite-horizon estimate in total sector order

An incoming node of label `j+1` delays the rest of the walk by exactly `j+1`.
For each output coordinate, its source and all later interactions occupy disjoint
time indices. Their squared norms therefore add with no loss of the contraction
constant. This argument needs neither a bound on the matrix of absolute values
nor an interchange of two infinite expansions.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open Finset
noncomputable section

/-- A discrete response whose coordinate `j` has delay `j+1`. -/
structure IsResponse (T : ℕ → ℕ → ℂ) (p : ℕ → ℂ) (x : ℕ → ℕ → ℂ) : Prop where
  vanish : ∀ {n j}, n ≤ j → x n j = 0
  start : ∀ j, x (j + 1) j = p j
  step : ∀ j {m : ℕ}, 0 < m →
    x (j + 1 + m) j = -Complex.I * ∑ k ∈ range m, T j k * x m k

variable {T x : ℕ → ℕ → ℂ} {p : ℕ → ℂ} {R P q : ℝ}

theorem IsResponse.shift (h : IsResponse T p x) (j m : ℕ) :
    x (m + (j + 1)) j = (if m = 0 then p j else 0) +
      -Complex.I * ∑ k ∈ range m, T j k * x m k := by
  rw [Nat.add_comm m]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h.start]
  · rw [h.step j hm, ite_eq_right hm.ne', zero_add]

theorem IsResponse.shift_sq (h : IsResponse T p x) (R : ℝ) (j m : ℕ) :
    (R ^ (j + 1 + m)) ^ 2 * ‖x (j + 1 + m) j‖ ^ 2 =
      (if m = 0 then (R ^ (j + 1)) ^ 2 * ‖p j‖ ^ 2 else 0) +
      (R ^ m) ^ 2 * ((R ^ (j + 1)) ^ 2 * ‖∑ k ∈ range m, T j k * x m k‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h.start]
  · rw [h.step j hm, norm_mul, norm_neg, Complex.norm_I, one_mul, ite_eq_right hm.ne',
      zero_add, pow_add, mul_pow]
    ring

/-- Estimate a single column, extending the summation interval at its far endpoint. -/
theorem IsResponse.column (h : IsResponse T p x) (R : ℝ) (N j : ℕ) :
    ∑ n ∈ range N, (R ^ n) ^ 2 * ‖x n j‖ ^ 2 ≤
      (R ^ (j + 1)) ^ 2 * ‖p j‖ ^ 2 +
      ∑ m ∈ range N, (R ^ m) ^ 2 *
        ((R ^ (j + 1)) ^ 2 * ‖∑ k ∈ range m, T j k * x m k‖ ^ 2) := by
  calc
    _ ≤ ∑ n ∈ range (j + 1 + N), (R ^ n) ^ 2 * ‖x n j‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _))
        (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ _ := by
      rw [sum_range_add, sum_eq_zero (s := range (j + 1)) (by
        intro i hi
        rw [h.vanish (Nat.le_of_lt_succ (mem_range.mp hi)), norm_zero, zero_pow (by decide :
          (2 : ℕ) ≠ 0), mul_zero]), zero_add]
      simp_rw [h.shift_sq R j]
      rw [sum_add_distrib, sum_ite_eq']
      exact add_le_add_left (by split <;> first | exact le_rfl | positivity) _

/-- Squared amplitudes over a finite triangle of total weights. -/
def mass (x : ℕ → ℕ → ℂ) (R : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, (R ^ n) ^ 2 * ∑ j ∈ range n, ‖x n j‖ ^ 2

theorem IsResponse.mass_eq (h : IsResponse T p x) (R : ℝ) (N : ℕ) :
    mass x R N = ∑ j ∈ range N, ∑ n ∈ range N, (R ^ n) ^ 2 * ‖x n j‖ ^ 2 := by
  unfold mass
  rw [sum_comm (s := range N) (t := range N)]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_sum]
  refine sum_subset (range_mono (mem_range.mp hn).le) fun j _ hj => ?_
  rw [h.vanish (le_of_not_gt (mt mem_range.mpr hj)), norm_zero]
  simp

/-- The transfer acts on a common input row at each delay-corrected time. -/
theorem IsResponse.mass_le_add (h : IsResponse T p x) (hp : EndpointBound p R P)
    (ht : TransferBound T R q) (N : ℕ) :
    mass x R N ≤ P + q * mass x R N := by
  conv_lhs => rw [h.mass_eq R N]
  refine (sum_le_sum (fun j _ => h.column R N j)).trans ?_
  rw [sum_add_distrib, sum_comm (s := range N) (t := range N)]
  refine add_le_add (hp N) ?_
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← mul_sum, mul_left_comm q]
  exact mul_le_mul_of_nonneg_left (ht N m (x m)) (sq_nonneg _)

theorem IsResponse.mass_le (h : IsResponse T p x) (hp : EndpointBound p R P)
    (ht : TransferBound T R q) (hq : q < 1) (N : ℕ) :
    mass x R N ≤ P / (1 - q) := by
  rw [le_div_iff₀ (sub_pos.mpr hq)]
  have hh := h.mass_le_add hp ht N
  calc
    _ = (mass x R N - q * mass x R N) := by ring
    _ ≤ P := sub_le_iff_le_add.mpr hh

/-- Each individual amplitude decays exponentially in the total weight. -/
theorem IsResponse.norm_le (h : IsResponse T p x) (hp : EndpointBound p R P)
    (ht : TransferBound T R q) (hq : q < 1) (hR : 1 < R) (n j : ℕ) :
    ‖x n j‖ ≤ Real.sqrt (P / (1 - q)) * R⁻¹ ^ n := by
  have hr : 0 < R := zero_lt_one.trans hR
  have hd := div_nonneg hp.nonneg (sub_pos.mpr hq).le
  by_cases hj : j < n
  · rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr n), mul_comm]
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hd, mul_pow]
    refine le_trans ?_ (h.mass_le hp ht hq (n + 1))
    unfold mass
    refine le_trans ?_ (single_le_sum (fun m _ =>
      mul_nonneg (sq_nonneg _) (sum_nonneg fun k _ => sq_nonneg _)) (self_mem_range_succ n))
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun k => ‖x n k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_range.mpr hj)) (sq_nonneg _)
  · rw [h.vanish (le_of_not_gt hj), norm_zero]
    positivity

/-- Absolute summability over total order and endpoint together. This does not
assert absolute convergence over the individual ungrouped paths. -/
theorem IsResponse.summable_norm (h : IsResponse T p x) (hp : EndpointBound p R P)
    (ht : TransferBound T R q) (hq : q < 1) (hR : 1 < R) :
    Summable (fun ij : ℕ × ℕ => ‖x ij.1 ij.2‖) := by
  have hr : 0 < R := zero_lt_one.trans hR
  have hgeo : ‖R⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_lt_one_of_one_lt₀ hR
  let D := Real.sqrt (P / (1 - q))
  have hg : Summable (fun n : ℕ => (n : ℝ) * (D * R⁻¹ ^ n)) := by
    simpa only [pow_one, mul_left_comm D] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hgeo).mul_left D
  have hz : ∀ n j, j ∉ range n → ‖x n j‖ = 0 :=
    fun _ _ hj => by rw [h.vanish (le_of_not_gt (mt mem_range.mpr hj)), norm_zero]
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun n => summable_of_ne_finset_zero (hz n), ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_ hg
  intro n
  rw [tsum_eq_sum (hz n)]
  calc
    _ ≤ ∑ _j ∈ range n, D * R⁻¹ ^ n := sum_le_sum fun j _ => h.norm_le hp ht hq hR n j
    _ = _ := by simp

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
