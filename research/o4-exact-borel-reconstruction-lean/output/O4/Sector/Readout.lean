module

public import O4.Sector.Energy
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# Summing the delayed response

Summing at fixed total weight first gives the sector ordering. Summing in
the opposite order gives the bilinear evaluation of the discrete solution.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open Finset
noncomputable section

/-- Sum over the total weights, keeping the starting coordinate fixed. -/
def total (x : ℕ → ℕ → ℂ) (j : ℕ) : ℂ := ∑' n, x n j

/-- Finite bilinear evaluation of a response at order `n`. -/
def readout (u : ℕ → ℂ) (x : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range n, u j * x n j

/-- Absolute summability after grouping by total weight and first node. -/
def Joint (x : ℕ → ℕ → ℂ) : Prop := Summable (fun ij : ℕ × ℕ => ‖x ij.1 ij.2‖)

/-- A coordinate form of `(I + i T) y = p`. -/
structure IsSolution (T : ℕ → ℕ → ℂ) (p y : ℕ → ℂ) : Prop where
  row : ∀ j, Summable (fun k => T j k * y k)
  eqn : ∀ j, y j + Complex.I * ∑' k, T j k * y k = p j

variable {T x : ℕ → ℕ → ℂ} {p u : ℕ → ℂ} {q U : ℝ}

theorem Joint.summable (hx : Joint x) : Summable (fun ij : ℕ × ℕ => x ij.1 ij.2) :=
  Summable.of_norm hx

theorem Joint.column (hx : Joint x) (j : ℕ) : Summable (fun n => x n j) :=
  hx.summable.prod_symm.prod_factor j

theorem Joint.norm_total (hx : Joint x) : Summable (fun j => ‖total x j‖) := by
  have hnorm : Summable (fun ij : ℕ × ℕ => ‖x ij.1 ij.2‖) := hx
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => norm_tsum_le_tsum_norm (hnorm.prod_symm.prod_factor j)) hnorm.prod_symm.prod

theorem Joint.multiply (hx : Joint x) (hu : ∀ j, ‖u j‖ ≤ U) :
    Summable (fun ij : ℕ × ℕ => u ij.2 * x ij.1 ij.2) := by
  have hnorm : Summable (fun ij : ℕ × ℕ => ‖x ij.1 ij.2‖) := hx
  refine Summable.of_norm_bounded (hnorm.mul_left U) fun ij => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hu ij.2) (norm_nonneg _)

theorem Joint.product_total (hx : Joint x) (hu : ∀ j, ‖u j‖ ≤ U) :
    Summable (fun j => u j * total x j) := by
  refine Summable.of_norm_bounded (hx.norm_total.mul_left U) fun j => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hu j) (norm_nonneg _)

/-- Fubini for the sector readout. Both iterated sums converge absolutely. -/
theorem IsResponse.readout_hasSum (h : IsResponse T p x) (hx : Joint x)
    (hu : ∀ j, ‖u j‖ ≤ U) :
    HasSum (readout u x) (∑' j, u j * total x j) := by
  have hf := hx.multiply hu
  have he : readout u x = fun n => ∑' j, u j * x n j := by
    funext n
    exact (tsum_eq_sum (s := range n) (fun j hj => by
      rw [h.vanish (le_of_not_gt (mt mem_range.mpr hj)), mul_zero])).symm
  rw [he]
  have hcomm := Summable.tsum_comm (f := fun n j => u j * x n j) hf
  have heq : (∑' j, u j * total x j) = ∑' n, ∑' j, u j * x n j := by
    rw [← hcomm]
    exact tsum_congr fun j => ((hx.column j).tsum_mul_left (u j)).symm
  rw [heq]
  exact hf.prod.hasSum

/-- A single source at zero total weight. -/
theorem source_hasSum (z : ℂ) : HasSum (fun n : ℕ => if n = 0 then z else 0) z := by
  have h : ∀ n : ℕ, n ∉ ({0} : Finset ℕ) → (if n = 0 then z else 0) = 0 := by
    intro n hn
    simp only [mem_singleton] at hn
    exact ite_eq_right hn
  simpa using hasSum_sum_of_ne_finset_zero h

/-- Evaluating a delay equation at fugacity one recovers the discrete resolvent equation. -/
theorem IsResponse.solution (h : IsResponse T p x) (hx : Joint x)
    (ht : TransferBound T 1 q) : IsSolution T p (total x) := by
  have hrow (j k : ℕ) : ‖T j k‖ ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (ht.entry_sq j k)
  refine ⟨fun j => hx.product_total (hrow j), fun j => ?_⟩
  have hs := (source_hasSum (p j)).add ((h.readout_hasSum hx (hrow j)).mul_left (-Complex.I))
  have htail : HasSum (fun m => x (m + (j + 1)) j)
      (p j + -Complex.I * ∑' k, T j k * total x k) := by
    simpa only [h.shift j, readout] using hs
  have hz : ∑ n ∈ range (j + 1), x n j = 0 := by
    refine sum_eq_zero fun n hn => ?_
    exact h.vanish (Nat.le_of_lt_succ (mem_range.mp hn))
  have heq : total x j = p j + -Complex.I * ∑' k, T j k * total x k := by
    change (∑' n, x n j) = _
    rw [← (hx.column j).sum_add_tsum_nat_add (j + 1), hz, zero_add, htail.tsum_eq]
  rw [heq]
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
