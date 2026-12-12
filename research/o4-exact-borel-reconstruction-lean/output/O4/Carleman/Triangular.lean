module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Nat.Basic

/-!
# Inversion of a triangular convolution system

Only the leading map needs to be a bijection. The later maps need not be linear.
-/

@[expose] public section
open Finset

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

variable {E : Type*} [AddCommGroup E] (A : E ≃ E) (B : ℕ → E → E) (g : ℕ → E)

/-- Coefficient recursion with the leading term already absorbed into the map \(A\). -/
def solve (n : ℕ) : E :=
  Nat.strongRecOn n (motive := fun _ => E) fun m prev =>
    A.symm (g m - ∑ j ∈ range m, if hj : j < m then
      B (j + 1) (prev (m - (j + 1)) (by omega)) else 0)

theorem solve_eq (m : ℕ) :
    A (solve A B g m) = g m - ∑ j ∈ range m, B (j + 1) (solve A B g (m - (j + 1))) := by
  conv_lhs =>
    arg -1
    unfold solve
    rw [Nat.strongRecOn_eq]
  rw [Equiv.apply_symm_apply]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact dite_eq_left (Finset.mem_range.mp hj)

theorem solve_iff (p : ℕ → E) :
    (∀ m, A (p m) = g m - ∑ j ∈ range m, B (j + 1) (p (m - (j + 1)))) ↔
      p = solve A B g := by
  constructor
  · intro hp
    funext m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      apply A.injective
      rw [hp m, solve_eq]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have := Finset.mem_range.mp hj
      rw [ih (m - (j + 1)) (by omega)]
  · rintro rfl
    exact solve_eq A B g

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
