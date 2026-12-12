module

public import O4.Carleman.Coefficient
public import O4.Carleman.Triangular
import Mathlib.Tactic.Abel

/-!
# The unique all-orders weighted perturbative basis

The construction uses only the pinned real kernel coefficients and sources.
Each degree is solved in the same Hilbert space using the same leading inverse.
The coefficient equations below are equivalent to the literal a.e. statement
from the challenge.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
noncomputable section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction
namespace Carleman

/-- One degree of the left-hand side of BBV (57) as an \(L^2\) element. -/
def equation (p : WeightedBasis) (a m : ℕ) : H :=
  p a m + ∑ j ∈ range (m + 1), coefficient j (p a (m - j))

theorem equation_apply (p : WeightedBasis) (a m : ℕ) :
    ∀ᵐ x ∂μ, equation p a m x =
      p a m x + ∑ j ∈ range (m + 1),
        (∫ y in Ioi (0 : ℝ), Real.exp (-(x + y) / 2) * kernelCoeff j * y ^ j * p a (m - j) y /
          (Real.pi * (x + y))) := by
  let F : ℕ → H := fun j => coefficient j (p a (m - j))
  have hF := ae_all_iff.2 (fun j : ℕ => coefficient_apply j (p a (m - j)))
  filter_upwards [Lp.coeFn_add (p a m) (∑ j ∈ range (m + 1), F j),
    Lp.coeFn_fun_finsetSum (range (m + 1)) F, hF] with x hx hsum h
  change (p a m + ∑ j ∈ range (m + 1), F j : H) x = _
  rw [hx, Pi.add_apply, hsum]
  exact congrArg (p a m x + ·) (sum_congr rfl fun j _ => h j)

theorem isBasis_iff_equation (p : WeightedBasis) :
    IsPerturbativeBasis p ↔ ∀ a m, equation p a m = source a m := by
  constructor
  · intro hp a m
    apply Lp.ext
    filter_upwards [hp a m, equation_apply p a m, source_apply a m] with x h hx hy
    exact hx.trans (h.trans hy.symm)
  · intro hp a m
    filter_upwards [equation_apply p a m, source_apply a m] with x hx hy
    rw [hp a m] at hx
    exact hx.symm.trans hy

theorem equation_split (p : WeightedBasis) (a m : ℕ) :
    equation p a m = leading (p a m) +
      ∑ j ∈ range m, coefficient (j + 1) (p a (m - (j + 1))) := by
  rw [equation, sum_range_succ', Nat.sub_zero, leading_apply]
  abel

/-- The all-orders solution to the original weighted recurrence. -/
def basis : WeightedBasis := fun a =>
  solve leading.toEquiv (fun j => coefficient j) (source a)

theorem isBasis_iff_eq (p : WeightedBasis) : IsPerturbativeBasis p ↔ p = basis := by
  rw [isBasis_iff_equation]
  have h (a : ℕ) : (∀ m, equation p a m = source a m) ↔ p a = basis a := by
    simp_rw [equation_split, ← eq_sub_iff_add_eq]
    exact solve_iff leading.toEquiv (fun j => coefficient j) (source a) (p a)
  exact (forall_congr' h).trans funext_iff.symm

theorem isBasis : IsPerturbativeBasis basis := (isBasis_iff_eq basis).2 rfl

theorem basis_equation (a m : ℕ) :
    basis a m + ∑ j ∈ range (m + 1), coefficient j (basis a (m - j)) = source a m :=
  (isBasis_iff_equation basis).1 isBasis a m

theorem basis_recurrence (a m : ℕ) :
    leading (basis a m) =
      source a m - ∑ j ∈ range m, coefficient (j + 1) (basis a (m - (j + 1))) :=
  solve_eq leading.toEquiv (fun j => coefficient j) (source a) m

end Carleman

/-- Existence and uniqueness of all the weighted coefficients of BBV (57)
in the exact spaces and with the exact a.e. convention of Atlas 62. -/
theorem existsUnique_perturbativeBasis : ∃! p : WeightedBasis, IsPerturbativeBasis p :=
  ⟨Carleman.basis, Carleman.isBasis, fun p hp => (Carleman.isBasis_iff_eq p).1 hp⟩

theorem IsPerturbativeBasis.unique {p q : WeightedBasis}
    (hp : IsPerturbativeBasis p) (hq : IsPerturbativeBasis q) : p = q :=
  existsUnique_perturbativeBasis.unique hp hq

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
end
