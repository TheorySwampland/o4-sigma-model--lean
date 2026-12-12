module

public import ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Definition

/-!
# Numerical evaluation of the ordered O(4) paths

The edge array is a free input. In particular, no energy observable is used to choose it.
The return edge and the upper-side factor at each visited node match the formal path.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

noncomputable section

/-- Value of a path starting at label `a`, visiting its listed nodes, then returning to 0. -/
def evalPath (A : ℕ → ℕ → ℂ) (a : ℕ) : List ℕ → ℂ
  | [] => A a 0
  | l :: rest => A a l * (Complex.I * residue l) * evalPath A l rest

/-- The entire sector of total weight `n` for an array of evaluated edges. -/
def evalSector (A : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  2 * ∑ c : Composition n, evalPath A 0 c.blocks

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
