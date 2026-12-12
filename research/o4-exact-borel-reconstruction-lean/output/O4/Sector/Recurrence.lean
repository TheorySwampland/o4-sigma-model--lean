module

public import O4.Sector.Path
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Grouping paths by the first label

A positive total weight `n` is split into a first part `j+1` and a composition
of the remainder. The resulting recursion is finite at every weight.
Internal coordinate `j` has physical label `j+1`.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open Finset
noncomputable section

/-- Prepend a part of size `j+1` to a composition of `n-(j+1)`. -/
def prepend (n : ℕ) (x : Σ j : Fin n, Composition (n - (j.val + 1))) : Composition n where
  blocks := (x.1.val + 1) :: x.2.blocks
  blocks_pos := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact Nat.succ_pos _
    · exact x.2.blocks_pos h
  blocks_sum := by
    rw [List.sum_cons, x.2.blocks_sum, Nat.add_sub_of_le x.1.isLt]

theorem prepend_bijective {n : ℕ} (hn : 0 < n) : Function.Bijective (prepend n) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    have he := congrArg Composition.blocks h
    change (i.val + 1) :: c.blocks = (j.val + 1) :: d.blocks at he
    obtain ⟨hij, hcd⟩ := List.cons.inj he
    have h' : i = j := Fin.ext (Nat.succ.inj hij)
    subst j
    rw [Composition.ext hcd]
  · rintro ⟨l, hp, hs⟩
    cases l with
    | nil => simp at hs; omega
    | cons i t =>
      have hi : 0 < i := hp (by simp)
      rw [List.sum_cons] at hs
      refine ⟨⟨⟨i - 1, by omega⟩, ⟨t, fun hk ↦ hp (List.mem_cons_of_mem _ hk), ?_⟩⟩, ?_⟩
      · change t.sum = n - (i - 1 + 1)
        omega
      · apply Composition.ext
        change (i - 1 + 1) :: t = i :: t
        rw [Nat.sub_add_cancel hi]

/-- Head decomposition of an arbitrary composition sum without a change of multiplicity. -/
theorem sum_composition {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (f : List ℕ → M) :
    ∑ c : Composition n, f c.blocks =
      ∑ j ∈ range n, ∑ c : Composition (n - (j + 1)), f ((j + 1) :: c.blocks) := by
  let e := Equiv.ofBijective (prepend n) (prepend_bijective hn)
  rw [← e.sum_comp (fun c => f c.blocks), Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem sum_composition_zero {M : Type*} [AddCommMonoid M] (f : List ℕ → M) :
    ∑ c : Composition 0, f c.blocks = f [] := by
  have h : ∀ c : Composition 0, c.blocks = [] := fun c => c.blocks_eq_nil.mpr rfl
  simp [h, composition_card]

variable (A : ℕ → ℕ → ℂ) (z : ℂ) (r : ℕ → ℂ)

/-- Weighted sum of the paths of total weight `n` starting at a fixed label. -/
def tail (a n : ℕ) : ℂ := z ^ n * ∑ c : Composition n, evalPath A a c.blocks

/-- The weight associated with a node is the square of the chosen split factor. -/
def Split : Prop := ∀ j, r j ^ 2 = z ^ (j + 1) * residue (j + 1)

/-- The incoming edge to an internal node, including half its weight. -/
def incoming (j : ℕ) : ℂ := A 0 (j + 1) * r j

/-- The edge back to the external label, including half the node weight. -/
def outgoing (j : ℕ) : ℂ := r j * A (j + 1) 0

/-- The signed interaction `T` of the manuscript. Its Neumann factor is `-i T`. -/
def interaction (j k : ℕ) : ℂ := -(r j * A (j + 1) (k + 1) * r k)

/-- Amplitude at node `j+1` with total weight `n`, including that node. -/
def amplitude (n j : ℕ) : ℂ :=
  if j < n then r j * tail A z (j + 1) (n - (j + 1)) else 0

@[simp] theorem tail_zero (a : ℕ) : tail A z a 0 = A a 0 := by
  unfold tail
  rw [sum_composition_zero (evalPath A a)]
  simp [evalPath]

theorem amplitude_vanish {n j : ℕ} (h : n ≤ j) : amplitude A z r n j = 0 :=
  ite_eq_right (not_lt.mpr h)

@[simp] theorem amplitude_start (j : ℕ) :
    amplitude A z r (j + 1) j = outgoing A r j := by
  simp [amplitude, outgoing]

theorem tail_eq_sum (h : Split z r) (a : ℕ) {n : ℕ} (hn : 0 < n) :
    tail A z a n =
      Complex.I * ∑ j ∈ range n, A a (j + 1) * r j * amplitude A z r n j := by
  unfold tail
  rw [sum_composition hn (evalPath A a), mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjn := mem_range.mp hj
  simp only [evalPath, ← mul_sum, amplitude, ite_eq_left hjn, tail]
  calc
    _ = Complex.I * A a (j + 1) * (z ^ (j + 1) * residue (j + 1)) *
          (z ^ (n - (j + 1)) *
            ∑ c : Composition (n - (j + 1)), evalPath A (j + 1) c.blocks) := by
        have hz : z ^ n = z ^ (j + 1) * z ^ (n - (j + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le hjn]
        rw [hz]
        ring
    _ = _ := by rw [← h j]; ring

/-- Delay by the label consumes exactly the first node's positive weight. -/
theorem amplitude_step (h : Split z r) (j : ℕ) {m : ℕ} (hm : 0 < m) :
    amplitude A z r (j + 1 + m) j =
      -Complex.I * ∑ k ∈ range m, interaction A r j k * amplitude A z r m k := by
  rw [amplitude, ite_eq_left (by omega), Nat.add_sub_cancel_left, tail_eq_sum A z r h _ hm]
  rw [← mul_assoc, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold interaction
  ring

theorem weighted_evalSector_zero : z ^ 0 * evalSector A 0 = 2 * A 0 0 := by
  unfold evalSector
  rw [sum_composition_zero (evalPath A 0)]
  simp [evalPath]

theorem weighted_evalSector_pos (h : Split z r) {n : ℕ} (hn : 0 < n) :
    z ^ n * evalSector A n =
      2 * Complex.I * ∑ j ∈ range n, incoming A r j * amplitude A z r n j := by
  rw [mul_assoc, show z ^ n * evalSector A n = 2 * tail A z 0 n by
    unfold evalSector tail
    ring, tail_eq_sum A z r h 0 hn]
  rfl

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
