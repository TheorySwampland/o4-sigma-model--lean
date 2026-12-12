module

public import O4.Sector.Recurrence
public import O4.Sector.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Absolute sector summation and a discrete resolvent

This is the regrouping step for a free array of evaluated edges. The only
estimates are an unweighted strict contraction, finite exponential bounds
on the interaction and return edge, and boundedness of the incoming edge.
The latter two edges need not be equal. Their pairing is bilinear.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

noncomputable section

variable {A : ℕ → ℕ → ℂ} {z : ℂ} {r y : ℕ → ℂ} {R P Q q U : ℝ}

theorem response (A : ℕ → ℕ → ℂ) (hs : Split z r) :
    IsResponse (interaction A r) (outgoing A r) (amplitude A z r) where
  vanish := fun h => amplitude_vanish A z r h
  start := amplitude_start A z r
  step := fun j _ hm => amplitude_step A z r hs j hm

/-- Exponential decay in sector order with simultaneous control of all internal labels. -/
theorem joint_of_transfer (hs : Split z r)
    (ht : TransferBound (interaction A r) 1 q) (hq : q < 1)
    (hR : 1 < R) (htR : TransferBound (interaction A r) R Q)
    (hp : EndpointBound (outgoing A r) R P) :
    Joint (amplitude A z r) := by
  obtain ⟨S, ⟨hS, hSR⟩, c, hc, htS⟩ := ht.exists_margin hq htR hR
  exact (response A hs).summable_norm (hp.mono (zero_le_one.trans hS.le) hSR) htS hc hS

/-- The full weighted sector sequence equals a source plus a bilinear readout. -/
theorem readout_formula (A : ℕ → ℕ → ℂ) (hs : Split z r) (n : ℕ) :
    z ^ n * evalSector A n =
      (if n = 0 then 2 * A 0 0 else 0) +
      2 * Complex.I * readout (incoming A r) (amplitude A z r) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [weighted_evalSector_zero]
    simp [readout]
  · rw [ite_eq_right hn.ne', zero_add]
    exact weighted_evalSector_pos A z r hs hn

theorem hasSum_of_joint (hs : Split z r) (hx : Joint (amplitude A z r))
    (hu : ∀ j, ‖incoming A r j‖ ≤ U) :
    HasSum (fun n => z ^ n * evalSector A n)
      (2 * A 0 0 + 2 * Complex.I * ∑' j, incoming A r j * total (amplitude A z r) j) := by
  refine ((source_hasSum (2 * A 0 0)).add
    (((response A hs).readout_hasSum hx hu).mul_left (2 * Complex.I))).congr_fun ?_
  exact readout_formula A hs

/-- Existence of the summed discrete solution is part of the conclusion. -/
theorem sum_of_transfer (hs : Split z r)
    (ht : TransferBound (interaction A r) 1 q) (hq : q < 1)
    (hR : 1 < R) (htR : TransferBound (interaction A r) R Q)
    (hp : EndpointBound (outgoing A r) R P) (hu : ∀ j, ‖incoming A r j‖ ≤ U) :
    Summable (fun n => ‖z ^ n * evalSector A n‖) ∧
    ∃ y : ℕ → ℂ, Summable (fun j => ‖y j‖) ∧
      IsSolution (interaction A r) (outgoing A r) y ∧
      Summable (fun j => incoming A r j * y j) ∧
      (∑' n, z ^ n * evalSector A n) =
        2 * A 0 0 + 2 * Complex.I * ∑' j, incoming A r j * y j := by
  have hx := joint_of_transfer hs ht hq hR htR hp
  have hsum := hasSum_of_joint hs hx hu
  exact ⟨hsum.summable.norm, total (amplitude A z r), hx.norm_total,
    (response A hs).solution hx ht, hx.product_total hu, hsum.tsum_eq⟩

/-- The same sum evaluated using *any* independently obtained square-summable
solution of the discrete equation. -/
theorem sum_of_solution (hs : Split z r)
    (ht : TransferBound (interaction A r) 1 q) (hq : q < 1)
    (hR : 1 < R) (htR : TransferBound (interaction A r) R Q)
    (hp : EndpointBound (outgoing A r) R P) (hu : ∀ j, ‖incoming A r j‖ ≤ U)
    (hy : IsSolution (interaction A r) (outgoing A r) y)
    (hy₂ : Summable (fun j => ‖y j‖ ^ 2)) :
    Summable (fun n => ‖z ^ n * evalSector A n‖) ∧
    Summable (fun j => incoming A r j * y j) ∧
    (∑' n, z ^ n * evalSector A n) =
      2 * A 0 0 + 2 * Complex.I * ∑' j, incoming A r j * y j := by
  obtain ⟨hsum, w, hw, hwsol, hwprod, heq⟩ := sum_of_transfer hs ht hq hR htR hp hu
  have hw' : w = y := hwsol.unique hy (norm_sq_summable hw) hy₂ ht hq
  subst w
  exact ⟨hsum, hwprod, heq⟩

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
