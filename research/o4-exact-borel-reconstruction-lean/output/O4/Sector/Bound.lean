module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite sections and an exponential margin

The bounds are uniform over finite rectangular sections. The weights only act on
output coordinates. In particular, they do not need to define bounded diagonal
operators on the full Hilbert space.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open Finset
noncomputable section

/-- A bound on the squared norm of a weighted endpoint. -/
def EndpointBound (p : ℕ → ℂ) (R P : ℝ) : Prop :=
  ∀ N, ∑ j ∈ range N, (R ^ (j + 1)) ^ 2 * ‖p j‖ ^ 2 ≤ P

/-- A bound on the squared operator norm, tested on finite sequences. -/
def TransferBound (T : ℕ → ℕ → ℂ) (R q : ℝ) : Prop :=
  ∀ N m (v : ℕ → ℂ),
    ∑ j ∈ range N, (R ^ (j + 1)) ^ 2 * ‖∑ k ∈ range m, T j k * v k‖ ^ 2 ≤
      q * ∑ k ∈ range m, ‖v k‖ ^ 2

variable {p : ℕ → ℂ} {T : ℕ → ℕ → ℂ} {R S P Q q : ℝ}

lemma EndpointBound.nonneg (h : EndpointBound p R P) : 0 ≤ P := by
  simpa using h 0

lemma TransferBound.nonneg (h : TransferBound T R q) : 0 ≤ q := by
  simpa using h 0 1 (fun _ => 1)

theorem EndpointBound.mono (h : EndpointBound p R P) (hS : 0 ≤ S) (hSR : S ≤ R) :
    EndpointBound p S P := by
  intro N
  refine (sum_le_sum fun j _ => ?_).trans (h N)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg hS _) (pow_le_pow_left₀ hS hSR _) _) (sq_nonneg _)

theorem TransferBound.mono (h : TransferBound T R q) (hS : 0 ≤ S) (hSR : S ≤ R) :
    TransferBound T S q := by
  intro N m v
  refine (sum_le_sum fun j _ => ?_).trans (h N m v)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg hS _) (pow_le_pow_left₀ hS hSR _) _) (sq_nonneg _)

lemma EndpointBound.entry_sq (h : EndpointBound p 1 P) (j : ℕ) : ‖p j‖ ^ 2 ≤ P := by
  have hj : ∑ i ∈ range (j + 1), ‖p i‖ ^ 2 ≤ P := by simpa using h (j + 1)
  exact (single_le_sum (f := fun i => ‖p i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (self_mem_range_succ j)).trans hj

lemma TransferBound.entry_sq (h : TransferBound T 1 q) (j k : ℕ) : ‖T j k‖ ^ 2 ≤ q := by
  have hj : ∑ i ∈ range (j + 1), ‖T i k‖ ^ 2 ≤ q := by
    simpa [mul_ite, apply_ite norm, ite_pow] using
      h (j + 1) (k + 1) (fun i => if i = k then 1 else 0)
  exact (single_le_sum (f := fun i => ‖T i k‖ ^ 2) (fun _ _ => sq_nonneg _)
    (self_mem_range_succ j)).trans hj

/-- A weighted Hilbert–Schmidt bound suffices for a weighted operator bound. -/
theorem TransferBound.of_sq_sum
    (h : ∀ N m, ∑ j ∈ range N, (R ^ (j + 1)) ^ 2 * (∑ k ∈ range m, ‖T j k‖ ^ 2) ≤ Q) :
    TransferBound T R Q := by
  intro N m v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h N m)
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hnorm : ‖∑ k ∈ range m, T j k * v k‖ ≤ ∑ k ∈ range m, ‖T j k‖ * ‖v k‖ := by
    simpa only [norm_mul] using norm_sum_le (range m) (fun k => T j k * v k)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (sum_mul_sq_le_sq_mul_sq _ (fun k => ‖T j k‖) (fun k => ‖v k‖))

/-- Interpolating the row weights preserves the same convex combination of squared bounds. -/
theorem TransferBound.interpolate (h₀ : TransferBound T 1 q) (h₁ : TransferBound T R Q)
    (hR : 0 ≤ R) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    TransferBound T ((1 - t) * 1 + t * R) ((1 - t) * q + t * Q) := by
  intro N m v
  have ha := sub_nonneg.mpr ht1
  have h := add_le_add (mul_le_mul_of_nonneg_left (h₀ N m v) ha)
    (mul_le_mul_of_nonneg_left (h₁ N m v) ht)
  rw [add_mul, mul_assoc, mul_assoc t Q]
  refine le_trans ?_ h
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc (1 - t), ← mul_assoc t, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simp only [← pow_mul]
  exact (convexOn_pow ((j + 1) * 2)).2 (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one)
    (show R ∈ Set.Ici 0 from hR) ha ht (by ring)

/-- A strict contraction and any finite exponential bound give a strict contraction
at a radius strictly greater than one. No uniform margin in the rapidity is needed. -/
theorem TransferBound.exists_margin (h₀ : TransferBound T 1 q) (hq : q < 1)
    (h₁ : TransferBound T R Q) (hR : 1 < R) :
    ∃ S ∈ Set.Ioc (1 : ℝ) R, ∃ c < (1 : ℝ), TransferBound T S c := by
  have hd : 0 < |Q - q| + 1 := by positivity
  obtain ⟨t, ht, ht'⟩ := exists_between
    (lt_min zero_lt_one (div_pos (sub_pos.mpr hq) hd))
  obtain ⟨ht1, htd⟩ := lt_min_iff.mp ht'
  have htm := (lt_div_iff₀ hd).mp htd
  refine ⟨(1 - t) * 1 + t * R, ⟨?_, ?_⟩, (1 - t) * q + t * Q, ?_,
    h₀.interpolate h₁ (zero_le_one.trans hR.le) ht.le ht1.le⟩
  · nlinarith [mul_pos ht (sub_pos.mpr hR)]
  · nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hR)]
  · have hcmp := mul_le_mul_of_nonneg_left (le_abs_self (Q - q)) ht.le
    linarith

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
