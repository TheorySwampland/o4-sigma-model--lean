module

public import ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Definition
public import PaperLib.Analysis.Asymptotics.GevreyBorel.Series
public import O4.Gevrey.Bound
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The derivative Borel germ of a Gevrey-1 formal series

The branch required later is normalized by `coeff (k+1) / k!`.
This module handles the disc at the origin only.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction
open Asymptotics Set
open scoped NNReal ENNReal
noncomputable section

def HasFactorialBound (F : PowerSeries ℂ) : Prop :=
  IsGevreySeries 1 (fun n ↦ PowerSeries.coeff n F)

theorem factorialBound_iff {F : PowerSeries ℂ} : HasFactorialBound F ↔
    ∃ C > (0 : ℝ), ∃ A > (0 : ℝ),
      ∀ n, ‖PowerSeries.coeff n F‖ ≤ C * A ^ n * n.factorial := by
  simp only [HasFactorialBound, isGevreySeries_iff, Real.rpow_one]

theorem HasFactorialBound.const (c : ℂ) : HasFactorialBound (PowerSeries.C c) := by
  refine factorialBound_iff.mpr ⟨‖c‖ + 1, by positivity, 1, one_pos, fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n), norm_zero]
    positivity

theorem HasFactorialBound.add {F G : PowerSeries ℂ} (h : HasFactorialBound F)
    (k : HasFactorialBound G) : HasFactorialBound (F + G) := by
  unfold HasFactorialBound at *
  simpa only [Pi.add_def, map_add] using h.add k

theorem HasFactorialBound.mul {F G : PowerSeries ℂ} (h : HasFactorialBound F)
    (k : HasFactorialBound G) : HasFactorialBound (F * G) := by
  unfold HasFactorialBound at *
  simpa only [PowerSeries.coeff_mul] using IsGevreySeries.cauchy_mul zero_le_one h k

theorem HasFactorialBound.sum {ι : Type*} (S : Finset ι) {P : ι → PowerSeries ℂ}
    (h : ∀ i, HasFactorialBound (P i)) : HasFactorialBound (∑ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasFactorialBound.const 0
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

/-- The formal multilinear series for the derivative Borel transform. -/
def borelJet (F : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ
    (fun n ↦ PowerSeries.coeff (n+1) F / (n.factorial : ℂ))

theorem borelJet_apply (F : PowerSeries ℂ) (n : ℕ) (z : ℂ) :
    borelJet F n (fun _ ↦ z) = PowerSeries.coeff (n+1) F * z^n / n.factorial := by
  rw [borelJet, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  ring

theorem borelJet_bound {F : PowerSeries ℂ} {C A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hb : ∀ n, ‖PowerSeries.coeff n F‖ ≤ C * A ^ n * n.factorial) (k : ℕ) :
    ‖borelJet F k‖ ≤ C * A * (2*A) ^ k := by
  rw [borelJet, FormalMultilinearSeries.ofScalars_norm, norm_div, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  refine (hb (k+1)).trans ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, mul_pow]
  calc
    _ ≤ C * (A ^ k * A) * (2 ^ k * (k.factorial : ℝ)) := by
      have := O4.Gevrey.linear_le_pow k
      gcongr
    _ = _ := by ring

theorem borelJet_radius {F : PowerSeries ℂ} {C A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hb : ∀ n, ‖PowerSeries.coeff n F‖ ≤ C * A ^ n * n.factorial) :
    ENNReal.ofReal (2 * A)⁻¹ ≤ (borelJet F).radius := by
  let r : ℝ≥0 := ⟨(2*A)⁻¹, by positivity⟩
  have he : ENNReal.ofReal (2 * A)⁻¹ = (r : ℝ≥0∞) :=
    show ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal
  rw [he]
  refine (borelJet F).le_radius_of_bound (C * A) fun n ↦ ?_
  refine (mul_le_mul_of_nonneg_right (borelJet_bound hC hA hb n)
    (pow_nonneg r.property _)).trans ?_
  change C * A * (2 * A) ^ n * ((2*A)⁻¹) ^ n ≤ C * A
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, mul_one]

/-- A positive disc with the precise, shifted `HasSum` in the Atlas statement. -/
theorem HasFactorialBound.germ {F : PowerSeries ℂ} (h : HasFactorialBound F) :
    ∃ r > (0 : ℝ), ∀ z : ℂ, ‖z‖ < r →
      AnalyticAt ℂ (borelJet F).sum z ∧
      HasSum (fun k : ℕ ↦ PowerSeries.coeff (k+1) F * z ^ k / k.factorial) ((borelJet F).sum z) := by
  obtain ⟨C,hC,A,hA,hb⟩ := factorialBound_iff.mp h
  refine ⟨(2*A)⁻¹, by positivity, fun z hz ↦ ?_⟩
  have hm : z ∈ Metric.eball (0 : ℂ) (borelJet F).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (2*A)⁻¹)).mpr hz |>.trans_le
      (borelJet_radius hC hA hb)
  exact ⟨(borelJet F).analyticOnNhd _ hm,
    ((borelJet F).hasSum hm).congr_fun fun n ↦ (borelJet_apply F n z).symm⟩

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
