module

public import O4.Borel.Germ
public import O4.Gamma.Remainder
public import O4.Carleman.Basis
public import O4.Carleman.Entry
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-orders Gevrey control before choosing a contour

Only the fixed real coefficient equations are used. The growth constants
for positive degrees are uniform over both labels. The finite path algebra
then gives a positive Borel radius for each entire sector separately.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction
open Finset
noncomputable section

namespace Carleman

/-- The coefficient operator bound is independent of the rapidity label. -/
theorem norm_coefficient_geometric {C : ℝ}
    (hc : ∀ n : ℕ, |kernelCoeff n| ≤ C * 2 ^ n) (n : ℕ) :
    ‖coefficient n‖ ≤ C * 4 ^ n * n.factorial := by
  refine (norm_coefficient n).trans ((mul_le_mul_of_nonneg_right (hc n)
    (by positivity : (0 : ℝ) ≤ 2 ^ n * n.factorial)).trans ?_)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  exact le_of_eq (by ring)

/-- The inverse of the same positive operator acts at every order. -/
theorem basis_bound {C : ℝ} (hC : 0 < C)
    (hc : ∀ n : ℕ, |kernelCoeff n| ≤ C * 2 ^ n) (a m : ℕ) :
    ‖basis a m‖ ≤ (C * 4 + 4) ^ m * m.factorial := by
  let D := C * 4 + 4
  have hD : 0 < D := by unfold D; positivity
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have ht (j : ℕ) (hj : j ∈ range m) :
        ‖coefficient (j + 1) (basis a (m - (j + 1)))‖ ≤
          (4 ^ j * D ^ (m - 1 - j)) * (C * 4 * m.factorial) := by
      have hjm := mem_range.mp hj
      have hfact := O4.Gevrey.factorial_product_le (show j + 1 ≤ m from hjm)
      refine ((coefficient (j+1)).le_opNorm _).trans ?_
      calc
        _ ≤ (C * 4 ^ (j + 1) * (j+1).factorial) *
            (D ^ (m - (j+1)) * (m - (j+1)).factorial) :=
          mul_le_mul (norm_coefficient_geometric hc _) (ih _ (by omega))
            (norm_nonneg _) (by positivity)
        _ = (4 ^ j * D ^ (m - 1 - j)) *
            (C * 4 * (((j+1).factorial : ℝ) * (m - (j+1)).factorial)) := by
          rw [show m - 1 - j = m - (j+1) by omega, pow_succ]
          ring
        _ ≤ _ := by gcongr
    have hg : (∑ j ∈ range m, 4 ^ j * D ^ (m - 1 - j)) * (C * 4) + 4 ^ m = D ^ m := by
      rw [geom_sum₂_comm]
      exact geom_sum₂_mul_add (C*4) 4 m
    refine (leading_norm_ge _).trans ?_
    rw [basis_recurrence]
    refine (norm_sub_le _ _).trans ?_
    have hs : ‖source a m‖ ≤ 4 ^ m * (m.factorial : ℝ) :=
      (source_bound a m).trans (by gcongr; norm_num)
    refine (add_le_add hs ((norm_sum_le _ _).trans (sum_le_sum ht))).trans ?_
    rw [← sum_mul]
    apply le_of_eq
    calc
      _ = ((∑ j ∈ range m, 4 ^ j * D ^ (m - 1 - j)) * (C * 4) + 4 ^ m) * m.factorial := by ring
      _ = _ := by rw [hg]

theorem output_bound {C : ℝ} (hC : 0 < C)
    (hc : ∀ n : ℕ, |kernelCoeff n| ≤ C * 2 ^ n) (b n : ℕ) :
    ‖outputCoefficient b n‖ ≤ (C / Real.pi) * 8 ^ n * n.factorial := by
  refine (outputCoefficient_bound b n).trans ?_
  have hsum : ∑ j ∈ range (n+1), |kernelCoeff j| / Real.pi ≤
      (2 : ℝ) ^ n * (C * 2 ^ n / Real.pi) := by
    calc
      _ ≤ ∑ _j ∈ range (n+1), C * 2 ^ n / Real.pi := by
        apply sum_le_sum
        intro j hj
        exact div_le_div_of_nonneg_right ((hc j).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hj))) hC.le))
            Real.pi_pos.le
      _ = ((n : ℝ) + 1) * (C * 2 ^ n / Real.pi) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (O4.Gevrey.linear_le_pow _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ 2 ^ n * n.factorial)).trans ?_
  rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
  exact le_of_eq (by ring)

/-- One factorial bound for the coefficients of every regular edge above degree zero. -/
theorem basisEntry_bound_succ {C : ℝ} (hC : 0 < C)
    (hc : ∀ n : ℕ, |kernelCoeff n| ≤ C * 2 ^ n) (a b m : ℕ) :
    ‖PowerSeries.coeff (m+1) (basisEntry basis a b)‖ ≤
      ‖(pairing : H →L[ℝ] H →L[ℝ] ℝ)‖ * (C / Real.pi) *
        (max 8 (C * 4 + 4)) ^ m * (m+1).factorial := by
  let L : H →L[ℝ] H →L[ℝ] ℝ := pairing
  let M := max 8 (C * 4 + 4)
  have hM : 0 < M := lt_max_of_lt_left (by norm_num)
  rw [basisEntry_succ, Complex.norm_real]
  calc
    _ ≤ ∑ _i ∈ range (m+1), ‖L‖ * (C / Real.pi) * M ^ m * m.factorial := by
      apply norm_sum_le_of_le
      intro i hi
      have him := Nat.le_of_lt_succ (mem_range.mp hi)
      refine (L.le_opNorm₂ _ _).trans ?_
      have ho := (output_bound hC hc b i).trans
        (show (C / Real.pi) * 8 ^ i * i.factorial ≤ (C / Real.pi) * M ^ i * i.factorial from by
          have : (8 : ℝ) ≤ M := le_max_left _ _
          gcongr)
      have hp := (basis_bound hC hc a (m-i)).trans
        (show (C * 4 + 4) ^ (m-i) * (m-i).factorial ≤ M ^ (m-i) * (m-i).factorial from by
          have : C * 4 + 4 ≤ M := le_max_right _ _
          gcongr)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left ho (norm_nonneg L)) hp
        (norm_nonneg _) (by positivity)).trans ?_
      calc
        _ = ‖L‖ * (C / Real.pi) * M ^ (i + (m - i)) *
            ((i.factorial : ℝ) * (m - i).factorial) := by rw [pow_add]; ring
        _ ≤ _ := by
          rw [Nat.add_sub_of_le him]
          gcongr
          exact O4.Gevrey.factorial_product_le him
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
      unfold L M
      ring

end Carleman

open Carleman

theorem factorialBound_basisEntry (a b : ℕ) : HasFactorialBound (basisEntry basis a b) := by
  obtain ⟨C,hC,hc⟩ := kernelCoeff_geometric
  let A := ‖(pairing : H →L[ℝ] H →L[ℝ] ℝ)‖ * (C / Real.pi)
  let B := ‖PowerSeries.coeff 0 (basisEntry basis a b)‖
  let D := max 8 (C * 4 + 4)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := norm_nonneg _
  have hD : 1 ≤ D := le_trans (by norm_num : (1 : ℝ) ≤ 8) (le_max_left _ _)
  refine factorialBound_iff.mpr ⟨A + B + 1, by positivity, D, zero_lt_one.trans_le hD, ?_⟩
  intro n
  cases n with
  | zero =>
    change B ≤ _
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    linarith
  | succ n =>
    refine (basisEntry_bound_succ hC hc a b n).trans ?_
    change A * D ^ n * (n+1).factorial ≤ (A+B+1) * D ^ (n+1) * (n+1).factorial
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
      (pow_le_pow_right₀ hD (Nat.le_succ n)) (by positivity) (by positivity)) (by positivity)

theorem factorialBound_pathProduct (a : ℕ) (ls : List ℕ) :
    HasFactorialBound (pathProduct basis a ls) := by
  induction ls generalizing a with
  | nil => exact factorialBound_basisEntry a 0
  | cons l ls ih =>
    exact ((factorialBound_basisEntry a l).mul
      (HasFactorialBound.const (Complex.I * residue l))).mul (ih l)

theorem factorialBound_sector (n : ℕ) : HasFactorialBound (sector basis n) := by
  have h₂ : HasFactorialBound (2 : PowerSeries ℂ) := by simpa only [map_ofNat] using HasFactorialBound.const 2
  exact h₂.mul (HasFactorialBound.sum (P := fun c : Composition n ↦ pathProduct basis 0 c.blocks)
    Finset.univ fun c ↦ factorialBound_pathProduct 0 c.blocks)

/-- The entire convergent-germ part of the Atlas quantifiers, before continuation. -/
theorem sector_borel_germ (n : ℕ) :
    ∃ r > (0 : ℝ), ∀ z : ℂ, ‖z‖ < r →
      AnalyticAt ℂ (borelJet (sector basis n)).sum z ∧
      HasSum (fun k : ℕ ↦ PowerSeries.coeff (k+1) (sector basis n) * z ^ k / k.factorial)
        ((borelJet (sector basis n)).sum z) :=
  (factorialBound_sector n).germ

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
