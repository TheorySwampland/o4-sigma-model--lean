module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gevrey-1 remainders for bounded bilinear maps

A triangular truncation uses a different order in the second argument
for each coefficient of the first. This avoids estimates for high-degree
tails of the product of two polynomials. The statement also applies to
evaluation of a bounded operator on a vector, and to bilinear pairings.
-/

@[expose] public section
namespace O4.Gevrey

open Finset
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Degree strictly below `n`. -/
def trunc (c : ℕ → E) (n : ℕ) (z : ℂ) : E := ∑ i ∈ range n, z ^ i • c i

/-- Formal Cauchy product with multiplication replaced by a bounded bilinear map. -/
def conv (L : E →L[ℂ] F →L[ℂ] G) (c : ℕ → E) (d : ℕ → F) (n : ℕ) : G :=
  ∑ i ∈ range (n + 1), L (c i) (d (n - i))

theorem trunc_conv (L : E →L[ℂ] F →L[ℂ] G) (c : ℕ → E) (d : ℕ → F)
    (n : ℕ) (z : ℂ) :
    trunc (conv L c d) n z = ∑ i ∈ range n, z ^ i • L (c i) (trunc d (n - i) z) := by
  let b := fun i j : ℕ => z ^ (i + j) • L (c i) (d j)
  refine Eq.trans ?_ ((sum_range_diag_flip n b).trans ?_)
  · apply sum_congr rfl
    intro m hm
    unfold conv
    rw [smul_sum]
    apply sum_congr rfl
    intro i hi
    have him : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [b, Nat.add_sub_of_le him]
  · apply sum_congr rfl
    intro i hi
    simp only [trunc, map_sum, map_smul, smul_sum, smul_smul, b, pow_add]

theorem remainder_conv (L : E →L[ℂ] F →L[ℂ] G) (x : E) (y : F)
    (c : ℕ → E) (d : ℕ → F) (n : ℕ) (z : ℂ) :
    L x y - trunc (conv L c d) n z =
      L (x - trunc c n z) y +
        ∑ i ∈ range n, z ^ i • L (c i) (y - trunc d (n - i) z) := by
  rw [trunc_conv, map_sub, sub_apply]
  have h : L (trunc c n z) y = ∑ i ∈ range n, z ^ i • L (c i) y := by
    simp only [trunc, map_sum, map_smul, sum_apply, smul_apply]
  simp only [h, map_sub, smul_sub, sum_sub_distrib]
  abel

/-- Order-`n` scale occurring in the remainder bound. -/
def scale (C M : ℝ) (n : ℕ) (z : ℂ) : ℝ := C * M ^ n * n.factorial * ‖z‖ ^ n

lemma scale_nonneg {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (n : ℕ) (z : ℂ) :
    0 ≤ scale C M n z := by unfold scale; positivity

theorem scale_mono {C C' M M' : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (h₁ : C ≤ C') (h₂ : M ≤ M') (n : ℕ) (z : ℂ) :
    scale C M n z ≤ scale C' M' n z := by
  have := hC.trans h₁
  unfold scale
  gcongr

lemma factorial_product_le {i n : ℕ} (hi : i ≤ n) :
    (i.factorial : ℝ) * (n - i).factorial ≤ n.factorial := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial hi)

theorem term_le (L : E →L[ℂ] F →L[ℂ] G) {A B M : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hM : 0 ≤ M) {n i : ℕ} (hi : i ≤ n) (z : ℂ)
    {x : E} {y : F} (hx : ‖x‖ ≤ A * M ^ i * i.factorial)
    (hy : ‖y‖ ≤ scale B M (n - i) z) :
    ‖z ^ i • L x y‖ ≤ scale (‖L‖ * A * B) M n z := by
  rw [norm_smul, norm_pow]
  calc
    _ ≤ ‖z‖ ^ i * (‖L‖ * (A * M ^ i * i.factorial) * scale B M (n - i) z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (L.le_opNorm₂ x y).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hx (norm_nonneg L)) hy (norm_nonneg _) (by positivity))
    _ = ‖L‖ * A * B * M ^ (i + (n-i)) *
        ((i.factorial : ℝ) * (n-i).factorial) * ‖z‖ ^ (i + (n-i)) := by
      unfold scale
      rw [pow_add, pow_add]
      ring
    _ ≤ _ := by
      rw [Nat.add_sub_of_le hi]
      unfold scale
      gcongr
      exact factorial_product_le hi

theorem linear_le_pow (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Quantitative product bound, uniform in the variable and the truncation order. -/
theorem bound_conv (L : E →L[ℂ] F →L[ℂ] G) {A B M : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hM : 0 ≤ M) {x : E} {y : F} {c : ℕ → E} {d : ℕ → F} {z : ℂ}
    (hc : ∀ i, ‖c i‖ ≤ A * M ^ i * i.factorial)
    (hx : ∀ n, ‖x - trunc c n z‖ ≤ scale A M n z)
    (hy : ∀ n, ‖y - trunc d n z‖ ≤ scale B M n z) (n : ℕ) :
    ‖L x y - trunc (conv L c d) n z‖ ≤ scale (‖L‖ * A * B) (2 * M) n z := by
  let D := ‖L‖ * A * B
  have hD : 0 ≤ D := by unfold D; positivity
  have hy0 : ‖y‖ ≤ B := by simpa [trunc, scale] using hy 0
  have h₁ : ‖L (x - trunc c n z) y‖ ≤ scale D M n z := by
    refine (L.le_opNorm₂ _ _).trans ?_
    calc
      _ ≤ ‖L‖ * scale A M n z * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hx n) (norm_nonneg L)) hy0
          (norm_nonneg _) (mul_nonneg (norm_nonneg L) (scale_nonneg hA hM n z))
      _ = _ := by unfold D scale; ring
  have h₂ : ‖∑ i ∈ range n, z ^ i • L (c i) (y - trunc d (n - i) z)‖ ≤
      (n : ℝ) * scale D M n z := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, scale D M n z :=
        sum_le_sum fun i hi ↦ term_le L hA hB hM (mem_range.mp hi).le z (hc i) (hy _)
      _ = _ := by simp
  rw [remainder_conv]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  calc
    _ = ((n : ℝ) + 1) * scale D M n z := by ring
    _ ≤ (2 : ℝ) ^ n * scale D M n z :=
      mul_le_mul_of_nonneg_right (linear_le_pow n) (scale_nonneg hD hM n z)
    _ = _ := by unfold D scale; rw [mul_pow]; ring

end
end O4.Gevrey
