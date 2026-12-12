module

public import O4.Gevrey.Bound
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gevrey bounds for an operator equation

The coefficient estimate uses the leading inverse only. The remainder
estimate uses the genuine inverse only on the chosen domain. Both are
one-sided lower bounds, so they also apply to a left inverse.
-/

@[expose] public section
namespace O4.Gevrey
open Finset
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Coefficient equations in output-first order. The last summand is `a 0 (c n)`. -/
def Solves (a : ℕ → E →L[ℂ] F) (b : ℕ → F) (c : ℕ → E) : Prop :=
  ∀ n, ∑ i ∈ range (n+1), a (n-i) (c i) = b n

variable {a : ℕ → E →L[ℂ] F} {b : ℕ → F} {c : ℕ → E}

theorem Solves.leading (he : Solves a b c) (n : ℕ) :
    a 0 (c n) = b n - ∑ i ∈ range n, a (n-i) (c i) := by
  have h := he n
  rw [sum_range_succ, Nat.sub_self] at h
  exact eq_sub_of_add_eq' h

theorem Solves.unique (he : Solves a b c) {d : ℕ → E} (hd : Solves a b d)
    (h0 : Function.Injective (a 0)) : c = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply h0
    rw [he.leading, hd.leading]
    exact congrArg (b n - ·) (sum_congr rfl fun i hi ↦ by rw [ih i (mem_range.mp hi)])

theorem Solves.conv_eq (he : Solves a b c) :
    conv (ContinuousLinearMap.apply ℂ F) c a = b := funext he

/-- An explicit growth constant, without a loss of factorial order. -/
theorem Solves.coeff_bound (he : Solves a b c) {A B K M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hlead : ∀ x, ‖x‖ ≤ K * ‖a 0 x‖)
    (ha : ∀ n, ‖a n‖ ≤ A * M ^ n * n.factorial)
    (hb : ∀ n, ‖b n‖ ≤ B * M ^ n * n.factorial) (n : ℕ) :
    ‖c n‖ ≤ K * B * (K * A * M + M) ^ n * n.factorial := by
  let R := K * A * M + M
  have hR : 0 ≤ R := by unfold R; positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ht (i : ℕ) (hi : i ∈ range n) : ‖a (n - i) (c i)‖ ≤
        (R ^ i * M ^ (n - 1 - i)) * (A * M * (K * B) * n.factorial) := by
      have hil := mem_range.mp hi
      have hfact := factorial_product_le hil.le
      refine ((a (n-i)).le_opNorm (c i)).trans ?_
      calc
        _ ≤ (A * M ^ (n-i) * (n-i).factorial) * (K * B * R ^ i * i.factorial) :=
          mul_le_mul (ha _) (ih i hil) (norm_nonneg _) (by positivity)
        _ = (R ^ i * M ^ (n - 1 - i)) *
            (A * M * (K * B) * ((i.factorial : ℝ) * (n-i).factorial)) := by
          rw [show M ^ (n-i) = M ^ (n-1-i) * M from by rw [← pow_succ]; congr 1; omega]
          ring
        _ ≤ _ := by gcongr
    refine (hlead (c n)).trans ?_
    rw [he.leading]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hb _) ((norm_sum_le _ _).trans (sum_le_sum ht)))) hK).trans ?_
    apply le_of_eq
    rw [← sum_mul]
    have hsum : (∑ i ∈ range n, R ^ i * M ^ (n - 1 - i)) * (K * A * M) + M ^ n =
        R ^ n := geom_sum₂_mul_add (K * A * M) M n
    calc
      _ = K * B * ((∑ i ∈ range n, R ^ i * M ^ (n - 1 - i)) * (K * A * M) + M ^ n) *
          n.factorial := by ring
      _ = K * B * R ^ n * n.factorial := by rw [hsum]
      _ = _ := rfl

theorem Solves.residual (he : Solves a b c) (A : E →L[ℂ] F) (x : E) (n : ℕ) (z : ℂ) :
    A (x - trunc c n z) = (A x - trunc b n z) -
      ∑ i ∈ range n, z ^ i • (A - trunc a (n - i) z) (c i) := by
  have h := remainder_conv (ContinuousLinearMap.apply ℂ F) x A c a n z
  rw [he.conv_eq] at h
  exact eq_sub_of_add_eq h.symm

theorem Solves.remainder_bound (he : Solves a b c) {A B D K M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {T : E →L[ℂ] F} {x : E} {z : ℂ}
    (hinv : ∀ y, ‖y‖ ≤ K * ‖T y‖)
    (ha : ∀ n, ‖T - trunc a n z‖ ≤ scale A M n z)
    (hb : ∀ n, ‖T x - trunc b n z‖ ≤ scale B M n z)
    (hc : ∀ n, ‖c n‖ ≤ D * M ^ n * n.factorial) (n : ℕ) :
    ‖x - trunc c n z‖ ≤ scale (K * (B + D * A)) (2 * M) n z := by
  have hbase : 0 ≤ B + D * A := by positivity
  have hsum : ‖∑ i ∈ range n, z ^ i • (T - trunc a (n-i) z) (c i)‖ ≤
      (n : ℝ) * scale (B + D * A) M n z := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, scale (B + D * A) M n z := by
        apply sum_le_sum
        intro i hi
        have hil := (mem_range.mp hi).le
        rw [norm_smul, norm_pow]
        calc
          _ ≤ ‖z‖ ^ i * (scale A M (n-i) z * (D * M ^ i * i.factorial)) :=
            mul_le_mul_of_nonneg_left (((T - trunc a (n-i) z).le_opNorm _).trans
              (mul_le_mul (ha _) (hc _) (norm_nonneg _) (scale_nonneg hA hM _ _))) (by positivity)
          _ = D * A * M ^ (i + (n-i)) *
              ((i.factorial : ℝ) * (n-i).factorial) * ‖z‖ ^ (i + (n-i)) := by
            unfold scale
            rw [pow_add, pow_add]
            ring
          _ ≤ _ := by
            rw [Nat.add_sub_of_le hil]
            unfold scale
            have := factorial_product_le hil
            have : D * A ≤ B + D * A := le_add_of_nonneg_left hB
            gcongr
      _ = _ := by simp
  refine (hinv _).trans ?_
  rw [he.residual]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    ((hb n).trans (scale_mono hB hM (le_add_of_nonneg_right (mul_nonneg hD hA)) le_rfl n z))
    hsum)) hK).trans ?_
  calc
    _ = K * (((n : ℝ) + 1) * scale (B + D * A) M n z) := by ring
    _ ≤ K * ((2 : ℝ) ^ n * scale (B + D * A) M n z) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (linear_le_pow n) (scale_nonneg hbase hM _ _)) hK
    _ = _ := by unfold scale; rw [mul_pow]; ring

end
end O4.Gevrey
