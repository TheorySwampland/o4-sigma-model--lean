module

public import O4.Sector.Dissipative
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a compact perturbation to a positive gap

The Fredholm step uses a positive reference operator, e.g. a shifted Carleman
operator. A contraction `X` satisfies `‖(1 + X) h‖² ≤ 2 Re ⟪(1 + X) h, h⟫`,
so invertibility gives a quantitative lower bound on the real part.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B X J : H →L[ℂ] H}

/-- A compact perturbation of an invertible map is invertible if it has zero kernel. -/
theorem unit_of_compact_difference (hB : IsUnit B)
    (hc : IsCompactOperator (A - B)) (hk : ∀ x, A x = 0 → x = 0) : IsUnit A := by
  let T := Ring.inverse B * (B - A)
  have hc' : IsCompactOperator (B - A) := by
    rw [← neg_sub A B]
    exact hc.neg
  have ht : IsCompactOperator T := hc'.clm_comp (Ring.inverse B)
  have hfac : B * (1 - T) = A := by
    rw [mul_sub, mul_one]
    unfold T
    rw [Ring.mul_inverse_cancel_left _ _ hB, sub_sub_cancel]
  rcases ht.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0) with he | hu
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have htx : T x = x := by simpa using hx.apply_eq_smul
    have hax : A x = 0 := by
      rw [← hfac, mul_apply_eq_comp, sub_apply, one_apply_eq_self, htx, sub_self, map_zero]
    exact (hx.2 (hk x hax)).elim
  · have hu' : IsUnit (1 - T) := by
      simpa only [spectrum.mem_resolventSet_iff, map_one] using hu
    rw [← hfac]
    exact hB.mul hu'

omit [CompleteSpace H] in
theorem gap_one_add (hJ : ∀ x : H, 0 ≤ (⟪J x, x⟫_ℂ).re) : HasGap (1 + J) 1 := by
  refine ⟨zero_lt_one, fun x => ?_⟩
  have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [add_apply, one_apply_eq_self, inner_add_left, Complex.add_re, hxx, one_mul]
  exact le_add_of_nonneg_right (hJ x)

omit [CompleteSpace H] in
theorem contraction_real_bound (hX : ∀ h, ‖X h‖ ≤ ‖h‖) (x : H) :
    ‖(1 + X) x‖ ^ 2 ≤ 2 * (⟪(1 + X) x, x⟫_ℂ).re := by
  have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hX x) 2
  rw [add_apply, one_apply_eq_self, add_comm x, inner_add_left, Complex.add_re, hxx,
    norm_add_sq (𝕜 := ℂ)]
  change ‖X x‖ ^ 2 + 2 * (⟪X x, x⟫_ℂ).re + ‖x‖ ^ 2 ≤
    2 * ((⟪X x, x⟫_ℂ).re + ‖x‖ ^ 2)
  linarith

omit [CompleteSpace H] in
/-- Adding one in the denominator also covers the trivial Hilbert space. -/
theorem gap_of_contraction_unit (hX : ∀ h, ‖X h‖ ≤ ‖h‖) (hu : IsUnit (1 + X)) :
    HasGap (1 + X) (1 / (2 * (1 + ‖Ring.inverse (1 + X)‖) ^ 2)) := by
  refine ⟨by positivity, fun x => ?_⟩
  let D := 1 + ‖Ring.inverse (1 + X)‖
  have hDx : ‖x‖ ≤ D * ‖(1 + X) x‖ := by
    calc
      _ = ‖Ring.inverse (1 + X) ((1 + X) x)‖ := by
        rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
      _ ≤ ‖Ring.inverse (1 + X)‖ * ‖(1 + X) x‖ := le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have hD : 0 < D := by unfold D; positivity
  change 1 / (2 * D ^ 2) * ‖x‖ ^ 2 ≤ _
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc
    ‖x‖ ^ 2 ≤ (D * ‖(1 + X) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hDx _
    _ = D ^ 2 * ‖(1 + X) x‖ ^ 2 := mul_pow _ _ _
    _ ≤ D ^ 2 * (2 * (⟪(1 + X) x, x⟫_ℂ).re) :=
      mul_le_mul_of_nonneg_left (contraction_real_bound hX x) (sq_nonneg _)
    _ = _ := by ring

/-- The input needed from the compression and Hardy-support arguments. -/
theorem gap_of_compact_difference (hX : ∀ h, ‖X h‖ ≤ ‖h‖)
    (hJ : ∀ h, 0 ≤ (⟪J h, h⟫_ℂ).re) (hc : IsCompactOperator (X - J))
    (hk : ∀ h, (1 + X) h = 0 → h = 0) :
    ∃ δ : ℝ, HasGap (1 + X) δ := by
  have hdiff : (1 + X) - (1 + J) = X - J := by abel
  have hc' : IsCompactOperator ((1 + X) - (1 + J) : H →L[ℂ] H) := by
    rw [hdiff]
    exact hc
  have hu := unit_of_compact_difference (gap_one_add hJ).isUnit hc' hk
  exact ⟨_, gap_of_contraction_unit hX hu⟩

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
