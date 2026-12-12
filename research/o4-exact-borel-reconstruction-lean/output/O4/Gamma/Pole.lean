module

public import O4.Gamma.Germ
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp

/-!
# Poles of the O(4) quotient

A two-step shift propagates the analytic numerator of each simple pole from
the ordinary value R(0) = 1. Keeping the numerator as an analytic germ gives
more information than the value of the punctured limit alone.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Filter
open scoped Topology

noncomputable section

/-- Recurrence before division, valid even at zeros of the denominator Γ-factors. -/
theorem gammaRatio_shift_mul {z : ℂ} (h : -1 < z.re) (hz : z ≠ 0) :
    z * (z + 2) * gammaRatio (z + 2) = (z + 1) ^ 2 * gammaRatio z := by
  have h₁ : -z / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz) two_ne_zero
  have h₂ : (1 + z) / 2 ≠ 0 := by
    apply div_ne_zero _ two_ne_zero
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    linarith
  have a : 1 - (z + 2) / 2 = -z / 2 := by ring
  have b : (1 + (z + 2)) / 2 = (1 + z) / 2 + 1 := by ring
  have c : 1 + (z + 2) / 2 = (1 + z / 2) + 1 := by ring
  have d : (1 - (z + 2)) / 2 = -(1 + z) / 2 := by ring
  have e : 1 - z / 2 = -z / 2 + 1 := by ring
  have f : (1 - z) / 2 = -(1 + z) / 2 + 1 := by ring
  unfold gammaRatio
  rw [a, b, c, d, e, f, Gamma_add_one _ h₁, Gamma_add_one _ h₂]
  simp only [div_eq_mul_inv, mul_inv]
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 + z * 2⁻¹),
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-(1 + z) * 2⁻¹)]
  ring

theorem gammaRatio_shift {z : ℂ} (h : -1 < z.re) (hz : z ≠ 0) :
    gammaRatio (z + 2) = (z + 1) ^ 2 / (z * (z + 2)) * gammaRatio z := by
  have hz' : z + 2 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hz hz'), mul_comm]
  exact gammaRatio_shift_mul h hz

@[simp] theorem residue_one : residue 1 = 1 / 2 := by
  norm_num [residue, Nat.factorial]

/-- The double factorial formula satisfies the same shift as the analytic residues. -/
theorem residue_succ {l : ℕ} (hl : 0 < l) :
    residue (l + 1) =
      (2 * (l : ℂ) + 1) ^ 2 / (2 * (l : ℂ) * (2 * (l : ℂ) + 2)) * residue l := by
  have hid : 2 * (l + 1) - 1 = (2 * l - 1) + 2 := by omega
  have hdf : (Nat.doubleFactorial (2 * (l + 1) - 1) : ℂ) =
      (2 * (l : ℂ) + 1) * (Nat.doubleFactorial (2 * l - 1) : ℂ) := by
    rw [hid, Nat.doubleFactorial_add_two, Nat.cast_mul, Nat.cast_add,
      Nat.cast_sub (by omega : 1 ≤ 2 * l)]
    push_cast
    ring
  have hf : (l.factorial : ℂ) = (l : ℂ) * ((l - 1).factorial : ℂ) := by
    exact_mod_cast (show l.factorial = l * (l - 1).factorial by
      cases l with
      | zero => omega
      | succ l => simp [Nat.factorial_succ])
  unfold residue
  rw [hdf, hid, pow_add, Nat.factorial_succ, Nat.add_sub_cancel,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_div_comm, mul_pow]
  congr 1
  rw [hf]
  ring

/-- No positive-index residue vanishes. -/
theorem residue_ne_zero (l : ℕ) : residue l ≠ 0 := by
  unfold residue
  exact div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))

/-- Local analytic numerator of the pole at 2(n+1), written in the translated variable. -/
def poleNumerator : ℕ → ℂ → ℂ
  | 0, z => (z + 1) ^ 2 / (z + 2) * gammaRatio z
  | n + 1, z =>
    let w := z + 2 * ((n : ℂ) + 1)
    (w + 1) ^ 2 / (w * (w + 2)) * poleNumerator n z

@[simp] theorem poleNumerator_zero (n : ℕ) : poleNumerator n 0 = residue (n + 1) := by
  induction n with
  | zero => simp [poleNumerator]
  | succ n ih =>
    rw [residue_succ (Nat.succ_pos n)]
    simp only [poleNumerator, zero_add, ih, Nat.cast_succ]

theorem analyticAt_poleNumerator (n : ℕ) : AnalyticAt ℂ (poleNumerator n) 0 := by
  induction n with
  | zero =>
    change AnalyticAt ℂ (fun z => (z + 1) ^ 2 / (z + 2) * gammaRatio z) 0
    apply AnalyticAt.fun_mul _ (analyticAt_gammaRatio_strip (by simp) (by simp))
    exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) (by norm_num)
  | succ n ih =>
    let w := fun z : ℂ => z + 2 * ((n : ℂ) + 1)
    have hw : AnalyticAt ℂ w 0 := by unfold w; fun_prop
    have hw₀ : w 0 ≠ 0 := by
      simp only [w, zero_add]
      exact mul_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero n)
    have hw₂ : w 0 + 2 ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp [w] at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    change AnalyticAt ℂ (fun z => (w z + 1) ^ 2 / (w z * (w z + 2)) * poleNumerator n z) 0
    exact AnalyticAt.fun_mul
      (AnalyticAt.fun_div (by fun_prop) (by fun_prop) (mul_ne_zero hw₀ hw₂)) ih

theorem poleNumerator_eq (n : ℕ) {z : ℂ} (h : -1 < z.re) (hz : z ≠ 0) :
    poleNumerator n z = z * gammaRatio (z + 2 * ((n : ℂ) + 1)) := by
  induction n with
  | zero =>
    simp only [poleNumerator, Nat.cast_zero, zero_add, mul_one]
    rw [gammaRatio_shift h hz, ← mul_assoc, ← mul_div_assoc,
      mul_div_mul_left _ _ hz]
  | succ n ih =>
    let w := z + 2 * ((n : ℂ) + 1)
    have hw : 0 < w.re := by
      simp [w]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw' : w ≠ 0 := fun he => hw.ne' (by simp [he])
    rw [poleNumerator, ih, Nat.cast_succ, show z + 2 * ((n : ℂ) + 1 + 1) = w + 2 by
      dsimp [w]; ring, gammaRatio_shift (by linarith : -1 < w.re) hw']
    dsimp [w]
    ring

/-- The certificate retains an analytic numerator and its exact prescribed value. -/
theorem gammaRatio_pole {l : ℕ} (hl : 0 < l) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (2 * l) ∧ f (2 * l) = residue l ∧
      ∀ᶠ z in 𝓝[≠] (2 * (l : ℂ)), (z - 2 * l) * gammaRatio z = f z := by
  cases l with
  | zero => omega
  | succ n =>
    let c : ℂ := 2 * ((n + 1 : ℕ) : ℂ)
    let f : ℂ → ℂ := fun z => poleNumerator n (z - c)
    have ha : AnalyticAt ℂ f c :=
      (analyticAt_poleNumerator n).comp_of_eq (f := fun z => z - c) (by fun_prop) (sub_self c)
    refine ⟨f, ha, ?_, ?_⟩
    · change poleNumerator n (c - c) = residue (n + 1)
      rw [sub_self, poleNumerator_zero]
    · have h : ∀ᶠ z : ℂ in 𝓝 c, -1 < (z - c).re :=
        ((show Continuous (fun z : ℂ => (z - c).re) by fun_prop).tendsto c).eventually
          (eventually_gt_nhds (by simp : -1 < (c - c).re))
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
      change z ≠ c at hne
      change (z - c) * gammaRatio z = poleNumerator n (z - c)
      rw [poleNumerator_eq _ hz (sub_ne_zero.mpr hne),
        show z - c + 2 * ((n : ℂ) + 1) = z by simp [c]]

theorem tendsto_gammaRatio_residue {l : ℕ} (hl : 0 < l) :
    Tendsto (fun z : ℂ => (z - 2 * l) * gammaRatio z) (𝓝[≠] (2 * (l : ℂ)))
      (𝓝 (residue l)) := by
  obtain ⟨f, ha, hc, he⟩ := gammaRatio_pole hl
  rw [← hc]
  exact (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ h => h.symm)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
