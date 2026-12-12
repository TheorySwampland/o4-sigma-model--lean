module

public import O4.Hankel.Fourier
public import O4.Gamma.Factor
public import O4.Sector.Dissipative
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Shifted angular-frequency reflection

At zero the multiplier is set to zero. The exact identity with the two
Wiener–Hopf factors does not divide by a nonzero symbol at the origin.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open Complex MeasureTheory Filter Set ContinuousLinearMap
open scoped ComplexConjugate ENNReal InnerProductSpace
noncomputable section

/-- Real-axis change of side of the upper quotient. -/
def phase (t : ℝ) : ℂ := I * gammaRatio ((t : ℂ) * I)

theorem phase_continuous : Continuous phase := by
  refine continuous_iff_continuousAt.mpr fun t ↦ continuousAt_const.mul ?_
  exact (analyticAt_gammaRatio_strip (z := (t : ℂ)*I) (by simp) (by simp)).continuousAt.comp
    (f := fun u : ℝ ↦ (u : ℂ) * I) (x := t) (by fun_prop)

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase, norm_mul, Complex.norm_I, norm_gammaRatio_imaginary, one_mul]

def side (t : ℝ) : ℂ :=
  if 0 < t then conj (phase t) else if t < 0 then phase (-t) else 0

theorem side_eq (t : ℝ) : side t = whGMinus t / whGPlus t := by
  rcases lt_trichotomy 0 t with ht|rfl|ht
  · rw [side, ite_eq_left ht, phase, ← whGPlus_div_whGMinus_pos ht,
      map_div₀, whGMinus_real, conj_conj]
  · simp [side, whGMinus, whGPlus, zero_cpow (by norm_num : -(1 : ℂ) / 2 ≠ 0)]
  · rw [side, ite_eq_right ht.not_gt, ite_eq_left ht, phase, ← whGPlus_div_whGMinus_pos (neg_pos.mpr ht)]
    simp only [whGMinus, ofReal_neg, neg_neg]

theorem side_neg (t : ℝ) : side (-t) = conj (side t) := by
  rcases lt_trichotomy 0 t with ht|rfl|ht
  · simp [side, ht, ht.not_gt]
  · simp [side]
  · simp [side, ht, ht.not_gt]

theorem side_measurable : Measurable side :=
  Measurable.ite measurableSet_Ioi (continuous_star.comp phase_continuous).measurable
    (Measurable.ite measurableSet_Iio (phase_continuous.comp continuous_neg).measurable
      measurable_const)

theorem side_bound (t : ℝ) : ‖side t‖ ≤ 1 := by
  unfold side
  split_ifs <;> simp [norm_phase]

def shift (B t : ℝ) : ℂ := exp (2 * I * (t : ℂ) * B)

theorem shift_neg (B t : ℝ) : shift B (-t) = conj (shift B t) := by
  rw [shift, shift, ← exp_conj]
  simp [map_ofNat] <;> ring_nf

theorem shift_norm (B t : ℝ) : ‖shift B t‖ = 1 := by simp [shift, Complex.norm_exp]

def symbol (B ξ : ℝ) : ℂ := shift B (angular ξ) * side (angular ξ)

theorem angular_neg (ξ : ℝ) : angular (-ξ) = -angular ξ := by simp [angular]

theorem symbol_neg (B ξ : ℝ) : symbol B (-ξ) = conj (symbol B ξ) := by
  rw [symbol, angular_neg, shift_neg, side_neg, ← map_mul, symbol]

theorem symbol_bound (B ξ : ℝ) : ‖symbol B ξ‖ ≤ 1 := by
  rw [symbol, norm_mul, shift_norm, one_mul]
  exact side_bound _

theorem symbol_mem (B : ℝ) : MemLp (symbol B) ∞ volume := by
  refine memLp_top_of_bound ?_ 1 (ae_of_all _ (symbol_bound B))
  have h : Measurable angular := (continuous_const.mul continuous_id).measurable
  exact ((show Continuous (shift B) from by unfold shift; fun_prop).measurable.mul
    side_measurable).comp h |>.aestronglyMeasurable

def weightedReflection {m : ℝ → ℂ} (hm : MemLp m ∞ volume) : Frequency →L[ℂ] Frequency :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (hm.toLp m) ∘L
    reflect.toContinuousLinearMap

theorem weightedReflection_apply {m : ℝ → ℂ} (hm : MemLp m ∞ volume) (f : Frequency) :
    ∀ᵐ ξ : ℝ, weightedReflection hm f ξ = m ξ * f (-ξ) := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (hm.toLp m) (reflect f), hm.coeFn_toLp, reflect_ae f] with ξ hh hm' hf
  exact hh.trans (by rw [hm', hf]; rfl)

theorem weightedReflection_bound {m : ℝ → ℂ} (hm : MemLp m ∞ volume) {q : ℝ}
    (hb : ∀ ξ, ‖m ξ‖ ≤ q) (f : Frequency) :
    ‖weightedReflection hm f‖ ≤ q * ‖f‖ := by
  rw [← reflect.norm_map f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weightedReflection_apply hm f, reflect_ae f] with ξ he hr
  rw [he, hr, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)

theorem weightedReflection_selfAdjoint {m : ℝ → ℂ} (hm : MemLp m ∞ volume)
    (hs : ∀ ξ, m (-ξ) = conj (m ξ)) : IsSelfAdjoint (weightedReflection hm) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪weightedReflection hm f, g⟫_ℂ = ⟪f, weightedReflection hm g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  rw [← integral_neg_eq_self (fun ξ : ℝ ↦ ⟪weightedReflection hm f ξ, g ξ⟫_ℂ)]
  have hf := weightedReflection_apply hm f
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hf,
    weightedReflection_apply hm g] with ξ h₁ h₂
  change weightedReflection hm f (-ξ) = m (-ξ) * f (- -ξ) at h₁
  rw [h₁, neg_neg, h₂, hs, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, conj_conj]
  ring

def J (B : ℝ) := weightedReflection (symbol_mem B)

def X (B : ℝ) := block N (J B)

def W (B : ℝ) := forcing N (J B) pole

def direct (B : ℝ) := ⟪pole, J B pole⟫_ℂ

theorem J_apply (B : ℝ) (f : Frequency) : ∀ᵐ ξ : ℝ, J B f ξ =
    exp (2 * I * (angular ξ : ℂ) * B) *
      (whGMinus (angular ξ) / whGPlus (angular ξ)) * f (-ξ) := by
  filter_upwards [weightedReflection_apply (symbol_mem B) f] with ξ he
  simpa only [J, symbol, shift, side_eq] using he

theorem J_selfAdjoint (B : ℝ) : IsSelfAdjoint (J B) :=
  weightedReflection_selfAdjoint (symbol_mem B) (symbol_neg B)

theorem X_selfAdjoint (B : ℝ) : IsSelfAdjoint (X B) :=
  block_selfAdjoint N (J_selfAdjoint B)

theorem J_contracts (B : ℝ) (f : Frequency) : ‖J B f‖ ≤ ‖f‖ := by
  simpa [J] using weightedReflection_bound (symbol_mem B) (symbol_bound B) f

theorem X_contracts (B : ℝ) (f : HalfLine) : ‖X B f‖ ≤ ‖f‖ := by
  have hn : ‖N‖ ≤ 1 := N.opNorm_le_bound zero_le_one fun x ↦ by simp [N_norm]
  have hj : ‖J B‖ ≤ 1 := (J B).opNorm_le_bound zero_le_one fun x ↦ by
    simpa using J_contracts B x
  exact ((X B).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) (norm_block_le hn hj))

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
