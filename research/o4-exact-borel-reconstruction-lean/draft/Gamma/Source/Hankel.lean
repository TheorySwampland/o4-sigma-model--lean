module

public import O4.Gamma.Jump
public import O4.Gamma.Sector
public import O4.Gamma.Weight
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.IntervalCases

/-!
# The Hankel jump and the two source moments

A positive Laplace parameter A covers the full range of the Hankel kernel.
The source and coinciding-label cases introduce one and two extra powers
of 1-z in the denominator. The second power contributes a simple pole at
the source, with residue −exp(−A). All sums run over actual internal labels.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology

noncomputable section

/-- The Laplace weight times the Gamma quotient, with k source denominators. -/
def gammaMoment (A : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  exp (-(A : ℂ) * z) * gammaRatio z / (1 - z) ^ k

/-- Residue at the internal label 2(j+1). -/
def gammaMomentMass (A : ℝ) (k j : ℕ) : ℂ :=
  (Real.exp (-2 * A) : ℂ) ^ (j + 1) * residue (j + 1) / (1 - 2 * ((j : ℂ) + 1)) ^ k

/-- Residue at the source, used only for k ≤ 2. -/
def gammaSourceMass (A : ℝ) (k : ℕ) : ℂ := if k = 2 then -(Real.exp (-A) : ℂ) else 0

/-- Normalization for the real-space Hankel representation. -/
def gammaMomentIntegral (A : ℝ) (k : ℕ) (v : ℂ) : ℂ :=
  (∫ t in Ioi (0 : ℝ), v * gammaMoment A k (v * (t : ℂ))) / (Real.pi : ℂ)

lemma gammaMoment_conj (A : ℝ) (k : ℕ) (z : ℂ) :
    gammaMoment A k (conj z) = conj (gammaMoment A k z) := by
  simp only [gammaMoment, gammaRatio_conj, map_div₀, map_mul, map_pow, map_sub, map_one,
    ← Complex.exp_conj, map_neg, conj_ofReal]

lemma gammaMomentIntegral_conj (A : ℝ) (k : ℕ) (v : ℂ) :
    gammaMomentIntegral A k (conj v) = conj (gammaMomentIntegral A k v) := by
  have h (t : ℝ) : conj v * gammaMoment A k (conj v * (t : ℂ)) =
      conj (v * gammaMoment A k (v * (t : ℂ))) := by
    rw [map_mul, ← gammaMoment_conj, map_mul, conj_ofReal]
  unfold gammaMomentIntegral
  simp only [h, integral_conj, map_div₀, conj_ofReal]

lemma gammaMoment_analytic {A : ℝ} {k : ℕ} {z : ℂ} (ha : AnalyticAt ℂ gammaRatio z)
    (h : z ≠ 1) : AnalyticAt ℂ (gammaMoment A k) z :=
  AnalyticAt.fun_div (AnalyticAt.fun_mul (by fun_prop) ha) (by fun_prop)
    (pow_ne_zero _ (sub_ne_zero.mpr h.symm))

lemma gammaMoment_source (A : ℝ) {k : ℕ} (hk : k ≤ 2) :
    HasPoleNumerator (gammaMoment A k) 1 (gammaSourceMass A k) := by
  have ha : AnalyticAt ℂ (fun z => exp (-(A : ℂ) * z)) 1 := by fun_prop
  interval_cases k
  · rw [gammaSourceMass, if_neg (by decide : (0 : ℕ) ≠ 2)]
    unfold gammaMoment
    simp only [pow_zero, div_one]
    exact HasPoleNumerator.regular (ha.fun_mul (analyticAt_gammaRatio_strip (by simp) (by simp)))
  · have hr := HasPoleNumerator.regular (ha.fun_mul analyticAt_regularSource_one)
    rw [gammaSourceMass, if_neg (by decide : (1 : ℕ) ≠ 2)]
    apply hr.congr
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    rw [gammaMoment, pow_one, regularSource_eq_div hz, mul_div_assoc]
  · have hr := diagonal_hasPoleNumerator.analytic_mul ha
    rw [gammaSourceMass, if_pos rfl, ofReal_exp, ofReal_neg]
    rw [mul_one, mul_neg_one] at hr
    apply hr.congr
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    rw [gammaMoment, regularSource_eq_div hz, div_div, sq, mul_div_assoc]

lemma gammaMoment_even (A : ℝ) (k j : ℕ) :
    HasPoleNumerator (gammaMoment A k) (2 * ((j : ℂ) + 1)) (gammaMomentMass A k j) := by
  let c := 2 * ((j : ℂ) + 1)
  have hc : 1 - c ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [c] at h'
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have ha : AnalyticAt ℂ (fun z => exp (-(A : ℂ) * z)) c := by fun_prop
  have hb : AnalyticAt ℂ (fun z => ((1 - z) ^ k)⁻¹) c :=
    AnalyticAt.fun_inv (by fun_prop) (pow_ne_zero _ hc)
  have he : (Real.exp (-2 * A) : ℂ) ^ (j + 1) = exp (-(A : ℂ) * c) := by
    rw [ofReal_exp, ← Complex.exp_natCast_mul]
    apply congrArg Complex.exp
    dsimp [c]
    push_cast
    ring
  unfold gammaMoment gammaMomentMass
  simp only [he, div_eq_mul_inv]
  exact ((gammaRatio_hasPoleNumerator j).analytic_mul ha).mul_analytic hb

lemma one_le_norm_one_sub {z : ℂ} (hz : 2 ≤ z.re) : 1 ≤ ‖1 - z‖ := by
  refine le_trans ?_ (abs_re_le_norm _)
  rw [sub_re, one_re]
  exact le_trans (show 1 ≤ -(1 - z.re) by linarith) (neg_le_abs _)

lemma summable_gammaMomentMass {A : ℝ} (hA : 0 < A) (k : ℕ) :
    Summable (gammaMomentMass A k) := by
  have hq := Real.exp_pos (-2 * A)
  have hs := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one hq.le (Real.exp_lt_one_iff.mpr (by linarith)))
  refine hs.of_norm_bounded fun j => ?_
  have hden : 1 ≤ ‖1 - 2 * ((j : ℂ) + 1)‖ :=
    one_le_norm_one_sub (by simp; linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [gammaMomentMass, norm_div, norm_mul, norm_pow, norm_pow, norm_real,
    Real.norm_of_nonneg hq.le]
  exact (div_le_self (by positivity) (one_le_pow₀ hden)).trans
    (mul_le_of_le_one_right (by positivity) (norm_residue_le_one _))

/-- A first-quadrant ray has a single positive margin from both real axes. -/
theorem exists_ray_sector {v : ℂ} (hi : 0 < v.im) :
    ∃ δ, 0 < δ ∧ δ < Real.pi ∧ ∀ t : ℝ, 0 < t → InUpperSector δ (v * (t : ℂ)) := by
  have hp : 0 < v.arg := lt_of_le_of_ne (arg_nonneg_iff.mpr hi.le)
    (fun h => hi.ne (arg_eq_zero_iff.mp h.symm).2.symm)
  have hπ : v.arg < Real.pi := lt_of_le_of_ne (arg_le_pi _)
    (fun h => hi.ne' (arg_eq_pi_iff.mp h).2)
  let δ := min v.arg (Real.pi - v.arg)
  have h₁ : δ ≤ v.arg := min_le_left _ _
  have h₂ : δ ≤ Real.pi - v.arg := min_le_right _ _
  refine ⟨δ, lt_min hp (sub_pos.mpr hπ), h₁.trans_lt hπ, fun t ht => Or.inr ?_⟩
  rw [arg_mul_ofReal _ ht]
  exact ⟨h₁, by linarith⟩

lemma sectorMargin_le_norm_one_sub {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    {z : ℂ} (hz : InUpperSector δ z) : sectorMargin δ ≤ ‖1 - z‖ := by
  have h := sector_translate hδ (hz.abs_arg_bounds hδ hπ).2 (t := 1) zero_le_one
  rw [ofReal_one, add_comm (-z), ← sub_eq_add_neg] at h
  exact (le_mul_of_one_le_right (sectorMargin_pos hδ hπ).le
    (le_add_of_nonneg_left (norm_nonneg _))).trans h

lemma norm_gammaMoment (A : ℝ) (k : ℕ) (z : ℂ) :
    ‖gammaMoment A k z‖ = Real.exp (-A * z.re) * ‖gammaRatio z‖ / ‖1 - z‖ ^ k := by
  rw [gammaMoment, norm_div, norm_mul, Complex.norm_exp, norm_pow, ← ofReal_neg, re_ofReal_mul]

lemma integrable_gammaMoment {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    {A : ℝ} (hA : 0 < A) (k : ℕ) :
    IntegrableOn (fun t : ℝ => v * gammaMoment A k (v * (t : ℂ))) (Ioi 0) := by
  obtain ⟨δ, hδ, hπ, hsec⟩ := exists_ray_sector hi
  obtain ⟨M, hM, hbound⟩ := gammaRatio_bound_upper hδ hπ
  have hc := sectorMargin_pos hδ hπ
  have he : Integrable (fun t : ℝ => Real.exp ((-A * v.re) * t))
      (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_neg_of_pos hA) hr) 0
  have hcont : ContinuousOn (fun t : ℝ => v * gammaMoment A k (v * (t : ℂ))) (Ioi 0) := by
    intro t ht
    have hne : v * (t : ℂ) ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      rw [im_mul_ofReal, one_im] at him
      exact (mul_pos hi ht).ne' him
    have ha := gammaMoment_analytic (A := A) (k := k)
      (analyticAt_gammaRatio_upper hδ (hsec t ht)) hne
    exact (continuousAt_const.mul (ha.continuousAt.comp (f := fun x : ℝ => v * (x : ℂ))
      (by fun_prop))).continuousWithinAt
  refine (he.const_mul (‖v‖ * M / sectorMargin δ ^ k)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hd := sectorMargin_le_norm_one_sub hδ hπ (hsec t ht)
  rw [norm_mul, norm_gammaMoment, re_mul_ofReal, ← mul_assoc (-A)]
  have he' := (Real.exp_pos ((-A * v.re) * t)).le
  refine (mul_le_mul_of_nonneg_left
    (div_le_div₀ (mul_nonneg he' hM.le) (mul_le_mul_of_nonneg_left (hbound _ (hsec t ht)) he')
      (pow_pos hc k) (pow_le_pow_left₀ hc.le hd k)) (norm_nonneg v)).trans_eq ?_
  ring

theorem gammaMoment_far {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    {A : ℝ} (hA : 0 < A) (k : ℕ) :
    Tendsto (fun n => verticalCap v (outerCut v n) (gammaMoment A k)) atTop (𝓝 0) := by
  refine verticalCap_far hr hi hA zero_le_one (fun n y _ => ?_)
  have hden : 1 ≤ ‖1 - ((oddCut n : ℂ) + I * y)‖ :=
    one_le_norm_one_sub (by simp [oddCut]; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [norm_gammaMoment, one_mul, add_re, ofReal_re, re_mul_ofReal, I_re, zero_mul, add_zero]
  exact (div_le_self (by positivity) (one_le_pow₀ hden)).trans
    (mul_le_mul_of_nonneg_left (norm_gammaRatio_oddCut n y) (Real.exp_pos _).le)

/-- Full, unnormalized jump, including the source. -/
theorem gammaMoment_jump {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    {A : ℝ} (hA : 0 < A) {k : ℕ} (hk : k ≤ 2) :
    (∫ t in Ioi (0 : ℝ), conj v * gammaMoment A k (conj v * (t : ℂ))) -
      (∫ t in Ioi (0 : ℝ), v * gammaMoment A k (v * (t : ℂ))) =
      2 * Real.pi * I * (gammaSourceMass A k + ∑' j, gammaMomentMass A k j) := by
  have hu := integrable_gammaMoment hr hi hA k
  have hl : IntegrableOn (fun t : ℝ => conj v * gammaMoment A k (conj v * (t : ℂ))) (Ioi 0) := by
    have h (t : ℝ) : conj v * gammaMoment A k (conj v * (t : ℂ)) =
        conj (v * gammaMoment A k (v * (t : ℂ))) := by
      rw [map_mul, ← gammaMoment_conj, map_mul, conj_ofReal]
    simp only [h]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hu
  have ha : AnalyticAt ℂ (gammaMoment A k) 0 :=
    gammaMoment_analytic (analyticAt_gammaRatio_strip (by simp) (by simp)) zero_ne_one
  exact upperLowerJump hr hi
    (fun z hz h₁ h => gammaMoment_analytic (analyticAt_gammaRatio_right hz h) h₁)
    (gammaMoment_source A hk) (gammaMoment_even A k) hl hu
    (verticalCap_near hr hi ha.continuousAt.continuousWithinAt) (gammaMoment_far hr hi hA k)
    (summable_gammaMomentMass hA k)

theorem gammaMomentIntegral_jump {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    {A : ℝ} (hA : 0 < A) {k : ℕ} (hk : k ≤ 2) :
    conj (gammaMomentIntegral A k v) - gammaMomentIntegral A k v =
      2 * I * (gammaSourceMass A k + ∑' j, gammaMomentMass A k j) := by
  rw [← gammaMomentIntegral_conj, gammaMomentIntegral, gammaMomentIntegral, ← sub_div,
    gammaMoment_jump hr hi hA hk]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

/-- The Hankel kernel itself, with no source term. -/
theorem hankelJump {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    {A : ℝ} (hA : 0 < A) :
    conj (gammaMomentIntegral A 0 v) - gammaMomentIntegral A 0 v =
      2 * I * ∑' j : ℕ, (Real.exp (-2 * A) : ℂ) ^ (j + 1) * residue (j + 1) := by
  simpa [gammaMomentMass, gammaSourceMass] using
    gammaMomentIntegral_jump hr hi hA (k := 0) (by decide)

/-- One source factor is removable at z = 1. -/
theorem sourceJump {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    {A : ℝ} (hA : 0 < A) :
    conj (gammaMomentIntegral A 1 v) - gammaMomentIntegral A 1 v =
      2 * I * ∑' j : ℕ, (Real.exp (-2 * A) : ℂ) ^ (j + 1) * residue (j + 1) /
        (1 - 2 * ((j : ℂ) + 1)) := by
  simpa [gammaMomentMass, gammaSourceMass] using
    gammaMomentIntegral_jump hr hi hA (k := 1) (by decide)

/-- Two source factors leave a simple pole at z = 1. -/
theorem diagonalJump {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    {A : ℝ} (hA : 0 < A) :
    conj (gammaMomentIntegral A 2 v) - gammaMomentIntegral A 2 v =
      2 * I * (-(Real.exp (-A) : ℂ) +
        ∑' j : ℕ, (Real.exp (-2 * A) : ℂ) ^ (j + 1) * residue (j + 1) /
          (1 - 2 * ((j : ℂ) + 1)) ^ 2) := by
  simpa only [gammaMomentMass, gammaSourceMass, if_pos rfl] using
    gammaMomentIntegral_jump hr hi hA (k := 2) (by decide)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
