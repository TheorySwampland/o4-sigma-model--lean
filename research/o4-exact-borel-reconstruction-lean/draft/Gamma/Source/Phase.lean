module

public import O4.Gamma.Factor
import Mathlib.Tactic.FieldSimp

/-!
# A quadrant estimate on the imaginary axis

Write P for the square of a finite Euler product and w for the current
integer shift of z/2. In addition to the quadrant conditions on P, keep
Re(Pw) ≥ 0. The next product Q satisfies Q(w+1) = Pw + P/(4(w+1)).
This avoids choosing a branch for the sum of arguments and gives the
closed disk needed for the Hankel form with no asymptotic restriction.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Finset Filter
open scoped ComplexConjugate Topology

noncomputable section

private def phaseFactor (w : ℂ) : ℂ := ((w + 1 / 2) / (w + 1)) ^ 2

private def phaseProduct (s : ℂ) (n : ℕ) : ℂ := ∏ j ∈ range n, phaseFactor (s + j)

private lemma phaseFactor_quadrant {w : ℂ} (hr : 0 ≤ w.re) (hi : 0 ≤ w.im) :
    0 ≤ (phaseFactor w).re ∧ 0 ≤ (phaseFactor w).im := by
  let u := (w + 1 / 2) / (w + 1)
  have hu : 0 ≤ u.im := by
    unfold u
    rw [div_im, ← sub_div]
    apply div_nonneg _ (normSq_nonneg _)
    simp only [add_im, add_re, div_ofNat_im, div_ofNat_re, one_re, one_im]
    nlinarith
  have huv : u.im ≤ u.re := by
    unfold u
    rw [div_re, div_im, ← add_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ (normSq_nonneg _)
    simp only [add_im, add_re, div_ofNat_im, div_ofNat_re, one_re, one_im]
    nlinarith [sq_nonneg (w.im - 1 / 4)]
  change 0 ≤ (u ^ 2).re ∧ 0 ≤ (u ^ 2).im
  rw [sq, mul_re, mul_im]
  have hr' := hu.trans huv
  exact ⟨sub_nonneg.mpr (mul_le_mul huv huv hu hr'), by positivity⟩

private lemma phaseProduct_step {P w : ℂ} (hr : 0 ≤ w.re) (hi : 0 ≤ w.im)
    (hp : 0 ≤ P.re) (hq : 0 ≤ P.im) (hw : 0 ≤ (P * w).re) :
    0 ≤ (P * phaseFactor w).re ∧ 0 ≤ (P * phaseFactor w).im ∧
      0 ≤ (P * phaseFactor w * (w + 1)).re := by
  have hr' : 0 < (w + 1).re := by simp; linarith
  have hi' : 0 ≤ (w + 1).im := by simpa using hi
  have hne : w + 1 ≠ 0 := fun h => hr'.ne' (by rw [h, zero_re])
  obtain ⟨hu, hv⟩ := phaseFactor_quadrant hr hi
  have hq' : 0 ≤ (P * phaseFactor w).im := by rw [mul_im]; positivity
  have he : P * phaseFactor w * (w + 1) = P * w + P / (w + 1) / 4 := by
    unfold phaseFactor
    field_simp [hne]
    <;> ring
  have hw' : 0 ≤ (P * phaseFactor w * (w + 1)).re := by
    rw [he, add_re, div_ofNat_re, div_re]
    have hns := normSq_nonneg (w + 1)
    exact add_nonneg hw (by positivity)
  refine ⟨?_, hq', hw'⟩
  rw [mul_re] at hw'
  exact nonneg_of_mul_nonneg_left
    ((mul_nonneg hq' hi').trans (sub_nonneg.mp hw')) hr'

private lemma phaseProduct_invariant {s : ℂ} (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) (n : ℕ) :
    0 ≤ (phaseProduct s n).re ∧ 0 ≤ (phaseProduct s n).im ∧
      0 ≤ (phaseProduct s n * (s + n)).re := by
  induction n with
  | zero => simp [phaseProduct, hr]
  | succ n ih =>
    rw [phaseProduct, prod_range_succ, Nat.cast_succ, ← add_assoc s]
    exact phaseProduct_step (P := phaseProduct s n) (w := s + n)
      (by simp; positivity) (by simpa using hi) ih.1 ih.2.1 ih.2.2

private lemma gammaSeq_phase (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    (GammaSeq (s + 1) n / GammaSeq (s + 1 / 2) n) ^ 2 =
      (n : ℂ) * phaseProduct s (n + 1) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcp : (n : ℂ) ^ (s + 1 / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero hn']
    exact Complex.exp_ne_zero _
  have he : ((n : ℂ) ^ (s + 1) * n.factorial) /
      ((n : ℂ) ^ (s + 1 / 2) * n.factorial) = (n : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
      show s + 1 = (1 : ℂ) / 2 + (s + 1 / 2) by ring, cpow_add _ _ hn', mul_div_cancel_right₀ _ hcp]
  unfold GammaSeq
  rw [div_div_div_comm, he, div_eq_mul_inv ((n : ℂ) ^ ((1 : ℂ) / 2)), inv_div,
    mul_pow, ← cpow_mul_ofNat, show (1 : ℂ) / 2 * 2 = 1 by norm_num, cpow_one,
    ← Finset.prod_div_distrib, ← Finset.prod_pow, phaseProduct]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [phaseFactor, add_right_comm s (1 / 2) (j : ℂ), add_right_comm s 1 (j : ℂ)]

theorem whH_sq_quadrant {z : ℂ} (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) :
    0 ≤ (whH z ^ 2).re ∧ 0 ≤ (whH z ^ 2).im := by
  let s := z / 2
  have hsr : 0 ≤ s.re := by simp [s]; positivity
  have hsi : 0 ≤ s.im := by simp [s]; positivity
  have hne : Gamma (s + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have ht : Tendsto (fun n : ℕ => (2 : ℂ) * ((n : ℂ) * phaseProduct s (n + 1))) atTop
      (𝓝 (whH z ^ 2)) := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]
    rw [whH, show 1 + z / 2 = s + 1 by dsimp [s]; ring,
      show (1 + z) / 2 = s + 1 / 2 by dsimp [s]; ring, mul_div_assoc, mul_pow, h2]
    refine (tendsto_const_nhds.mul (((GammaSeq_tendsto_Gamma (s + 1)).div
      (GammaSeq_tendsto_Gamma (s + 1 / 2)) hne).pow 2)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact congrArg ((2 : ℂ) * ·) (gammaSeq_phase s hn)
  constructor
  · refine ge_of_tendsto ((continuous_re.tendsto _).comp ht) (Eventually.of_forall fun n => ?_)
    have h := (phaseProduct_invariant hsr hsi (n + 1)).1
    simp only [Function.comp_apply, mul_re, mul_im, natCast_re, natCast_im, re_ofNat,
      im_ofNat, zero_mul, sub_zero, add_zero]
    positivity
  · refine ge_of_tendsto ((continuous_im.tendsto _).comp ht) (Eventually.of_forall fun n => ?_)
    have h := (phaseProduct_invariant hsr hsi (n + 1)).2.1
    simp only [Function.comp_apply, mul_re, mul_im, natCast_re, natCast_im, re_ofNat,
      im_ofNat, zero_mul, sub_zero, add_zero]
    positivity

/-- The imaginary-axis Gamma ratio lies on the fourth-quadrant unit arc. -/
theorem gammaRatio_quadrant {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (gammaRatio ((t : ℂ) * I)).re ∧ (gammaRatio ((t : ℂ) * I)).im ≤ 0 := by
  let H := whH ((t : ℂ) * I)
  have h : 0 ≤ (H ^ 2).re ∧ 0 ≤ (H ^ 2).im :=
    whH_sq_quadrant (by simp) (by simpa using ht)
  rw [gammaRatio_eq_whH, show -((t : ℂ) * I) = conj ((t : ℂ) * I) by simp, whH_conj]
  change 0 ≤ (conj H / H).re ∧ (conj H / H).im ≤ 0
  rw [sq, mul_re, mul_im] at h
  rw [div_re, div_im, conj_re, conj_im, ← add_div, ← sub_div, neg_mul, ← sub_eq_add_neg]
  exact ⟨div_nonneg h.1 (normSq_nonneg H), div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [h.2]) (normSq_nonneg H)⟩

theorem norm_sub_quadrant_center_le {z : ℂ} (hz : ‖z‖ = 1)
    (hr : 0 ≤ z.re) (hi : z.im ≤ 0) : ‖z - (1 - I) / 2‖ ≤ 1 / Real.sqrt 2 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have hd : 1 ≤ z.re - z.im := by
    rw [← sq_le_sq₀ zero_le_one (sub_nonneg.mpr (hi.trans hr))]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hi]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, normSq_apply, div_pow,
    Real.sq_sqrt (by norm_num)]
  simp only [sub_re, sub_im, div_ofNat_re, div_ofNat_im, one_re, one_im, I_re, I_im]
  nlinarith

/-- Disk bound with radius strictly less than one, valid all the way to t = 0. -/
theorem norm_gammaRatio_sub_center_le {t : ℝ} (ht : 0 ≤ t) :
    ‖gammaRatio ((t : ℂ) * I) - (1 - I) / 2‖ ≤ 1 / Real.sqrt 2 :=
  norm_sub_quadrant_center_le (norm_gammaRatio_imaginary t) (gammaRatio_quadrant ht).1
    (gammaRatio_quadrant ht).2

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
