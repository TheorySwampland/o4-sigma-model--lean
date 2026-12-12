module

public import O4.Gamma.Wedge
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import O4.Gamma.Factor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# From a finite trapezoid to the infinite upper/lower jump

The nonzero real poles are the source at 1 and the internal labels 2,4,… .
The near cap shrinks to the origin through the open right half-plane, so the
integrand need not be analytic at the origin. The far cap always crosses the
axis at a positive odd integer greater than one.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology

noncomputable section

/-- The upward vertical cap at real part t Re v. -/
def verticalCap (v : ℂ) (t : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ y in -(v.im * t)..(v.im * t), I * f (↑(v.re * t) + I * (y : ℂ))

/-- The odd truncation abscissa for the residue series. -/
def oddCut (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1) + 1

/-- Distance parameter on the ray at the near cap. -/
def innerCut (v : ℂ) (n : ℕ) : ℝ := (oddCut n)⁻¹ / v.re

/-- Distance parameter on the ray at the far cap. -/
def outerCut (v : ℂ) (n : ℕ) : ℝ := oddCut n / v.re

theorem oddCut_gt_one (n : ℕ) : 1 < oddCut n := by
  unfold oddCut
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem oddCut_pos (n : ℕ) : 0 < oddCut n := one_pos.trans (oddCut_gt_one n)

theorem tendsto_oddCut : Tendsto oddCut atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_atTop_add_const_right _ _ (h.const_mul_atTop (by norm_num : (0 : ℝ) < 2))

theorem innerCut_pos {v : ℂ} (hr : 0 < v.re) (n : ℕ) :
    0 < innerCut v n := div_pos (inv_pos.mpr (oddCut_pos n)) hr

theorem outerCut_pos {v : ℂ} (hr : 0 < v.re) (n : ℕ) :
    0 < outerCut v n := div_pos (oddCut_pos n) hr

theorem innerCut_le_outerCut {v : ℂ} (hr : 0 < v.re) (n : ℕ) :
    innerCut v n ≤ outerCut v n := by
  have h := oddCut_gt_one n
  exact div_le_div_of_nonneg_right ((inv_lt_one_of_one_lt₀ h).trans h).le hr.le

theorem tendsto_innerCut {v : ℂ} (hr : 0 < v.re) :
    Tendsto (innerCut v) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (innerCut_pos hr)⟩
  change Tendsto (fun n => (oddCut n)⁻¹ / v.re) atTop (𝓝 0)
  simpa only [Function.comp_def, zero_div] using
    (tendsto_inv_atTop_zero.comp tendsto_oddCut).div_const v.re

theorem tendsto_outerCut {v : ℂ} (hr : 0 < v.re) : Tendsto (outerCut v) atTop atTop :=
  tendsto_oddCut.atTop_div_const hr

theorem cap_tendsto_zero_of_bound {ι : Type*} {l : Filter ι}
    {v : ℂ} (hi : 0 < v.im) {f : ℂ → ℂ} {t C : ι → ℝ}
    (ht : ∀ᶠ i in l, 0 ≤ t i)
    (hC : Tendsto (fun i => C i * t i) l (𝓝 0))
    (hf : ∀ᶠ i in l, ∀ y : ℝ, |y| ≤ v.im * t i →
      ‖f (↑(v.re * t i) + I * (y : ℂ))‖ ≤ C i) :
    Tendsto (fun i => verticalCap v (t i) f) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := hC.mul_const (2 * v.im)
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h
  filter_upwards [ht, hf] with i hi₀ hi₁
  have hm := mul_nonneg hi.le hi₀
  have hb : ∀ y ∈ uIoc (-(v.im * t i)) (v.im * t i),
      ‖I * f (↑(v.re * t i) + I * (y : ℂ))‖ ≤ C i := by
    intro y hy
    rw [uIoc_of_le (neg_le_self hm)] at hy
    rw [norm_mul, norm_I, one_mul]
    exact hi₁ y (abs_le.mpr ⟨hy.1.le, hy.2⟩)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (neg_le_self hm))]
  ring

private def jumpSite : ℕ → ℝ
  | 0 => 1
  | j + 1 => 2 * ((j : ℝ) + 1)

private def jumpMass (b : ℂ) (r : ℕ → ℂ) : ℕ → ℂ
  | 0 => b
  | j + 1 => r j

private lemma jumpSite_injective : Function.Injective jumpSite := by
  intro i j h
  cases i <;> cases j <;> simp only [jumpSite] at h
  · rfl
  · rename_i j
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · rename_i i
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · rename_i i j
    have : (i : ℝ) = j := by linarith
    exact congrArg Nat.succ (Nat.cast_injective this)

private lemma jumpSite_one_le (j : ℕ) : 1 ≤ jumpSite j := by
  cases j with
  | zero => exact le_rfl
  | succ j => simp only [jumpSite]; linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma jumpSite_ne (n j : ℕ) : oddCut n ≠ jumpSite j := by
  cases j with
  | zero => exact (oddCut_gt_one n).ne'
  | succ j =>
    simp only [oddCut, jumpSite]
    exact_mod_cast (show 2 * (n + 1) + 1 ≠ 2 * (j + 1) by omega)

private lemma jumpSite_lt_iff (n j : ℕ) : jumpSite j < oddCut n ↔ j < n + 2 := by
  cases j with
  | zero => exact iff_of_true (oddCut_gt_one n) (by omega)
  | succ j =>
    simp only [oddCut, jumpSite]
    exact_mod_cast (show 2 * (j + 1) < 2 * (n + 1) + 1 ↔ j + 1 < n + 2 by omega)

private lemma jumpMass_sum (b : ℂ) (r : ℕ → ℂ) (m n : ℕ) (h : n + 2 ≤ m) :
    (∑ i ∈ Finset.range m, if jumpSite i < oddCut n then jumpMass b r i else 0) =
      b + ∑ j ∈ Finset.range (n + 1), r j := by
  have hS : (Finset.range m).filter (fun i => jumpSite i < oddCut n) =
      Finset.range (n + 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, jumpSite_lt_iff]
    omega
  rw [← Finset.sum_filter, hS, Finset.sum_range_succ', add_comm]
  rfl

/-- The lower and upper sides are traversed with the same positive parameter.
The two vertical edges are retained explicitly. -/
theorem cappedJump {f : ℂ → ℂ} {v b : ℂ} {r : ℕ → ℂ}
    (hr : 0 < v.re) (hi : 0 < v.im)
    (ha : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
      (∀ j : ℕ, z ≠ 2 * ((j : ℂ) + 1)) → AnalyticAt ℂ f z)
    (h₁ : HasPoleNumerator f 1 b)
    (hp : ∀ j : ℕ, HasPoleNumerator f (2 * ((j : ℂ) + 1)) (r j)) (n : ℕ) :
    (∫ t in innerCut v n..outerCut v n, conj v * f (conj v * (t : ℂ))) -
      (∫ t in innerCut v n..outerCut v n, v * f (v * (t : ℂ))) +
      verticalCap v (outerCut v n) f - verticalCap v (innerCut v n) f =
      2 * Real.pi * I * (b + ∑ j ∈ Finset.range (n + 1), r j) := by
  let W : RayWedge := ⟨v, innerCut v n, outerCut v n, hr, hi, innerCut_pos hr n,
    innerCut_le_outerCut hr n⟩
  have hleft : W.v.re * W.a < 1 := by
    change v.re * ((oddCut n)⁻¹ / v.re) < 1
    rw [mul_div_cancel₀ _ hr.ne']
    exact inv_lt_one_of_one_lt₀ (oddCut_gt_one n)
  have hright : W.v.re * W.b = oddCut n := mul_div_cancel₀ _ hr.ne'
  obtain ⟨L, _, hball⟩ := exists_right_tangent_ball W.compact_carrier
    (fun _ hz => W.carrier_re hz)
  obtain ⟨m, hm⟩ := exists_nat_gt (max L ((n : ℝ) + 2))
  have hLm := (le_max_left _ _).trans_lt hm
  have hnm : n + 2 ≤ m := by exact_mod_cast ((le_max_right _ _).trans_lt hm).le
  have hgood : ∀ i ∈ Finset.range m, W.admissible (jumpSite i) := by
    intro i _
    exact ⟨hleft.trans_le (jumpSite_one_le i), by rw [hright]; exact jumpSite_ne n i⟩
  have hdiff : ∀ z ∈ Metric.ball (L : ℂ) L,
      (∀ i ∈ Finset.range m, z ≠ (jumpSite i : ℂ)) → AnalyticAt ℂ f z := by
    intro z hz hne
    obtain ⟨hz₁, hz₂⟩ := re_bounds_in_right_tangent_ball hz
    refine ha z hz₁ ?_ ?_
    · simpa only [jumpSite, ofReal_one] using hne 0 (Finset.mem_range.mpr (by omega))
    · intro j hj
      have hjm : j + 1 < m := by
        rw [hj] at hz₂
        simp at hz₂
        exact_mod_cast (show (j : ℝ) + 1 < m by linarith)
      exact hne (j + 1) (Finset.mem_range.mpr hjm) (by simpa [jumpSite] using hj)
  have hp' : ∀ i ∈ Finset.range m,
      HasPoleNumerator f (jumpSite i) (jumpMass b r i) := by
    intro i _
    cases i with
    | zero => simpa only [jumpSite, jumpMass, ofReal_one] using h₁
    | succ j => simpa [jumpSite, jumpMass] using hp j
  have h := W.boundary_eq_sum (Finset.range m) jumpSite (jumpMass b r)
    jumpSite_injective hgood hball hdiff hp'
  rw [hright, jumpMass_sum b r m n hnm] at h
  simpa only [RayWedge.boundary, RayWedge.lower, RayWedge.upper, RayWedge.cross,
    ContourEdge.integral, ContourEdge.point, zero_add, verticalCap, W] using h

private theorem tendsto_two_cut {g : ℝ → ℂ} {v : ℂ}
    (hr : 0 < v.re) (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    Tendsto (fun n => ∫ t in innerCut v n..outerCut v n, g t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
  have ha : Tendsto (innerCut v) atTop (𝓝 0) :=
    (tendsto_innerCut hr).mono_right nhdsWithin_le_nhds
  have hc : AECover (volume.restrict (Ioi (0 : ℝ))) atTop
      (fun n => Ioc (innerCut v n) (outerCut v n)) :=
    (aecover_Ioi_of_Ioi ha).inter (aecover_Iic (tendsto_outerCut hr))
  refine (hc.integral_tendsto_of_countably_generated hg).congr (fun n => ?_)
  have hsub : Ioc (innerCut v n) (outerCut v n) ⊆ Ioi (0 : ℝ) :=
    fun _ ht => (innerCut_pos hr n).trans ht.1
  rw [intervalIntegral.integral_of_le (innerCut_le_outerCut hr n),
    Measure.restrict_restrict_of_subset hsub]

/-- Infinite jump with the orientation fixed by counterclockwise traversal.
Both actual ray integrals are required, and summability is in the pole label. -/
theorem upperLowerJump {f : ℂ → ℂ} {v b : ℂ} {r : ℕ → ℂ}
    (hr : 0 < v.re) (hi : 0 < v.im)
    (ha : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
      (∀ j : ℕ, z ≠ 2 * ((j : ℂ) + 1)) → AnalyticAt ℂ f z)
    (h₁ : HasPoleNumerator f 1 b)
    (hp : ∀ j : ℕ, HasPoleNumerator f (2 * ((j : ℂ) + 1)) (r j))
    (hl : IntegrableOn (fun t : ℝ => conj v * f (conj v * (t : ℂ))) (Ioi 0))
    (hu : IntegrableOn (fun t : ℝ => v * f (v * (t : ℂ))) (Ioi 0))
    (hnear : Tendsto (fun t : ℝ => verticalCap v t f) (𝓝[>] 0) (𝓝 0))
    (hfar : Tendsto (fun n : ℕ => verticalCap v (outerCut v n) f) atTop (𝓝 0))
    (hs : Summable r) :
    (∫ t in Ioi (0 : ℝ), conj v * f (conj v * (t : ℂ))) -
      (∫ t in Ioi (0 : ℝ), v * f (v * (t : ℂ))) =
      2 * Real.pi * I * (b + ∑' j : ℕ, r j) := by
  have hcut := (((tendsto_two_cut hr hl).sub (tendsto_two_cut hr hu)).add hfar).sub
    (hnear.comp (tendsto_innerCut hr))
  have hsum : Tendsto (fun n : ℕ => 2 * (Real.pi : ℂ) * I *
      (b + ∑ j ∈ Finset.range (n + 1), r j)) atTop (𝓝 (2 * Real.pi * I * (b + ∑' j, r j))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add
      (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
  simpa only [add_zero, sub_zero] using tendsto_nhds_unique_of_eventuallyEq hcut hsum
    (Eventually.of_forall (cappedJump hr hi ha h₁ hp))

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction

/-!
## Bounds at the two vertical caps

On Re z = 1 the two conjugate Gamma pairs cancel in absolute value. The
two-step recurrence then costs at most ‖z+2‖/‖z‖. This proves a uniform
polynomial bound on every far vertical side without estimates near a pole.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Filter Set
open scoped ComplexConjugate Topology

noncomputable section

/-- The boundary line through the first zero, including that zero. -/
theorem norm_gammaRatio_one_add_imaginary (y : ℝ) :
    ‖gammaRatio (1 + I * (y : ℂ))‖ ≤ 1 := by
  let w := I * (y : ℂ) / 2
  let u := (1 : ℂ) / 2 + w
  let v := 1 + w
  have hw : w.re = 0 := by simp [w]
  have hu : u ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num [u, hw] at h'
  have hc : conj w = -w := by simp [w, map_ofNat, neg_div]
  have h₁ : 1 - (1 + I * (y : ℂ)) / 2 = conj u := by
    simp only [u, map_add, map_div₀, map_one, map_ofNat, hc]
    dsimp only [w]
    ring
  have h₂ : (1 + (1 + I * (y : ℂ))) / 2 = v := by dsimp [v, w]; ring
  have h₃ : 1 + (1 + I * (y : ℂ)) / 2 = u + 1 := by dsimp [u, w]; ring
  have h₄ : (1 - (1 + I * (y : ℂ))) / 2 = -w := by dsimp [w]; ring
  have h₅ : -w + 1 = conj v := by simp only [v, map_add, map_one, hc]; ring
  have hwu : ‖w‖ ≤ ‖u‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [u, add_re, add_im, hw, div_ofNat_re, div_ofNat_im, one_re, one_im]
    nlinarith
  rw [gammaRatio, h₁, h₂, h₃, h₄, Gamma_conj, Gamma_add_one _ hu, div_eq_mul_inv,
      mul_inv, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-w), h₅, Gamma_conj]
  simp only [norm_mul, norm_conj, norm_inv, norm_neg, mul_inv]
  calc
    _ = (‖w‖ * ‖u‖⁻¹) * ((‖Gamma u‖ * ‖Gamma u‖⁻¹) * (‖Gamma v‖ * ‖Gamma v‖⁻¹)) := by ring
    _ ≤ 1 := by
      refine (mul_le_of_le_one_left (by positivity)
        (mul_inv_le_one_of_le₀ hwu (norm_nonneg _))).trans ?_
      exact (mul_le_of_le_one_left (by positivity) mul_inv_le_one).trans mul_inv_le_one

/-- One shift propagates the estimate without dividing by a possibly vanishing quotient. -/
lemma norm_gammaRatio_shift_le {z : ℂ} (hz : 0 < z.re) (h : ‖gammaRatio z‖ ≤ ‖z‖) :
    ‖gammaRatio (z + 2)‖ ≤ ‖z + 2‖ := by
  have hz₀ : z ≠ 0 := fun he => hz.ne' (by simp [he])
  have hz₂ : z + 2 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    linarith
  have he := congrArg norm (gammaRatio_shift_mul (by linarith : -1 < z.re) hz₀)
  simp only [norm_mul, norm_pow] at he
  have hm : ‖z + 1‖ ^ 2 ≤ ‖z + 2‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, one_re, one_im, re_ofNat, im_ofNat]
    nlinarith
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hz₀) (norm_pos_iff.mpr hz₂))
  rw [he]
  exact (mul_le_mul hm h (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem norm_gammaRatio_odd_vertical (n : ℕ) (y : ℝ) :
    ‖gammaRatio ((2 * (n : ℂ) + 1) + I * y)‖ ≤ ‖(2 * (n : ℂ) + 1) + I * y‖ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_add]
    refine (norm_gammaRatio_one_add_imaginary y).trans ?_
    simpa using re_le_norm (1 + I * (y : ℂ))
  | succ n ih =>
    rw [Nat.cast_succ, show 2 * ((n : ℂ) + 1) + 1 + I * y =
      (2 * (n : ℂ) + 1 + I * y) + 2 by ring]
    exact norm_gammaRatio_shift_le (by simp; positivity) ih

theorem norm_gammaRatio_oddCut (n : ℕ) (y : ℝ) :
    ‖gammaRatio ((oddCut n : ℂ) + I * y)‖ ≤ ‖(oddCut n : ℂ) + I * y‖ := by
  simpa only [oddCut, Nat.cast_add, Nat.cast_one, ofReal_add, ofReal_mul, ofReal_natCast,
    ofReal_ofNat, ofReal_one] using norm_gammaRatio_odd_vertical (n + 1) y

theorem norm_cap_point_le {v : ℂ} (hr : 0 < v.re) {t y : ℝ} (ht : 0 ≤ t)
    (hy : |y| ≤ v.im * t) :
    ‖((v.re * t : ℝ) : ℂ) + I * y‖ ≤ (v.re + v.im) * t := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_real, Real.norm_of_nonneg (mul_nonneg hr.le ht), norm_mul, norm_I, one_mul,
    norm_real, Real.norm_eq_abs, add_mul]
  exact add_le_add le_rfl hy

/-- For the near cap, continuity only from inside the right half-plane is sufficient. -/
theorem verticalCap_near {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    {f : ℂ → ℂ} (hf : ContinuousWithinAt f {z : ℂ | 0 < z.re} 0) :
    Tendsto (fun t : ℝ => verticalCap v t f) (𝓝[>] 0) (𝓝 0) := by
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hf.norm.eventually (eventually_lt_nhds (lt_add_one ‖f 0‖))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hh : Tendsto (fun t : ℝ => (v.re + v.im) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h₀.const_mul (v.re + v.im)
  refine cap_tendsto_zero_of_bound (t := fun t => t) (C := fun _ => ‖f 0‖ + 1) hi
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using ht.le)
    (by simpa only [mul_zero] using h₀.const_mul (‖f 0‖ + 1)) ?_
  filter_upwards [hh.eventually (eventually_lt_nhds hε), self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  intro y hy
  have hp : 0 < (((v.re * t : ℝ) : ℂ) + I * y).re := by simpa using mul_pos hr ht'
  have hm : ((v.re * t : ℝ) : ℂ) + I * y ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_cap_point_le hr ht'.le hy).trans_lt ht
  exact le_of_lt (hb ⟨hm, hp⟩)

/-- Far-cap criterion suited to the Gamma quotient times a bounded analytic weight. -/
theorem verticalCap_far {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    {f : ℂ → ℂ} {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hf : ∀ n : ℕ, ∀ y : ℝ, |y| ≤ v.im * outerCut v n →
      ‖f ((oddCut n : ℂ) + I * y)‖ ≤ C * Real.exp (-A * oddCut n) * ‖(oddCut n : ℂ) + I * y‖) :
    Tendsto (fun n => verticalCap v (outerCut v n) f) atTop (𝓝 0) := by
  let B := fun n => C * Real.exp (-A * oddCut n) * ((v.re + v.im) * outerCut v n)
  have hlim : Tendsto (fun n => B n * outerCut v n) atTop (𝓝 0) := by
    have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_oddCut.const_mul_atTop hA)).const_mul (C * (v.re + v.im) / (A * v.re) ^ 2)
    rw [mul_zero] at he
    refine he.congr (fun n => ?_)
    dsimp [B, outerCut]
    rw [neg_mul]
    field_simp
  refine cap_tendsto_zero_of_bound (C := B) hi (Eventually.of_forall fun n =>
    (outerCut_pos hr n).le) hlim (Eventually.of_forall fun n => ?_)
  intro y hy
  have he : v.re * outerCut v n = oddCut n := mul_div_cancel₀ _ hr.ne'
  have hnorm := norm_cap_point_le hr (outerCut_pos hr n).le hy
  rw [he] at hnorm ⊢
  exact (hf n y hy).trans (mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg hC (Real.exp_pos _).le))

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
