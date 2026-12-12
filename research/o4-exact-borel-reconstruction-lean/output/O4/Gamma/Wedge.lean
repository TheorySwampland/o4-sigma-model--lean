module

public import O4.Gamma.Pole
public import O4.Gamma.Diagonal
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Finite subtraction of the principal parts

The local certificate uses an analytic numerator and an equality on a punctured
neighborhood. Values of a function at its poles play no role. A removable
singularity is allowed as a certificate with zero coefficient.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Filter Set
open scoped Topology

noncomputable section

/-- At c the function has at most a simple pole, with specified coefficient r. -/
def HasPoleNumerator (f : ℂ → ℂ) (c r : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c = r ∧
    ∀ᶠ z in 𝓝[≠] c, (z - c) * f z = g z

namespace HasPoleNumerator

variable {f g : ℂ → ℂ} {c r : ℂ}

theorem regular (ha : AnalyticAt ℂ f c) : HasPoleNumerator f c 0 :=
  ⟨fun z => (z - c) * f z, AnalyticAt.fun_mul (by fun_prop) ha,
    by simp, Eventually.of_forall fun _ => rfl⟩

theorem congr (hf : HasPoleNumerator f c r) (he : f =ᶠ[𝓝[≠] c] g) :
    HasPoleNumerator g c r := by
  obtain ⟨p, hp, hpc, h⟩ := hf
  exact ⟨p, hp, hpc, (h.and he).mono fun z hz => by rw [← hz.2, hz.1]⟩

theorem principal (c r : ℂ) :
    HasPoleNumerator (fun z => r * (z - c)⁻¹) c r := by
  refine ⟨fun _ => r, analyticAt_const, rfl, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ c)
  rw [mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hz), mul_one]

theorem mul_analytic (hf : HasPoleNumerator f c r) (hg : AnalyticAt ℂ g c) :
    HasPoleNumerator (fun z => f z * g z) c (r * g c) := by
  obtain ⟨p, hp, hpc, h⟩ := hf
  exact ⟨fun z => p z * g z, hp.fun_mul hg, congrArg (· * g c) hpc,
    h.mono fun z hz => by rw [← mul_assoc, hz]⟩

theorem analytic_mul (hf : HasPoleNumerator f c r) (hg : AnalyticAt ℂ g c) :
    HasPoleNumerator (fun z => g z * f z) c (g c * r) := by
  rw [mul_comm (g c)]
  exact (hf.mul_analytic hg).congr (Eventually.of_forall fun _ => mul_comm _ _)

theorem sub_analytic (hf : HasPoleNumerator f c r) (hg : AnalyticAt ℂ g c) :
    HasPoleNumerator (fun z => f z - g z) c r := by
  obtain ⟨p, hp, hpc, h⟩ := hf
  exact ⟨fun z => p z - (z - c) * g z, hp.fun_sub (AnalyticAt.fun_mul (by fun_prop) hg),
    by simp [hpc], h.mono fun z hz => by rw [mul_sub, hz]⟩

/-- Remove one principal part, using the divided difference at the center. -/
theorem remove (hf : HasPoleNumerator f c r) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ ∀ z ≠ c, g z = f z - r * (z - c)⁻¹ := by
  classical
  obtain ⟨p, hp, hpc, h⟩ := hf
  let q := Function.update (fun z => (z - c) * f z) c r
  have hq : AnalyticAt ℂ q c := by
    apply hp.congr
    filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
    rcases eq_or_ne z c with rfl | hne
    · simp [q, hpc]
    · rw [show q z = (z - c) * f z from Function.update_of_ne hne _ _, hz hne]
  refine ⟨dslope q c, hq.dslope c, fun z hz => ?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  have hd := sub_smul_dslope q c z
  rw [smul_eq_mul, show q z = (z - c) * f z from Function.update_of_ne hz _ _,
      show q c = r from Function.update_self _ _ _] at hd
  rw [hd, mul_sub, mul_left_comm (z - c) r, mul_inv_cancel₀ (sub_ne_zero.mpr hz), mul_one]

end HasPoleNumerator

/-- Simultaneous subtraction on a set U. Some listed poles may be outside U.
The enclosing disc may cross the real axis beyond the last enclosed pole. -/
theorem analytic_subtract_poles {ι : Type*} (S : Finset ι)
    (c r : ι → ℂ) (hc : Function.Injective c) (U : Set ℂ) (f : ℂ → ℂ)
    (ha : ∀ z ∈ U, (∀ i ∈ S, z ≠ c i) → AnalyticAt ℂ f z)
    (hp : ∀ i ∈ S, HasPoleNumerator f (c i) (r i)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧
      ∀ z : ℂ, (∀ i ∈ S, z ≠ c i) → f z = G z + ∑ i ∈ S, r i * (z - c i)⁻¹ := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f, fun z hz => ha z hz (by simp), fun z _ => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g, hgi, he⟩ := (hp i (Finset.mem_insert_self _ _)).remove
    let q := fun z => r i * (z - c i)⁻¹
    have hq : ∀ z ≠ c i, AnalyticAt ℂ q z :=
      fun z hz => AnalyticAt.fun_mul analyticAt_const
        (AnalyticAt.fun_inv (by fun_prop) (sub_ne_zero.mpr hz))
    have ha' : ∀ z ∈ U, (∀ j ∈ S, z ≠ c j) → AnalyticAt ℂ g z := by
      intro z hz h₀
      rcases eq_or_ne z (c i) with hzi | hzi
      · rwa [hzi]
      have h := ha z hz (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hzi
        · exact h₀ j hj)
      exact (h.fun_sub (hq z hzi)).congr
        ((eventually_ne_nhds hzi).mono fun w hw => (he w hw).symm)
    have hp' : ∀ j ∈ S, HasPoleNumerator g (c j) (r j) := by
      intro j hj
      have hji := hc.ne (show j ≠ i from fun h => hi (h ▸ hj))
      exact ((hp j (Finset.mem_insert_of_mem hj)).sub_analytic (hq (c j) hji)).congr
        ((eventually_ne_nhdsWithin hji).mono fun w hw => (he w hw).symm)
    obtain ⟨G, hG, hgf⟩ := ih g ha' hp'
    refine ⟨G, hG, fun z hz => ?_⟩
    have h := hgf z (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    rw [he z (hz i (Finset.mem_insert_self _ _))] at h
    rw [Finset.sum_insert hi, sub_eq_iff_eq_add.mp h]
    ring

theorem analyticAt_gammaRatio_right {z : ℂ} (hz : 0 < z.re)
    (he : ∀ j : ℕ, z ≠ 2 * ((j : ℂ) + 1)) : AnalyticAt ℂ gammaRatio z := by
  apply analyticAt_gammaRatio
  · apply Gamma_ne_zero
    intro j hj
    apply he j
    linear_combination -2 * hj
  · exact Gamma_ne_zero_of_re_pos (by simp; linarith)

theorem gammaRatio_hasPoleNumerator (j : ℕ) :
    HasPoleNumerator gammaRatio (2 * ((j : ℂ) + 1)) (residue (j + 1)) := by
  simpa only [HasPoleNumerator, Nat.cast_add, Nat.cast_one] using
    gammaRatio_pole (show 0 < j + 1 by omega)

theorem analyticAt_regularSource_right {z : ℂ} (hz : 0 < z.re)
    (he : ∀ j : ℕ, z ≠ 2 * ((j : ℂ) + 1)) : AnalyticAt ℂ regularSource z := by
  apply analyticAt_regularSource
  · apply Gamma_ne_zero
    intro j hj
    apply he j
    linear_combination -2 * hj
  · exact Gamma_ne_zero_of_re_pos (by simp; linarith)

theorem regularSource_hasPoleNumerator (j : ℕ) :
    HasPoleNumerator regularSource (2 * ((j : ℂ) + 1))
      (residue (j + 1) / (1 - 2 * ((j : ℂ) + 1))) := by
  let c := 2 * ((j : ℂ) + 1)
  have hc : c ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    simp [c] at he
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have ha : AnalyticAt ℂ (fun z => (1 - z)⁻¹) c :=
    AnalyticAt.fun_inv (by fun_prop) (sub_ne_zero.mpr hc.symm)
  simp only [div_eq_mul_inv]
  exact ((gammaRatio_hasPoleNumerator j).mul_analytic ha).congr
    ((eventually_ne_nhdsWithin hc).mono fun z hz => by
      rw [regularSource_eq_div hz, div_eq_mul_inv])

theorem diagonal_hasPoleNumerator :
    HasPoleNumerator (fun z => regularSource z / (1 - z)) 1 (-1) := by
  refine ⟨fun z => -regularSource z, analyticAt_regularSource_one.fun_neg, by simp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
  rw [← neg_sub z 1, div_neg, mul_neg, mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction

/-!
## Straight contour edges

All contour integrals below are ordinary oriented interval integrals. The
two logarithm primitives are kept distinct in order to track the orientation
of the jump without invoking a boundary distribution.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex MeasureTheory Set
open scoped Topology

noncomputable section

/-- Affine edge parameterized by a real variable on an oriented interval. -/
structure ContourEdge where
  offset : ℂ
  tangent : ℂ
  lo : ℝ
  hi : ℝ

namespace ContourEdge

variable (e : ContourEdge)

def point (t : ℝ) : ℂ := e.offset + e.tangent * t

def carrier : Set ℂ := e.point '' uIcc e.lo e.hi

def integral (f : ℂ → ℂ) : ℂ :=
  ∫ t in e.lo..e.hi, e.tangent * f (e.point t)

theorem continuous_point : Continuous e.point := by
  unfold point
  fun_prop

theorem compact_carrier : IsCompact e.carrier :=
  isCompact_uIcc.image e.continuous_point

theorem mem_carrier {t : ℝ} (ht : t ∈ uIcc e.lo e.hi) : e.point t ∈ e.carrier :=
  ⟨t, ht, rfl⟩

theorem integrable {f : ℂ → ℂ} (hf : ∀ z ∈ e.carrier, ContinuousAt f z) :
    IntervalIntegrable (fun t => e.tangent * f (e.point t)) volume e.lo e.hi := by
  apply ContinuousOn.intervalIntegrable
  exact fun t ht => (continuousAt_const.mul
    ((hf _ (e.mem_carrier ht)).comp e.continuous_point.continuousAt)).continuousWithinAt

/-- Evaluate a holomorphic primitive along an affine edge. -/
theorem integral_primitive {f g : ℂ → ℂ}
    (hc : ∀ z ∈ e.carrier, ContinuousAt f z)
    (hd : ∀ z ∈ e.carrier, HasDerivAt g (f z) z) :
    e.integral f = g (e.point e.hi) - g (e.point e.lo) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (e.point t))
    (f' := fun t => e.tangent * f (e.point t)) ?_ (e.integrable hc)
  intro t ht
  have hp := ((hasDerivAt_id' (t : ℂ)).const_mul e.tangent).const_add e.offset
  have h := (hd _ (e.mem_carrier ht)).comp (t : ℂ) hp
  simpa only [Function.comp_def, point, mul_one, mul_comm] using h.comp_ofReal

lemma continuousAt_inv_sub {z c : ℂ} (hz : z ≠ c) :
    ContinuousAt (fun w => (w - c)⁻¹) z :=
  (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz)

/-- Linearity on a sum of an analytic remainder and finitely many principal parts. -/
theorem integral_decompose {ι : Type*} (S : Finset ι) (c r : ι → ℂ)
    {f g : ℂ → ℂ} (hg : ∀ z ∈ e.carrier, ContinuousAt g z)
    (hc : ∀ z ∈ e.carrier, ∀ i ∈ S, z ≠ c i)
    (he : ∀ z ∈ e.carrier, f z = g z + ∑ i ∈ S, r i * (z - c i)⁻¹) :
    e.integral f =
      e.integral g + ∑ i ∈ S, r i * e.integral (fun z => (z - c i)⁻¹) := by
  let H := fun i (t : ℝ) => r i * (e.tangent * (e.point t - c i)⁻¹)
  have hi : ∀ i ∈ S, IntervalIntegrable (H i) volume e.lo e.hi := by
    intro i h
    exact (e.integrable (f := fun z => (z - c i)⁻¹)
      (fun z hz => continuousAt_inv_sub (hc z hz i h))).const_mul _
  have hi' : IntervalIntegrable (fun t => ∑ i ∈ S, H i t) volume e.lo e.hi := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum S hi
  calc
    e.integral f = ∫ t in e.lo..e.hi, e.tangent * g (e.point t) + ∑ i ∈ S, H i t := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [he _ (e.mem_carrier ht), mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [intervalIntegral.integral_add (e.integrable hg) hi', intervalIntegral.integral_finsetSum hi]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
        intervalIntegral.integral_const_mul (r i) _)

theorem integral_inv_sub_log {c : ℂ} (h : ∀ z ∈ e.carrier, z - c ∈ slitPlane) :
    e.integral (fun z => (z - c)⁻¹) =
      log (e.point e.hi - c) - log (e.point e.lo - c) := by
  refine e.integral_primitive (g := fun z => log (z - c))
    (fun z hz => continuousAt_inv_sub (sub_ne_zero.mp (slitPlane_ne_zero (h z hz)))) ?_
  exact fun z hz => by simpa only [one_div] using ((hasDerivAt_id' z).sub_const c).clog (h z hz)

theorem integral_inv_sub_log_neg {c : ℂ} (h : ∀ z ∈ e.carrier, c - z ∈ slitPlane) :
    e.integral (fun z => (z - c)⁻¹) =
      log (c - e.point e.hi) - log (c - e.point e.lo) := by
  refine e.integral_primitive (g := fun z => log (c - z))
    (fun z hz => continuousAt_inv_sub (sub_ne_zero.mp (slitPlane_ne_zero (h z hz))).symm) ?_
  intro z hz
  have hd := ((hasDerivAt_id' z).const_sub c).clog (h z hz)
  rwa [show (-1 : ℂ) / (c - z) = (z - c)⁻¹ by
    rw [← neg_sub z c, neg_div_neg_eq, one_div]] at hd

end ContourEdge

/-- Any compact contour in the open right half-plane fits into one open disc
tangent to the origin. The center may depend on the two truncations. -/
theorem exists_right_tangent_ball {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ z ∈ K, 0 < z.re) : ∃ L > (0 : ℝ), K ⊆ Metric.ball (L : ℂ) L := by
  have hcont : ContinuousOn (fun z : ℂ => ‖z‖ ^ 2 / z.re) K :=
    (continuous_norm.pow 2).continuousOn.div continuous_re.continuousOn
      (fun z hz => (h z hz).ne')
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  let L := max 1 M
  have hL : 0 < L := one_pos.trans_le (le_max_left _ _)
  refine ⟨L, hL, fun z hz => ?_⟩
  have hpos := h z hz
  have hb : ‖z‖ ^ 2 / z.re ≤ L :=
    (le_abs_self _).trans ((hM z hz).trans (le_max_right _ _))
  have h₂ : ‖z‖ ^ 2 < 2 * L * z.re := by
    exact ((div_le_iff₀ hpos).mp hb).trans_lt (mul_lt_mul_of_pos_right (by linarith) hpos)
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hL.le]
  rw [Complex.sq_norm, normSq_apply, sub_re, ofReal_re, sub_im, ofReal_im]
  rw [Complex.sq_norm, normSq_apply] at h₂
  nlinarith

theorem re_bounds_in_right_tangent_ball {L : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (L : ℂ) L) : 0 < z.re ∧ z.re < 2 * L := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h := abs_lt.mp ((abs_re_le_norm _).trans_lt hz)
  rw [sub_re, ofReal_re] at h
  constructor <;> linarith

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction

/-!
## Residue calculus on a truncated pair of rays

The two right-pointing rays are complex conjugates. A vertical edge at each
end makes a counterclockwise trapezoid. A tangent disc contains all edges
and stays in the open right half-plane. After subtracting principal parts,
a primitive on that disc reduces the regular contribution to endpoint values.
For a single real pole, two branches of log give its winding contribution.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Set Filter
open scoped Topology ComplexConjugate

noncomputable section

/-- The four edges run between parameters a and b on the rays v and its conjugate. -/
structure RayWedge where
  v : ℂ
  a : ℝ
  b : ℝ
  hre : 0 < v.re
  him : 0 < v.im
  ha : 0 < a
  hab : a ≤ b

namespace RayWedge

variable (w : RayWedge)

def lower : ContourEdge := ⟨0, conj w.v, w.a, w.b⟩
def upper : ContourEdge := ⟨0, w.v, w.a, w.b⟩
def cross (t : ℝ) : ContourEdge :=
  ⟨(w.v.re * t : ℝ), I, -(w.v.im * t), w.v.im * t⟩

def carrier : Set ℂ :=
  (w.lower.carrier ∪ w.upper.carrier) ∪ ((w.cross w.a).carrier ∪ (w.cross w.b).carrier)

/-- Positive orientation means lower ray minus upper ray. -/
def boundary (f : ℂ → ℂ) : ℂ :=
  w.lower.integral f - w.upper.integral f +
    (w.cross w.b).integral f - (w.cross w.a).integral f

theorem lower_subset : w.lower.carrier ⊆ w.carrier :=
  fun _ hz => Or.inl (Or.inl hz)

theorem upper_subset : w.upper.carrier ⊆ w.carrier :=
  fun _ hz => Or.inl (Or.inr hz)

theorem left_subset : (w.cross w.a).carrier ⊆ w.carrier :=
  fun _ hz => Or.inr (Or.inl hz)

theorem right_subset : (w.cross w.b).carrier ⊆ w.carrier :=
  fun _ hz => Or.inr (Or.inr hz)

theorem compact_carrier : IsCompact w.carrier :=
  (w.lower.compact_carrier.union w.upper.compact_carrier).union
    ((w.cross w.a).compact_carrier.union (w.cross w.b).compact_carrier)

theorem cross_begin (t : ℝ) :
    (w.cross t).point (w.cross t).lo = conj w.v * t := by
  apply Complex.ext <;> simp [cross, ContourEdge.point, neg_mul]

theorem cross_end (t : ℝ) :
    (w.cross t).point (w.cross t).hi = w.v * t := by
  apply Complex.ext <;> simp [cross, ContourEdge.point, neg_mul]

theorem cross_re {t : ℝ} {z : ℂ} (hz : z ∈ (w.cross t).carrier) :
    z.re = w.v.re * t := by
  obtain ⟨y, _, rfl⟩ := hz
  simp [cross, ContourEdge.point]

theorem lower_im {z : ℂ} (hz : z ∈ w.lower.carrier) : z.im < 0 := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht' := w.ha.trans_le ((uIcc_of_le w.hab ▸ (show t ∈ uIcc w.a w.b from ht) :
    t ∈ Icc w.a w.b).1)
  simp only [lower, ContourEdge.point, zero_add, im_mul_ofReal, conj_im, neg_mul]
  exact neg_neg_of_pos (mul_pos w.him ht')

theorem upper_im {z : ℂ} (hz : z ∈ w.upper.carrier) : 0 < z.im := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht' := w.ha.trans_le ((uIcc_of_le w.hab ▸ (show t ∈ uIcc w.a w.b from ht) :
    t ∈ Icc w.a w.b).1)
  simp only [upper, ContourEdge.point, zero_add, im_mul_ofReal]
  exact mul_pos w.him ht'

theorem carrier_re {z : ℂ} (hz : z ∈ w.carrier) : 0 < z.re := by
  rcases hz with (h | h) | (h | h)
  · obtain ⟨t, ht, rfl⟩ := h
    have ht' := w.ha.trans_le ((uIcc_of_le w.hab ▸ (show t ∈ uIcc w.a w.b from ht) :
      t ∈ Icc w.a w.b).1)
    simpa only [lower, ContourEdge.point, zero_add, re_mul_ofReal, conj_re] using mul_pos w.hre ht'
  · obtain ⟨t, ht, rfl⟩ := h
    have ht' := w.ha.trans_le ((uIcc_of_le w.hab ▸ (show t ∈ uIcc w.a w.b from ht) :
      t ∈ Icc w.a w.b).1)
    simpa only [upper, ContourEdge.point, zero_add, re_mul_ofReal] using mul_pos w.hre ht'
  · rw [w.cross_re h]; exact mul_pos w.hre w.ha
  · rw [w.cross_re h]; exact mul_pos w.hre (w.ha.trans_le w.hab)

/-- A positive real singularity to the right of the initial cap.
It may lie beyond the far cap, in which case it contributes zero. -/
def admissible (c : ℝ) : Prop := w.v.re * w.a < c ∧ w.v.re * w.b ≠ c

theorem avoids {c : ℝ} (hc : w.admissible c) {z : ℂ} (hz : z ∈ w.carrier) :
    z ≠ (c : ℂ) := by
  rintro rfl
  rcases hz with (h | h) | (h | h)
  · exact (w.lower_im h).ne (ofReal_im c)
  · exact (w.upper_im h).ne' (ofReal_im c)
  · exact hc.1.ne (w.cross_re h).symm
  · exact hc.2 (w.cross_re h).symm

/-- A primitive makes the four endpoint differences telescope. -/
theorem boundary_eq_zero {g : ℂ → ℂ} {L : ℝ}
    (hU : w.carrier ⊆ Metric.ball (L : ℂ) L)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (L : ℂ) L)) : w.boundary g = 0 := by
  obtain ⟨G, hG⟩ := hg.differentiableOn.isExactOn_ball
  have edge (e : ContourEdge) (he : e.carrier ⊆ w.carrier) :
      e.integral g = G (e.point e.hi) - G (e.point e.lo) :=
    e.integral_primitive (fun z hz => (hg _ (hU (he hz))).continuousAt)
      (fun z hz => hG _ (hU (he hz)))
  rw [boundary, edge _ w.lower_subset, edge _ w.upper_subset, edge _ w.right_subset,
    edge _ w.left_subset, cross_begin, cross_end, cross_begin, cross_end]
  simp only [lower, upper, ContourEdge.point, zero_add]
  ring

private lemma log_neg_above {z : ℂ} (h : 0 < z.im) :
    log (-z) = log z - Real.pi * I := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h, ofReal_sub]
  ring

private lemma log_neg_below {z : ℂ} (h : z.im < 0) :
    log (-z) = log z + Real.pi * I := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h, ofReal_add]
  ring

/-- Cauchy's kernel on the trapezoid. Only an enclosed pole forces a log-branch switch. -/
theorem boundary_principal {c : ℝ} (hc : w.admissible c) :
    w.boundary (fun z => (z - c)⁻¹) =
      if c < w.v.re * w.b then 2 * Real.pi * I else 0 := by
  have h₁ : ∀ z ∈ w.lower.carrier, (c : ℂ) - z ∈ slitPlane := by
    intro z hz
    exact mem_slitPlane_iff.mpr (Or.inr (by simpa using (w.lower_im hz).ne))
  have h₂ : ∀ z ∈ w.upper.carrier, (c : ℂ) - z ∈ slitPlane := by
    intro z hz
    exact mem_slitPlane_iff.mpr (Or.inr (by simpa using (w.upper_im hz).ne'))
  have h₃ : ∀ z ∈ (w.cross w.a).carrier, (c : ℂ) - z ∈ slitPlane := by
    intro z hz
    exact mem_slitPlane_iff.mpr (Or.inl (by rw [sub_re, ofReal_re, w.cross_re hz]; exact sub_pos.mpr hc.1))
  rw [boundary, w.lower.integral_inv_sub_log_neg h₁, w.upper.integral_inv_sub_log_neg h₂,
      (w.cross w.a).integral_inv_sub_log_neg h₃, cross_end, cross_begin]
  split_ifs with h
  · have h₄ : ∀ z ∈ (w.cross w.b).carrier, z - c ∈ slitPlane := by
      intro z hz
      exact mem_slitPlane_iff.mpr (Or.inl (by rw [sub_re, ofReal_re, w.cross_re hz]; exact sub_pos.mpr h))
    have hAbove : 0 < (w.v * w.b - (c : ℂ)).im := by
      simpa only [sub_im, ofReal_im, sub_zero, im_mul_ofReal] using
        mul_pos w.him (w.ha.trans_le w.hab)
    have hBelow : (conj w.v * w.b - (c : ℂ)).im < 0 := by
      simp only [sub_im, ofReal_im, sub_zero, im_mul_ofReal, conj_im, neg_mul]
      exact neg_neg_of_pos (mul_pos w.him (w.ha.trans_le w.hab))
    rw [(w.cross w.b).integral_inv_sub_log h₄, cross_end, cross_begin]
    simp only [lower, upper, ContourEdge.point, zero_add]
    rw [← neg_sub (conj w.v * (w.b : ℂ)) (c : ℂ),
        ← neg_sub (w.v * (w.b : ℂ)) (c : ℂ), log_neg_below hBelow, log_neg_above hAbove]
    ring
  · have h₄ : ∀ z ∈ (w.cross w.b).carrier, (c : ℂ) - z ∈ slitPlane := by
      intro z hz
      apply mem_slitPlane_iff.mpr
      left
      rw [sub_re, ofReal_re, w.cross_re hz]
      exact sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hc.2)
    rw [(w.cross w.b).integral_inv_sub_log_neg h₄, cross_end, cross_begin]
    simp only [lower, upper, ContourEdge.point, zero_add]
    ring

/-- A finite set of possible real poles suffices once the tangent disc is fixed. -/
theorem boundary_eq_sum {ι : Type*} (S : Finset ι) (c : ι → ℝ) (r : ι → ℂ)
    (hc : Function.Injective c) (hd : ∀ i ∈ S, w.admissible (c i))
    {L : ℝ} (hU : w.carrier ⊆ Metric.ball (L : ℂ) L) {f : ℂ → ℂ}
    (ha : ∀ z ∈ Metric.ball (L : ℂ) L, (∀ i ∈ S, z ≠ (c i : ℂ)) → AnalyticAt ℂ f z)
    (hp : ∀ i ∈ S, HasPoleNumerator f (c i) (r i)) :
    w.boundary f =
      2 * Real.pi * I * ∑ i ∈ S, if c i < w.v.re * w.b then r i else 0 := by
  obtain ⟨g, hg, he⟩ := analytic_subtract_poles S (fun i => (c i : ℂ)) r
    (fun _ _ h => hc (ofReal_inj.mp h)) _ f ha hp
  have hne : ∀ z ∈ w.carrier, ∀ i ∈ S, z ≠ (c i : ℂ) :=
    fun _ hz i hi => w.avoids (hd i hi) hz
  have edge (e : ContourEdge) (h : e.carrier ⊆ w.carrier) :
      e.integral f =
        e.integral g + ∑ i ∈ S, r i * e.integral (fun z => (z - (c i : ℂ))⁻¹) :=
    e.integral_decompose S (fun i => (c i : ℂ)) r
      (fun z hz => (hg _ (hU (h hz))).continuousAt)
      (fun z hz => hne z (h hz)) (fun z hz => he z (hne z (h hz)))
  calc
    _ = w.boundary g + ∑ i ∈ S, r i * w.boundary (fun z => (z - (c i : ℂ))⁻¹) := by
      unfold boundary
      rw [edge _ w.lower_subset, edge _ w.upper_subset, edge _ w.right_subset,
          edge _ w.left_subset]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    _ = _ := by
      rw [w.boundary_eq_zero hU hg, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [w.boundary_principal (hd i hi)]
      split_ifs <;> ring

end RayWedge
end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
