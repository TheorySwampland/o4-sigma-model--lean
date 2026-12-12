module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holomorphy in \(L^p\) under a common local majorant

Two applications of Schwarz's lemma give a pointwise quadratic remainder.
This also controls the essential supremum norm. The representatives at
different parameter values may have different exceptional sets.
-/

@[expose] public section

open MeasureTheory Filter Set Asymptotics Metric
open scoped Topology ENNReal

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {z : ℂ} {r C : ℝ}

omit [CompleteSpace E] in
private theorem mapsTo_double {f : ℂ → E} (hr : 0 < r)
    (hb : ∀ w ∈ ball z r, ‖f w‖ ≤ C) :
    MapsTo f (ball z r) (closedBall (f z) (2*C)) := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm_sub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb w hw) (hb z (mem_ball_self hr)))

/-- Local linear and quadratic bounds, with constants independent of the function. -/
theorem schwarz_remainder {f : ℂ → E} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball z r)) (hb : ∀ w ∈ ball z r, ‖f w‖ ≤ C) :
    ‖deriv f z‖ ≤ (2 / r) * C ∧
      ∀ w ∈ ball z r, ‖f w - f z - (w-z) • deriv f z‖ ≤
        (4 / r ^ 2 * ‖w-z‖ ^ 2) * C := by
  have hm := mapsTo_double hr hb
  have hs : ∀ w ∈ ball z r, ‖dslope f z w‖ ≤ 2*C/r :=
    fun _ hw => Complex.norm_dslope_le_div_of_mapsTo_ball hd hm hw
  refine ⟨(Complex.norm_deriv_le_div_of_mapsTo_ball hd hm hr).trans_eq (by ring), ?_⟩
  intro w hw
  have hd' := (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).2 hd
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd' (mapsTo_double hr hs) hw
  rw [dist_eq_norm_sub, dist_eq_norm_sub] at h
  calc
    _ = ‖(w-z) • (dslope f z w - dslope f z z)‖ := by
      rw [smul_sub, sub_smul_dslope, dslope_same]
    _ ≤ ‖w-z‖ * (2 * (2*C/r) / r * ‖w-z‖) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ℂ → Lp E p ν} {f : ℂ → α → E} {g : α → ℝ}

omit [CompleteSpace E] [Fact (1 ≤ p)] in
/-- Measurability of derivatives in the parameter follows from the individual
representative equalities. No joint measurability hypothesis is needed. -/
theorem measurable_deriv_lp (hr : 0 < r)
    (heq : ∀ w ∈ ball z r, ∀ᵐ x ∂ν, F w x = f w x)
    (hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun w => f w x) (ball z r)) :
    AEStronglyMeasurable (fun x => deriv (fun w => f w x) z) ν := by
  classical
  have hm (w : ℂ) (hw : w ∈ ball z r) : AEStronglyMeasurable (f w) ν :=
    (Lp.aestronglyMeasurable (F w)).congr (heq w hw)
  let S : ℂ → α → E := fun w =>
    if w ∈ ball z r then (w-z)⁻¹ • (f w - f z) else 0
  have hs (w : ℂ) : AEStronglyMeasurable (S w) ν := by
    unfold S
    split
    · rename_i hw
      exact ((hm w hw).sub (hm z (mem_ball_self hr))).const_smul _
    · exact aestronglyMeasurable_const
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) hs
  filter_upwards [hd] with x hx
  apply (hasDerivAt_iff_tendsto_slope.mp
    (hx.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)] with w hw
  simp only [slope_def_module, S, ite_eq_left hw, Pi.smul_apply, Pi.sub_apply]

theorem differentiableAt_lp_of_bound (hr : 0 < r) (hg : MemLp g p ν)
    (heq : ∀ w ∈ ball z r, ∀ᵐ x ∂ν, F w x = f w x)
    (hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun w => f w x) (ball z r))
    (hb : ∀ᵐ x ∂ν, ∀ w ∈ ball z r, ‖f w x‖ ≤ g x) :
    DifferentiableAt ℂ F z := by
  let d : α → E := fun x => deriv (fun w => f w x) z
  have hD : MemLp d p ν := by
    refine hg.of_le_mul (c := 2 / r) (measurable_deriv_lp hr heq hd) ?_
    filter_upwards [hd, hb] with x hx hx'
    exact (schwarz_remainder hr hx hx').1.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  suffices hh : HasDerivAt F (hD.toLp d) z from hh.differentiableAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (IsBigO.of_bound (4 / r ^ 2 * ‖hg.toLp g‖) ?_).trans_isLittleO
    (isLittleO_pow_id (by decide : (1 : ℕ) < 2))
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with u hu
  have hw : z + u ∈ ball z r := by simpa [mem_ball, dist_eq_norm_sub] using hu
  change ‖F (z + u) - F z - u • hD.toLp d‖ ≤ 4 / r ^ 2 * ‖hg.toLp g‖ * ‖u ^ 2‖
  rw [norm_pow, mul_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hd, hb, heq (z+u) hw, heq z (mem_ball_self hr), hg.coeFn_toLp, hD.coeFn_toLp,
    Lp.coeFn_sub (F (z+u) - F z) (u • hD.toLp d), Lp.coeFn_sub (F (z+u)) (F z),
    Lp.coeFn_smul u (hD.toLp d)] with x hx hx' hwu hwz hg' hd' h1 h2 h3
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, hd', hg', hwu, hwz]
  have h := (schwarz_remainder hr hx hx').2 (z+u) hw
  rw [add_sub_cancel_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

/-- Pointwise holomorphy with one local \(L^p\) majorant implies holomorphy
of the equivalence classes in the \(L^p\) norm, including \(p=∞\). -/
theorem analyticAt_lp_of_bound (hr : 0 < r) (hg : MemLp g p ν)
    (heq : ∀ w ∈ ball z r, ∀ᵐ x ∂ν, F w x = f w x)
    (hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun w => f w x) (ball z r))
    (hb : ∀ᵐ x ∂ν, ∀ w ∈ ball z r, ‖f w x‖ ≤ g x) :
    AnalyticAt ℂ F z := by
  have h : DifferentiableOn ℂ F (ball z r) := by
    intro w hw
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    exact (differentiableAt_lp_of_bound hs hg (fun u hu => heq u (hsub hu))
      (hd.mono fun _ hx => hx.mono hsub)
      (hb.mono fun _ hx => fun u hu => hx u (hsub hu))).differentiableWithinAt
  exact h.analyticAt (ball_mem_nhds _ hr)

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
