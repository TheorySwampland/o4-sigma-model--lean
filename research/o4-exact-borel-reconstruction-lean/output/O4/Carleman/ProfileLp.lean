module

public import O4.Carleman.Weight
public import O4.Carleman.Profile
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing the scalar functions as holomorphic half-line data

The two complex variables are the dilation \(z\) and the actual ray
parameter \(\rho\), with \(\rho=u z\) in the small-coupling problem.
Holomorphy is proved along arbitrary analytic parameter curves. This
includes variation of either variable and variation of both together.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Real Topology ENNReal

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- Sufficient open conditions for the weighted functions. -/
structure Admissible (z ρ : ℂ) : Prop where
  hz : 0 < z.re
  hi : 0 < ρ.im
  hd : 2 * Real.log 2 * ‖ρ‖ < z.re / 2

/-- Decay remaining after the worst-case sector growth. -/
def decay (z ρ : ℂ) : ℝ := z.re - 4 * Real.log 2 * ‖ρ‖

theorem Admissible.decay_pos {z ρ : ℂ} (h : Admissible z ρ) : 0 < decay z ρ := by
  unfold decay
  linarith [h.hd]

theorem admissible_of_decay {z ρ : ℂ} (hi : 0 < ρ.im) (hd : 0 < decay z ρ) :
    Admissible z ρ := by
  have hx : 0 ≤ 4 * Real.log 2 * ‖ρ‖ := by positivity
  unfold decay at hd
  exact ⟨by linarith, hi, by linarith⟩

theorem damping_growth_le {d : ℝ} {z ρ : ℂ} (hd : d ≤ decay z ρ)
    {x : ℝ} (hx : 0 < x) :
    ‖attenuation z x‖ * Real.exp (2 * Real.log 2 * ‖ρ * (x : ℂ)‖) ≤
      Real.exp (-d * (x / 2)) := by
  rw [norm_attenuation, ← Real.exp_add, Real.exp_le_exp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hx.le]
  unfold decay at hd
  linarith only [mul_le_mul_of_nonneg_right hd hx.le]

theorem memLp_raw {p : ℝ≥0∞} (hp : p = 2 ∨ p = ∞) {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    MemLp (rawMoment z n) p μ := by
  rcases hp with rfl | rfl
  · exact memLp_rawMoment hz n
  · exact memLp_top_rawMoment hz n

def profileFn (g : ℂ → ℂ) (z ρ : ℂ) (x : ℝ) : ℂ :=
  attenuation z x * g (ρ * (x : ℂ))

def profileLp (p : ℝ≥0∞) (g : ℂ → ℂ) (z ρ : ℂ) : Lp ℂ p μ := by
  classical
  exact if h : MemLp (profileFn g z ρ) p μ then h.toLp _ else 0

variable {g : ℂ → ℂ} {c : ℕ → ℂ} {z ρ : ℂ} {p : ℝ≥0∞}

theorem HasProfile.measurable (hg : HasProfile g c) (hi : 0 < ρ.im) (z : ℂ) :
    AEStronglyMeasurable (profileFn g z ρ) μ := by
  have hc : ContinuousOn (profileFn g z ρ) (Ioi 0) := by
    intro x hx
    have hpos : 0 < (ρ * (x : ℂ)).im := by
      rw [Complex.im_mul_ofReal]
      exact mul_pos hi hx
    have h1 : ContinuousAt (attenuation z) x := by unfold attenuation; fun_prop
    have h2 : ContinuousAt (fun y : ℝ => ρ * (y : ℂ)) x := by fun_prop
    exact (h1.mul ((hg.analytic _ hpos).continuousAt.comp (f := fun y : ℝ => ρ * (y : ℂ)) h2)).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioi

theorem profileFn_bound {d δ A : ℝ} (hd : d ≤ decay z ρ) (hA : 0 < A)
    (ha : ρ.arg ∈ Icc δ (π-δ))
    (hb : ∀ t : ℂ, InUpperSector δ t → ‖g t‖ ≤ A * Real.exp (2 * Real.log 2 * ‖t‖))
    {x : ℝ} (hx : 0 < x) :
    ‖profileFn g z ρ x‖ ≤ A * ‖rawMoment (d : ℂ) 0 x‖ := by
  rw [profileFn, norm_mul, norm_rawMoment _ _ hx, Complex.ofReal_re, pow_zero, mul_one]
  refine (mul_le_mul_of_nonneg_left (hb _ (upper_scale ha hx)) (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (damping_growth_le hd hx) hA.le

theorem HasProfile.memLp (hg : HasProfile g c) (hp : p = 2 ∨ p = ∞) (h : Admissible z ρ) :
    MemLp (profileFn g z ρ) p μ := by
  obtain ⟨δ, hδ, hπ, ha⟩ := upper_sector_exists h.hi
  obtain ⟨A, hA, hb⟩ := hg.growth δ hδ hπ
  refine (memLp_raw hp (z := (decay z ρ : ℂ)) h.decay_pos 0).of_le_mul
    (c := A) (hg.measurable h.hi z) ?_
  exact ae_pos.mono fun _ hx => profileFn_bound le_rfl hA ha hb hx

theorem HasProfile.apply (hg : HasProfile g c) (hp : p = 2 ∨ p = ∞) (h : Admissible z ρ) :
    ⇑(profileLp p g z ρ) =ᵐ[μ] profileFn g z ρ := by
  rw [profileLp, dite_eq_left (hg.memLp hp h)]
  exact (hg.memLp hp h).coeFn_toLp

/-- Any analytic parameter curve through an admissible pair admits a common
closed angular sector and a strictly positive exponential decay rate locally. -/
theorem Admissible.local_bounds {Z P : ℂ → ℂ} {u : ℂ} (h : Admissible (Z u) (P u))
    (hZ : AnalyticAt ℂ Z u) (hP : AnalyticAt ℂ P u) :
    ∃ δ d r : ℝ, 0 < δ ∧ δ < π ∧ 0 < d ∧ 0 < r ∧
      ∀ w ∈ Metric.ball u r, (P w).arg ∈ Icc δ (π-δ) ∧ d ≤ decay (Z w) (P w) ∧
        AnalyticAt ℂ Z w ∧ AnalyticAt ℂ P w := by
  obtain ⟨δ, hδ, hπ, harg⟩ := upper_sector_exists h.hi
  let d := decay (Z u) (P u) / 2
  have hd : 0 < d := half_pos h.decay_pos
  have harg' : (P u).arg ∈ Ioo (δ/2) (π-δ/2) :=
    ⟨(half_lt_self hδ).trans_le harg.1, harg.2.trans_lt (by linarith)⟩
  have ha : ContinuousAt (fun w => (P w).arg) u :=
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inr h.hi.ne'))).comp hP.continuousAt
  have hc : ContinuousAt (fun w => decay (Z w) (P w)) u := by
    have hz := hZ.continuousAt
    have hp := hP.continuousAt
    unfold decay
    fun_prop
  have he : ∀ᶠ w in 𝓝 u, (P w).arg ∈ Icc (δ/2) (π-δ/2) ∧ d ≤ decay (Z w) (P w) ∧
      AnalyticAt ℂ Z w ∧ AnalyticAt ℂ P w := by
    filter_upwards [ha.eventually_mem (isOpen_Ioo.mem_nhds harg'),
      hc.eventually_mem (Ioi_mem_nhds (show d < decay (Z u) (P u) from half_lt_self h.decay_pos)),
      hZ.eventually_analyticAt, hP.eventually_analyticAt] with w h₁ h₂ h₃ h₄
    exact ⟨Ioo_subset_Icc_self h₁, le_of_lt h₂, h₃, h₄⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨δ/2, d, r, half_pos hδ, (half_lt_self hδ).trans hπ, hd, hr, fun _ hw => hsub hw⟩

theorem HasProfile.analyticAt_lp [Fact (1 ≤ p)] (hg : HasProfile g c) (hp : p = 2 ∨ p = ∞)
    {Z P : ℂ → ℂ} {u : ℂ} (h : Admissible (Z u) (P u)) (hZ : AnalyticAt ℂ Z u)
    (hP : AnalyticAt ℂ P u) :
    AnalyticAt ℂ (fun w => profileLp p g (Z w) (P w)) u := by
  obtain ⟨δ, d, r, hδ, hπ, hd, hr, hw⟩ := h.local_bounds hZ hP
  obtain ⟨A, hA, hb⟩ := hg.growth δ hδ hπ
  have hm := (memLp_raw hp (z := (d : ℂ)) hd 0).norm.const_mul A
  refine analyticAt_lp_of_bound (f := fun w => profileFn g (Z w) (P w)) hr hm ?_ ?_ ?_
  · intro w hw'
    obtain ⟨ha, hd', _⟩ := hw w hw'
    exact hg.apply hp (admissible_of_decay (im_pos_of_arg_mem hδ ha) (hd.trans_le hd'))
  · filter_upwards [ae_pos] with x hx w hw'
    obtain ⟨ha, _, hz, hρ⟩ := hw w hw'
    have hi : 0 < (P w * (x : ℂ)).im := by
      rw [Complex.im_mul_ofReal]
      exact mul_pos (im_pos_of_arg_mem hδ ha) hx
    have h1 : AnalyticAt ℂ (fun v => attenuation (Z v) x) w :=
      (hz.fun_neg.fun_mul analyticAt_const).cexp'
    have h2 : AnalyticAt ℂ (fun v => g (P v * (x : ℂ))) w :=
      (hg.analytic _ hi).comp_of_eq (hρ.fun_mul (analyticAt_const (v := (x : ℂ)))) rfl
    exact (h1.fun_mul h2).differentiableAt.differentiableWithinAt
  · filter_upwards [ae_pos] with x hx w hw'
    exact profileFn_bound (hw w hw').2.1 hA (hw w hw').1 hb hx

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
