module

public import ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Definition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Uniqueness for the Atlas upper-lateral prescription

The germ fixes the continuation even on the ray itself. Agreement of the two
improper integrals in a single common direction then determines the function
on the entire physical interval. No growth estimate on the branches is needed.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Set Filter
open scoped Topology
noncomputable section

/-- Physical interval in the *fixed* coupling scheme. -/
def physicalInterval : Set ℝ := Ioo 0 (2 * Real.log 2)⁻¹

lemma physicalEndpoint_pos : 0 < (2 * Real.log 2)⁻¹ :=
  inv_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

lemma coupling_mem {B : ℝ} (hB : 0 < B) : coupling B ∈ physicalInterval := by
  have hp : 0 < 2 * Real.log 2 := inv_pos.mp physicalEndpoint_pos
  exact ⟨inv_pos.mpr (by linarith), inv_strictAnti₀ hp (by linarith)⟩

lemma nu_mem {B : ℝ} (hB : 0 < B) : nu B ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

/-- Every witness for a prescribed germ agrees at all nonnegative arclengths. -/
theorem IsBorelBranch.eq_on_ray {F : PowerSeries ℂ} {θ : ℝ} {f g : ℂ → ℂ}
    (hf : IsBorelBranch F θ f) (hg : IsBorelBranch F θ g)
    {t : ℝ} (ht : 0 ≤ t) : f (ray θ t) = g (ray θ t) := by
  obtain ⟨⟨r, hr, hf0⟩, hfa⟩ := hf
  obtain ⟨⟨s, hs, hg0⟩, hga⟩ := hg
  have he : f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr hs)] with z hz
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hz
    exact (hf0 z hz.1).unique (hg0 z hz.2)
  let U := ray θ '' Ici (0 : ℝ)
  have ha : AnalyticOnNhd ℂ f U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfa x hx
  have hb : AnalyticOnNhd ℂ g U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hga x hx
  have hc : Continuous (ray θ) := continuous_const.mul Complex.continuous_ofReal
  have hU : IsPreconnected U := isPreconnected_Ici.image _ hc.continuousOn
  have h0 : (0 : ℂ) ∈ U := ⟨0, le_rfl, by simp [ray]⟩
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb hU h0 he ⟨t, ht, rfl⟩

/-- The initial positive interval can depend on the direction and on each witness. -/
theorem IsUpperSum.eq_on_physical {F : PowerSeries ℂ} {s t : ℝ → ℂ}
    (hs : IsUpperSum F s) (ht : IsUpperSum F t) : EqOn s t physicalInterval := by
  obtain ⟨hsa, δ, hδ, hsθ⟩ := hs
  obtain ⟨hta, η, hη, htθ⟩ := ht
  obtain ⟨θ, hθ0, hθ⟩ := exists_between (lt_min hδ.1 hη.1)
  obtain ⟨f, hf, a, ha, hfs⟩ := hsθ θ ⟨hθ0, lt_of_lt_of_le hθ (min_le_left _ _)⟩
  obtain ⟨g, hg, b, hb, hgt⟩ := htθ θ ⟨hθ0, lt_of_lt_of_le hθ (min_le_right _ _)⟩
  obtain ⟨x, hx, hxr⟩ := exists_between (lt_min (lt_min ha hb) physicalEndpoint_pos)
  have hx' := lt_min_iff.mp hxr
  have hs' : AnalyticOnNhd ℝ s physicalInterval := hsa
  have ht' : AnalyticOnNhd ℝ t physicalInterval := hta
  refine hs'.eqOn_of_preconnected_of_eventuallyEq ht' isPreconnected_Ioo
    (show x ∈ physicalInterval from ⟨hx, hx'.2⟩) ?_
  filter_upwards [Ioo_mem_nhds hx hx'.1] with v hv
  have hsv := hfs v ⟨hv.1, (lt_min_iff.mp hv.2).1⟩
  have htv := hgt v ⟨hv.1, (lt_min_iff.mp hv.2).2⟩
  refine tendsto_nhds_unique hsv (htv.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hR] at hu
  simp only [hg.eq_on_ray hf hu.1]

theorem IsUpperSum.eq_at_coupling {F : PowerSeries ℂ} {s t : ℝ → ℂ}
    (hs : IsUpperSum F s) (ht : IsUpperSum F t) {B : ℝ} (hB : 0 < B) :
    s (coupling B) = t (coupling B) := hs.eq_on_physical ht (coupling_mem hB)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
