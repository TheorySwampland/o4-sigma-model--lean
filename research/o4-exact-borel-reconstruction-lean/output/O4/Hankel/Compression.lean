module

public import O4.Bethe.Plancherel
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Excluding an eigenvalue by analytic continuation past the compression edge

Suppose an output on the positive half-line is the restriction of a
real-analytic function on a slightly longer interval. Suppose even the
longer restriction has L² norm bounded by the input norm. Equality on the
shorter interval forces vanishing on an open interval on the left. This
argument only needs the full-line contraction and local analyticity.
In the shifted Hankel representation the extra length is supplied by B > 0.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

abbrev HalfLine := Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))

/-- A contractive extension strictly to the left of the compression endpoint. -/
def Extends (X : HalfLine →L[ℂ] HalfLine) (b : ℝ) : Prop :=
  ∀ f : HalfLine, ∃ g : ℝ → ℂ,
    AnalyticOnNhd ℝ g (Ioi b) ∧
    ⇑(X f) =ᵐ[volume.restrict (Ioi 0)] g ∧
    IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (Ioi b) ∧
    (∫ x in Ioi b, ‖g x‖ ^ 2) ≤ ‖f‖ ^ 2

/-- Local equality of norm under compression forces the entire extension to vanish. -/
theorem zero_of_integral_eq {b : ℝ} (hb : b < 0) {g : ℝ → ℂ}
    (ha : AnalyticOnNhd ℝ g (Ioi b))
    (hi : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (Ioi b))
    (he : (∫ x in Ioi b, ‖g x‖ ^ 2) ≤ ∫ x in Ioi (0 : ℝ), ‖g x‖ ^ 2) :
    EqOn g 0 (Ioi b) := by
  have hsub : Ioo b 0 ∪ Ioi 0 ⊆ Ioi b := union_subset Ioo_subset_Ioi_self (Ioi_subset_Ioi hb.le)
  have hdis : Disjoint (Ioo b 0) (Ioi 0) :=
    disjoint_left.mpr fun _ hx hy ↦ (not_lt_of_ge hx.2.le) hy
  have hneg := hi.mono_set (show Ioo b 0 ⊆ Ioi b from Ioo_subset_Ioi_self)
  have hpos := hi.mono_set (Ioi_subset_Ioi hb.le)
  have hle : (∫ x in Ioo b 0 ∪ Ioi 0, ‖g x‖ ^ 2) ≤ ∫ x in Ioi b, ‖g x‖ ^ 2 :=
    setIntegral_mono_set hi (.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hsub)
  rw [setIntegral_union hdis measurableSet_Ioi hneg hpos] at hle
  have hzero : (∫ x in Ioo b 0, ‖g x‖ ^ 2) = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hzero' : g =ᵐ[volume.restrict (Ioo b 0)] 0 := by
    filter_upwards [(setIntegral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun _ ↦ sq_nonneg _) hneg).mp hzero] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hg := Measure.eqOn_Ioo_of_ae_eq volume hzero'
    (ha.continuousOn.mono Ioo_subset_Ioi_self) continuousOn_const
  obtain ⟨t, ht, ht'⟩ := exists_between hb
  exact ha.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
    isPreconnected_Ioi (mem_Ioi.mpr ht) (hg.eventuallyEq_of_mem (Ioo_mem_nhds ht ht'))

variable {X : HalfLine →L[ℂ] HalfLine} {b : ℝ}

theorem norm_restriction {u : HalfLine} {g : ℝ → ℂ}
    (he : ⇑u =ᵐ[volume.restrict (Ioi 0)] g) :
    ‖u‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖g x‖ ^ 2 := by
  rw [Bethe.lp_norm_sq_eq_integral]
  exact integral_congr_ae (he.mono fun t et ↦ by dsimp; rw [et])

theorem Extends.contractive (h : Extends X b) (hb : b ≤ 0) (f : HalfLine) :
    ‖X f‖ ≤ ‖f‖ := by
  obtain ⟨g, _, he, hi, hle⟩ := h f
  apply (sq_le_sq₀ (norm_nonneg (X f)) (norm_nonneg f)).mp
  rw [norm_restriction he]
  exact (setIntegral_mono_set hi (.of_forall fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall (Ioi_subset_Ioi hb))).trans hle

theorem Extends.eq_zero_of_norm_le (h : Extends X b) (hb : b < 0) (f : HalfLine)
    (hf : ‖f‖ ≤ ‖X f‖) : f = 0 := by
  obtain ⟨g, ha, he, hi, hle⟩ := h f
  have hlt := (pow_le_pow_left₀ (norm_nonneg _) hf 2)
  rw [norm_restriction he] at hlt
  have hg := zero_of_integral_eq hb ha hi (hle.trans hlt)
  have hx : X f = 0 := by
    refine Lp.ext ?_
    filter_upwards [he, ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))),
      Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ)))] with t ht hp hz
    exact ht.trans ((hg (hb.trans hp)).trans hz.symm)
  rw [hx, norm_zero] at hf
  exact norm_le_zero_iff.mp hf

/-- In particular `−1` cannot be an eigenvalue of the compressed operator. -/
theorem Extends.minus_one (h : Extends X b) (hb : b < 0) (f : HalfLine)
    (hf : (1 + X) f = 0) : f = 0 := by
  apply h.eq_zero_of_norm_le hb f
  change f + X f = 0 at hf
  rw [eq_neg_of_add_eq_zero_right hf, norm_neg]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
