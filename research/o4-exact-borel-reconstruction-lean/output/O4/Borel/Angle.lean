module

public import O4.Borel.Upper
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two fixed first-quadrant scales suffice at every upper Borel angle

In coordinates rotated by -θ the tangent disc lies in the right
half-plane. Use the two scales exp(-iθ) (±a + i), with a small positive a.
Both belong to the *first* quadrant. Both satisfy the desired angular
margin on a common positive real interval. Identity of the analytic
functions there suffices to glue their complex extensions.

The hypotheses involve estimates for each fixed scale only. In particular
there is no limiting estimate as θ decreases to zero.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction
open Asymptotics Set Filter Complex O4.Gevrey
open scoped Topology
noncomputable section

namespace Angle

def cone (z : ℂ) (η r : ℝ) : Set ℂ :=
  {u : ℂ | ‖u‖ < r ∧ η * ‖u‖ < (u*z).im}

theorem cone_open (z : ℂ) (η r : ℝ) : IsOpen (cone z η r) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_norm)
      (Complex.continuous_im.comp (continuous_id.mul (show Continuous (fun _ : ℂ ↦ z) from continuous_const))))

theorem cone_real {z : ℂ} {η r : ℝ} (hi : η < z.im) {v : ℝ} (hv : v ∈ Ioo 0 r) :
    (v : ℂ) ∈ cone z η r := by
  simp only [cone, mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg hv.1.le, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  exact ⟨hv.2, (mul_comm η v).trans_lt (mul_lt_mul_of_pos_left hi hv.1)⟩

theorem cone_convex (z : ℂ) {η : ℝ} (hη : 0 < η) (r : ℝ) :
    Convex ℝ (cone z η r) := by
  intro u hu v hv a b ha hb hab
  by_cases ha0 : a = 0
  · rw [ha0, zero_add] at hab
    simpa [ha0, hab] using hv
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hn : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • u) (b • v)
  constructor
  · calc
      _ ≤ _ := hn
      _ < a * r + b * r := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.1 ha')
        (mul_le_mul_of_nonneg_left hv.1.le hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  · calc
      _ ≤ η * (a * ‖u‖ + b * ‖v‖) := mul_le_mul_of_nonneg_left hn hη.le
      _ = a * (η * ‖u‖) + b * (η * ‖v‖) := by ring
      _ < a * (u*z).im + b * (v*z).im := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hu.2 ha') (mul_le_mul_of_nonneg_left hv.2.le hb)
      _ = _ := by simp only [add_mul, smul_mul_assoc, add_im, smul_im, smul_eq_mul]

/-- The common interval may shrink after the scales have been chosen. -/
theorem match_on_overlap {U V : Set ℂ} {f g : ℂ → ℂ}
    (hu : IsOpen U) (hv : IsOpen V) (hc : IsPreconnected (U ∩ V))
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    {d : ℝ} (hd : 0 < d)
    (he : ∀ t ∈ Ioo (0 : ℝ) d, (t : ℂ) ∈ U ∩ V ∧ f t = g t) :
    EqOn f g (U ∩ V) := by
  let b := d/2
  have hb : b ∈ Ioo 0 d := ⟨half_pos hd, half_lt_self hd⟩
  have hau := (hf.mono (inter_subset_left (s := U) (t := V))).analyticOnNhd (hu.inter hv)
  have hav := (hg.mono (inter_subset_right (s := U) (t := V))).analyticOnNhd (hu.inter hv)
  refine hau.eqOn_of_preconnected_of_mem_closure hav hc (he b hb).1 ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hb.2 (lt_add_of_pos_right b hε))
  obtain ⟨htd,htε⟩ := lt_min_iff.mp ht'
  refine ⟨(t : ℂ), ⟨(he t ⟨hb.1.trans ht, htd⟩).2, ?_⟩, ?_⟩
  · exact fun h ↦ ht.ne' (ofReal_injective h)
  · rw [dist_eq_norm_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht)]
    linarith

theorem glue {U V : Set ℂ} {f g : ℂ → ℂ} {c : ℕ → ℂ}
    (hu : IsOpen U) (hv : IsOpen V)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    (hfc : HasUniformGevrey1On U f c) (hgc : HasUniformGevrey1On V g c)
    (he : EqOn f g (U ∩ V)) :
    ∃ h : ℂ → ℂ, EqOn h f U ∧ EqOn h g V ∧
      DifferentiableOn ℂ h (U ∪ V) ∧ HasUniformGevrey1On (U ∪ V) h c := by
  classical
  let h := U.piecewise f g
  have h₁ : EqOn h f U := fun _ hx ↦ piecewise_eq_of_mem _ _ _ hx
  have h₂ : EqOn h g V := by
    intro x hx
    by_cases hx' : x ∈ U
    · exact (h₁ hx').trans (he ⟨hx',hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ hx'
  refine ⟨h,h₁,h₂,?_,?_⟩
  · intro x hx
    rcases hx with hx|hx
    · exact ((hf.differentiableAt (hu.mem_nhds hx)).congr_of_eventuallyEq
        (h₁.eventuallyEq_of_mem (hu.mem_nhds hx))).differentiableWithinAt
    · exact ((hg.differentiableAt (hv.mem_nhds hx)).congr_of_eventuallyEq
        (h₂.eventuallyEq_of_mem (hv.mem_nhds hx))).differentiableWithinAt
  · obtain ⟨A,hA,M,hM,hf'⟩ := hasUniformGevrey1On_iff.mp hfc
    obtain ⟨B,hB,N,hN,hg'⟩ := hasUniformGevrey1On_iff.mp hgc
    refine hasUniformGevrey1On_iff.mpr ⟨max A B, lt_max_of_lt_left hA,
      max M N, lt_max_of_lt_left hM, fun n z hz ↦ ?_⟩
    rcases hz with hz|hz
    · rw [h₁ hz]
      exact (hf' n z hz).trans
        (scale_mono hA.le hM.le (le_max_left _ _) (le_max_left _ _) n z)
    · rw [h₂ hz]
      exact (hg' n z hz).trans
        (scale_mono hB.le hN.le (le_max_right _ _) (le_max_right _ _) n z)

/-- Two scales cover the disc with a positive angular margin. -/
theorem two_scales {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi/2)) :
    ∃ z w : ℂ, ∃ η > (0 : ℝ),
      0 < z.re ∧ η < z.im ∧ 0 < w.re ∧ η < w.im ∧
      ∀ r s : ℝ, 0 < r → 0 < s →
        borelDisc θ (min r s) ⊆ cone z η r ∪ cone w η s := by
  let c := Real.cos θ
  let t := Real.sin θ
  have hc : 0 < c := upper_cos_pos le_rfl hθ
  have ht : 0 < t := Real.sin_pos_of_pos_of_lt_pi hθ.1
    (hθ.2.trans (half_lt_self Real.pi_pos))
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have ht1 : t ≤ 1 := Real.sin_le_one _
  let a := min c t / 2
  have ha : 0 < a := half_pos (lt_min hc ht)
  have hac : a ≤ c / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hat : a ≤ t / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have ha1 : a ≤ 1 := by linarith
  let p := exp (-((θ : ℂ) * I))
  have hp : ‖p‖ = 1 := by rw [show p = _ from exp_neg ((θ : ℂ) * I), norm_inv, norm_exp_ofReal_mul_I, inv_one]
  have hpr : p.re = c := by
    rw [show p = exp (((-θ : ℝ) : ℂ) * I) by simp [p], exp_ofReal_mul_I_re, Real.cos_neg]
  have hpi : p.im = -t := by
    rw [show p = exp (((-θ : ℝ) : ℂ) * I) by simp [p], exp_ofReal_mul_I_im, Real.sin_neg]
  refine ⟨p * ((a : ℂ) + I), p * (-(a : ℂ) + I), a/2, half_pos ha, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, hpr, hpi]
    nlinarith
  · simp only [mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, hpr, hpi]
    nlinarith [mul_le_of_le_one_left ha.le ht1]
  · simp only [mul_re, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re,
      I_im, hpr, hpi]
    nlinarith [mul_le_of_le_one_left ha.le hc1]
  · simp only [mul_im, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re,
      I_im, hpr, hpi]
    nlinarith
  · intro r s hr hs u hu
    have hr' := lt_min hr hs
    obtain ⟨hu₁,hu₂⟩ := lt_min_iff.mp (norm_lt_of_mem_borelDisc hr' hu)
    have hv : p * u ∈ borelDisc 0 (min r s) := mem_borelDisc_rotate_iff.mp hu
    have hv0 := (one_div_pos.mpr hr').trans (mem_borelDisc_iff.mp hv).2
    simp only [ofReal_zero, zero_mul, exp_zero, one_div, inv_re] at hv0
    have hpos : 0 < (p*u).re := by
      by_contra! h
      exact hv0.not_ge (div_nonpos_of_nonpos_of_nonneg h (normSq_nonneg _))
    have hn := norm_le_abs_re_add_abs_im (p*u)
    rw [norm_mul, hp, one_mul, abs_of_pos hpos] at hn
    have haux : a/2 * ‖u‖ < (p*u).re + a * |(p*u).im| := by
      nlinarith [mul_nonneg ha.le (abs_nonneg (p*u).im), mul_le_mul_of_nonneg_left hn ha.le,
        mul_le_of_le_one_left hpos.le ha1]
    rcases le_total 0 (p*u).im with hi|hi
    · refine Or.inl ⟨hu₁, ?_⟩
      rw [abs_of_nonneg hi] at haux
      rw [← mul_assoc, mul_comm u p, mul_im]
      simp only [add_im, ofReal_im, I_im, add_re, I_re, ofReal_re, zero_add, add_zero, mul_one]
      exact haux.trans_eq (by ring)
    · refine Or.inr ⟨hu₂, ?_⟩
      rw [abs_of_nonpos hi] at haux
      rw [← mul_assoc, mul_comm u p, mul_im]
      simp only [add_im, neg_im, ofReal_im, I_im, add_re, neg_re, I_re, ofReal_re, neg_zero,
        zero_add, add_zero, mul_one]
      exact haux.trans_eq (by ring)

end Angle

/-- Fixed first-quadrant estimates plus real matching suffice for all small
upper directions. The constants may vary with both the scale and the margin. -/
def HasConeExpansion (F : PowerSeries ℂ) (s : ℝ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.re → ∀ η : ℝ, 0 < η → η < z.im →
    ∃ r > (0 : ℝ), ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Angle.cone z η r) ∧
      HasUniformGevrey1On (Angle.cone z η r) f (formalCoeff F) ∧
      ∀ v ∈ Ioo (0 : ℝ) r, f v = s v

theorem HasConeExpansion.upper {F : PowerSeries ℂ} {s : ℝ → ℂ}
    (h : HasConeExpansion F s) (hs : AnalyticOnNhd ℝ s physicalInterval) :
    HasUpperGevrey F s := by
  refine ⟨hs, Real.pi/2, ⟨half_pos Real.pi_pos, le_rfl⟩, fun θ hθ ↦ ?_⟩
  obtain ⟨z,w,η,hη,hz,hzi,hw,hwi,hcover⟩ := Angle.two_scales hθ
  obtain ⟨r,hr,f,hf,hfc,hfe⟩ := h z hz η hη hzi
  obtain ⟨t,ht,g,hg,hgc,hge⟩ := h w hw η hη hwi
  have hd := lt_min hr ht
  have h₁ : ∀ v ∈ Ioo (0 : ℝ) (min r t), v ∈ Ioo 0 r :=
    fun _ hv ↦ ⟨hv.1, (lt_min_iff.mp hv.2).1⟩
  have h₂ : ∀ v ∈ Ioo (0 : ℝ) (min r t), v ∈ Ioo 0 t :=
    fun _ hv ↦ ⟨hv.1, (lt_min_iff.mp hv.2).2⟩
  have he := Angle.match_on_overlap (Angle.cone_open _ _ _) (Angle.cone_open _ _ _)
    ((Angle.cone_convex z hη r).inter (Angle.cone_convex w hη t)).isPreconnected hf hg hd
    fun v hv ↦ ⟨⟨Angle.cone_real hzi (h₁ v hv), Angle.cone_real hwi (h₂ v hv)⟩,
      (hfe v (h₁ v hv)).trans (hge v (h₂ v hv)).symm⟩
  obtain ⟨k,hkf,_,hk,hek⟩ := Angle.glue (Angle.cone_open _ _ _) (Angle.cone_open _ _ _)
    hf hg hfc hgc he
  exact ⟨min r t,hd,k,hk.mono (hcover r t hr ht),hek.mono_set (hcover r t hr ht),
    r,hr,fun v hv ↦ (hkf (Angle.cone_real hzi hv)).trans (hfe v hv)⟩

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
