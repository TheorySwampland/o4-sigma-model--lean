module

public import O4.Hankel.Probe
public import O4.Gamma.Hankel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Test forms on a closed angular interval

The decay estimate for the external probe uses separation from the
positive real axis. The internal probes also work at angle zero, which
is needed for a positive reference operator.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open Complex Set Contour
open scoped InnerProductSpace
noncomputable section

def Good (d : ℝ) (a : Probe) : Prop :=
  ∃ A > (0 : ℝ), ∀ θ ∈ Icc d (Real.pi/2), ∀ r : ℝ, 0 < r →
    DifferentiableAt ℂ (rational a) (ray θ r) ∧ ‖rational a (ray θ r)‖ * (1 + r) ≤ A

theorem ray_nonneg {d θ r : ℝ} (hd : 0 ≤ d) (hθ : θ ∈ Icc d (Real.pi/2)) (hr : 0 < r) :
    0 ≤ (ray θ r).re := by
  rw [ray_eq, re_ofReal_mul, exp_ofReal_mul_I_re]
  exact mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)

theorem ray_sector {d θ r : ℝ} (hd : 0 < d) (hθ : θ ∈ Icc d (Real.pi/2)) (hr : 0 < r) :
    InUpperSector d (ray θ r) := by
  have hθ' : θ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hθ.1,Real.pi_pos], by linarith [hθ.2,Real.pi_pos]⟩
  refine Or.inr ?_
  rw [ray_arg hθ' hr]
  exact ⟨hθ.1, by linarith [hθ.1,hθ.2]⟩

theorem good_test {d : ℝ} (hd : 0 ≤ d) (a : Rate) : Good d (some a) := by
  have ha : 0 < a.val := a.property
  refine ⟨a.val⁻¹ + 2, by positivity, fun θ hθ r hr ↦ ?_⟩
  let z := ray θ r
  have ha' : a.val ≤ ‖(a.val : ℂ) + z‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, ofReal_re]
    exact le_add_of_nonneg_right (ray_nonneg hd hθ hr)
  have hp := ha.trans_le ha'
  have hr' : r ≤ ‖(a.val : ℂ) + z‖ + a.val := by
    have hn := norm_sub_le ((a.val : ℂ) + z) a.val
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ha.le] at hn
    simpa only [z, ray_norm hr.le] using hn
  constructor
  · exact (differentiableAt_const _ |>.add differentiableAt_id).inv (norm_pos_iff.mp hp)
  · change ‖((a.val : ℂ) + z)⁻¹‖ * (1 + r) ≤ _
    rw [norm_inv, inv_mul_eq_div, div_le_iff₀ hp, add_mul, inv_mul_eq_div]
    have h1 := (one_le_div ha).mpr ha'
    linarith

theorem good_probe {d : ℝ} (hd : 0 < d) (hπ : d < Real.pi) (a : Probe) :
    Good d a := by
  cases a with
  | some x => exact good_test hd.le x
  | none =>
    have hc := sectorMargin_pos hd hπ
    refine ⟨(sectorMargin d)⁻¹, inv_pos.mpr hc, fun θ hθ r hr ↦ ?_⟩
    have h := sector_translate hd ((ray_sector hd hθ hr).abs_arg_bounds hd hπ).2
      (t := 1) zero_le_one
    rw [norm_neg, ray_norm hr.le, ofReal_one, add_comm (-_), ← sub_eq_add_neg, add_comm r] at h
    have hp : 0 < ‖1 - ray θ r‖ := lt_of_lt_of_le (by positivity) h
    constructor
    · exact (differentiableAt_const _ |>.sub differentiableAt_id).inv (norm_pos_iff.mp hp)
    · change ‖(1 - ray θ r)⁻¹‖ * (1+r) ≤ _
      rw [norm_inv, inv_mul_eq_div, ← one_div, div_le_div_iff₀ hp hc, one_mul, mul_comm]
      exact h

theorem form_to_axis {B : ℝ} (hB : 0 < B) {v : ℂ} (hv : v ≠ 0) (hd : 0 ≤ v.arg)
    (hπ : v.arg ≤ Real.pi/2) {R : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hR : ∀ θ ∈ Icc v.arg (Real.pi/2), ∀ r : ℝ, 0 < r →
      DifferentiableAt ℂ R (ray θ r) ∧ ‖R (ray θ r)‖ ≤ M)
    {a b : Probe} (ha : Good v.arg a) (hb : Good v.arg b) :
    directed (form B R a b) v = directed (form B R a b) I := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨D,hD,hb⟩ := hb
  refine directed_to_axis hv hπ (by positivity : 0 ≤ M * A * D) ?_ ?_
  · intro θ hθ r hr
    have he : DifferentiableAt ℂ (fun z : ℂ ↦ exp (-(2 * (B : ℂ)) * z)) (ray θ r) := by
      fun_prop
    exact ((he.mul (hR θ hθ r hr).1).mul (ha θ hθ r hr).1).mul (hb θ hθ r hr).1
  · intro θ hθ r hr
    let z := ray θ r
    have he : ‖exp (-(2 * (B : ℂ)) * z)‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff, neg_mul, neg_re, mul_assoc,
        two_mul, add_re, re_ofReal_mul]
      exact neg_nonpos.mpr (add_nonneg (mul_nonneg hB.le (ray_nonneg hd hθ hr))
        (mul_nonneg hB.le (ray_nonneg hd hθ hr)))
    have h0 : ‖exp (-(2 * (B : ℂ)) * z)‖ * ‖R z‖ ≤ M :=
      (mul_le_of_le_one_left (norm_nonneg _) he).trans (hR θ hθ r hr).2
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖form B R a b z‖ * ((1+r)*(1+r)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
      _ = (‖exp (-(2 * (B : ℂ)) * z)‖ * ‖R z‖) *
            (‖rational a z‖ * (1+r)) * (‖rational b z‖ * (1+r)) := by
        simp only [form, norm_mul]
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul h0 (ha θ hθ r hr).2 (by positivity) hM)
        (hb θ hθ r hr).2 (by positivity) (by positivity)

theorem pairing_on_ray {B : ℝ} (hB : 0 < B) {v : ℂ} (hr : 0 < v.re) (hi : 0 < v.im)
    (a b : Probe) :
    ⟪vector a, J B (vector b)⟫_ℂ =
      (((directed (form B gammaRatio a b) v / (Real.pi : ℂ)).re : ℝ) : ℂ) := by
  have hv : v ≠ 0 := by rintro rfl; exact (lt_irrefl (0 : ℝ)) hi
  have hd : 0 < v.arg := lt_of_le_of_ne (arg_nonneg_iff.mpr hi.le)
    (fun h ↦ hi.ne (arg_eq_zero_iff.mp h.symm).2.symm)
  have hπ : v.arg ≤ Real.pi/2 :=
    (le_abs_self _).trans (abs_arg_le_pi_div_two_iff.mpr hr.le)
  have hπ' := hπ.trans_lt (half_lt_self Real.pi_pos)
  obtain ⟨M,hM,h⟩ := gammaRatio_bound_upper hd hπ'
  have he := form_to_axis hB hv hd.le hπ (R := gammaRatio) hM.le
    (fun θ hθ r hpos ↦ ⟨(analyticAt_gammaRatio_upper hd (ray_sector hd hθ hpos)).differentiableAt,
      h _ (ray_sector hd hθ hpos)⟩) (good_probe hd hπ' a) (good_probe hd hπ' b)
  rw [he, pairing_at_axis]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
