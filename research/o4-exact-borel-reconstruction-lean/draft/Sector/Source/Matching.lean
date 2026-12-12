module

public import O4.Sector.Physical
public import O4.Sector.Scale
public import O4.Carleman.Actual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching the weighted equation to the physical entries

Along an upper ray of slope `z`, set `ρ = coupling B * z`. The two factors
of `attenuation` exactly compensate the exponential in the pinned kernel germ.
The smallness restriction needed by the Gevrey construction is used only
on the initial positive interval. Physical reconstruction and continuation
use all positive rapidities.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open MeasureTheory Filter Set Carleman
open scoped Real InnerProductSpace ComplexConjugate ENNReal
noncomputable section

variable {ρ z : ℂ} {B δ v : ℝ}
  {X : Continuum →L[ℂ] Continuum} {W : Continuum} {J : ℂ}

theorem scale_parameter (hB : 0 < B) (hρ : ρ = (coupling B : ℂ) * z) :
    (2 * (B : ℂ) + 2 * (Real.log 2 : ℂ)) * ρ = z := by
  have hpos : 0 < 2 * B + 2 * Real.log 2 :=
    add_pos (by positivity) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hn : ((2 * B + 2 * Real.log 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [hρ, coupling, Complex.ofReal_inv]
  push_cast at hn ⊢
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem scaled_exponential (hB : 0 < B) (hρ : ρ = (coupling B : ℂ) * z) (s : ℝ) :
    Complex.exp (-(2 * ((B : ℂ) * ρ)) * (s : ℂ)) =
      attenuation z s * attenuation z s *
        Complex.exp (2 * (Real.log 2 : ℂ) * (ρ * (s : ℂ))) := by
  rw [attenuation_sq, ← Complex.exp_add, ← scale_parameter hB hρ]
  congr 1
  ring

theorem scaled_physical (hB : 0 < B) (ha : Admissible z ρ)
    (hρ : ρ = (coupling B : ℂ) * z) :
    Scaled ρ z (physicalWeight ρ B) (weightFn z ρ) (actualWeight z ρ) := by
  refine ⟨actualWeight_apply ha, ?_⟩
  filter_upwards with s
  rw [physicalWeight, weightFn, complexKernelGerm, scaled_exponential hB hρ]
  ring

theorem scaled_source (ha : Admissible z ρ) (a : ℕ) :
    actualSource z ρ a = complexDamp z (raySource ha.hi a) := by
  apply Lp.ext
  filter_upwards [actualSource_apply ha a, complexDamp_apply ha.hz (raySource ha.hi a),
    raySource_apply ha.hi a] with s hs hd hv
  rw [hs, hd, hv, rayPole, div_eq_mul_inv]

theorem scaled_output (ha : Admissible z ρ) (b : ℕ) :
    actualOutput z ρ b = (π : ℂ)⁻¹ • actualWeight z ρ (raySource ha.hi b) := by
  apply Lp.ext
  filter_upwards [actualOutput_apply ha b,
    Lp.coeFn_smul (π : ℂ)⁻¹ (actualWeight z ρ (raySource ha.hi b)),
    actualWeight_apply ha (raySource ha.hi b), raySource_apply ha.hi b] with s hs hm hw hv
  rw [hs, hm, Pi.smul_apply, smul_eq_mul, hw, hv, rayPole, div_eq_mul_inv, mul_inv]
  ring

/-- The physical gap implies invertibility in the scaled equation wherever
its multiplier representation is admissible. -/
theorem actualOperator_unit_of_represents (hB : 0 < B) (ha : Admissible z ρ)
    (hρ : ρ = (coupling B : ℂ) * z) (hr : 0 < ρ.re)
    (h : Represents ρ B X W J) (hA : HasGap (1 + X) δ) :
    IsUnit (actualOperator z ρ) :=
  ((scaled_physical hB ha hρ).unit_iff hr ha.hz (physical_mem hr ha.hi hB)).mp
    (physicalOperator_unit hr ha.hi hB hA h.kernel)

/-- Equality of all ray entries with the actual weighted equation. -/
theorem physicalEntry_eq_actual (hB : 0 < B) (ha : Admissible z ρ)
    (hρ : ρ = (coupling B : ℂ) * z) (hr : 0 < ρ.re)
    (h : Represents ρ B X W J) (hA : HasGap (1 + X) δ) :
    physicalEntry hr ha.hi B = actualEntry z ρ := by
  have hu := physicalOperator_unit hr ha.hi hB hA h.kernel
  funext a b
  rw [physicalEntry_eq hr ha.hi hB,
    (scaled_physical hB ha hρ).entry hr ha.hi ha.hz (physical_mem hr ha.hi hB) hu,
    actualEntry, actualOperator, scaled_source ha, scaled_output ha,
    map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [constantEdge, div_eq_mul_inv, mul_assoc]

theorem fixedEntry_eq_actual (hB : 0 < B) (ha : Admissible z ρ)
    (hρ : ρ = (coupling B : ℂ) * z) (hr : 0 < ρ.re)
    (h₀ : Represents (1 + Complex.I) B X W J) (h : Represents ρ B X W J)
    (hA : HasGap (1 + X) δ) :
    fixedEntry B = actualEntry z ρ :=
  (fixedEntry_eq h₀ h hr ha.hi hB hA).trans (physicalEntry_eq_actual hB ha hρ hr h hA)

theorem admissible_initial (hz : 0 < z.re) (hi : 0 < z.im) :
    ∃ ε > (0 : ℝ), ∀ v ∈ Ioo (0 : ℝ) ε,
      v ∈ physicalInterval ∧ 0 < ((v : ℂ) * z).re ∧ Admissible z ((v : ℂ) * z) := by
  have hn : z ≠ 0 := by intro he; rw [he, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hp : 0 < 2 * Real.log 2 * ‖z‖ :=
    mul_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (norm_pos_iff.mpr hn)
  refine ⟨min (2 * Real.log 2)⁻¹ (z.re / 2 / (2 * Real.log 2 * ‖z‖)),
    lt_min physicalEndpoint_pos (div_pos (half_pos hz) hp), ?_⟩
  intro v hv
  obtain ⟨hr, hsmall⟩ := lt_min_iff.mp hv.2
  refine ⟨⟨hv.1, hr⟩, ?_, ⟨hz, ?_, ?_⟩⟩
  · rw [Complex.re_ofReal_mul]
    exact mul_pos hv.1 hz
  · rw [Complex.im_ofReal_mul]
    exact mul_pos hv.1 hi
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.1.le]
    have h := (lt_div_iff₀ hp).mp hsmall
    linarith only [h]

/-- On a sufficiently short positive interval the fixed-ray entry agrees
with the rotated entry for every label. The interval may depend on the ray. -/
theorem fixedEntry_eq_actual_initial (hz : 0 < z.re) (hi : 0 < z.im)
    (hp : ∀ B > (0 : ℝ), ∃ (X : Continuum →L[ℂ] Continuum) (W : Continuum) (J : ℂ) (δ : ℝ),
      HasGap (1 + X) δ ∧ ∀ ρ : ℂ, 0 < ρ.re → 0 < ρ.im → Represents ρ B X W J) :
    ∃ ε > (0 : ℝ), ∀ v ∈ Ioo (0 : ℝ) ε,
      fixedEntry (v⁻¹ / 2 - Real.log 2) = actualEntry z ((v : ℂ) * z) := by
  obtain ⟨ε, hε, hs⟩ := admissible_initial hz hi
  refine ⟨ε, hε, fun v hv => ?_⟩
  obtain ⟨hv', hr, ha⟩ := hs v hv
  have hB : 0 < v⁻¹ / 2 - Real.log 2 := by
    have hlt : ((2 * Real.log 2)⁻¹)⁻¹ < v⁻¹ := inv_strictAnti₀ hv'.1 hv'.2
    rw [inv_inv] at hlt
    linarith
  obtain ⟨X, W, J, δ, hA, h⟩ := hp _ hB
  have hvB : coupling (v⁻¹ / 2 - Real.log 2) = v := by
    rw [coupling, show 2 * (v⁻¹ / 2 - Real.log 2) + 2 * Real.log 2 = v⁻¹ by ring, inv_inv]
  exact fixedEntry_eq_actual hB ha (by rw [hvB]) hr (h _ (by simp) (by simp))
    (h _ hr ha.hi) hA

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
