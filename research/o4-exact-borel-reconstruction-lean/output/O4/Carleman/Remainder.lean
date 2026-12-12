module

public import O4.Carleman.ProfileLp
public import O4.Gevrey.Bound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor remainders on a weighted ray

After the scalar Taylor estimate the dominating moment is
\(x^n e^{-\Re(z)x/4}\). In exponent \(∞\) this gives the operator
remainder directly. In exponent two it gives the source and the output.
All of the estimates hold for every order, including order zero.
-/

@[expose] public section

open MeasureTheory Filter Set Finset O4.Gevrey
open scoped Real ENNReal

noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- The angle of the physical ray stays away from both real rays, and
at least half the exponential damping remains after Gamma growth. -/
structure RayWindow (z : ℂ) (δ : ℝ) (u : ℂ) : Prop where
  angle : (u*z).arg ∈ Icc δ (π-δ)
  margin : z.re / 2 ≤ decay z (u*z)

variable {z u : ℂ} {δ η : ℝ}

theorem RayWindow.admissible (hw : RayWindow z δ u) (hz : 0 < z.re) (hδ : 0 < δ) :
    Admissible z (u*z) :=
  admissible_of_decay (im_pos_of_arg_mem hδ hw.angle) ((half_pos hz).trans_le hw.margin)

/-- An angle-free description of a small coupling domain. -/
def upperCone (z : ℂ) (η r : ℝ) : Set ℂ :=
  {u : ℂ | ‖u‖ < r ∧ η * ‖u‖ < (u*z).im}

theorem upperCone_window (hz : 0 < z.re) (hη : 0 < η) (hi : η < z.im) :
    ∃ δ r : ℝ, 0 < δ ∧ δ < π ∧ 0 < r ∧
      ∀ u ∈ upperCone z η r, RayWindow z δ u := by
  have hn : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have he : η / ‖z‖ < 1 := (div_lt_one hn).mpr (hi.trans_le (Complex.im_le_norm z))
  refine ⟨η / ‖z‖, z.re / (8 * Real.log 2 * ‖z‖), by positivity,
    he.trans (by linarith [Real.pi_gt_three]), by positivity, ?_⟩
  rintro u ⟨hr, h⟩
  have hu : 0 < (u*z).im := (mul_nonneg hη.le (norm_nonneg _)).trans_lt h
  have hnu : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro heq
    simp [heq] at hu
  constructor
  · obtain ⟨hl, hr'⟩ := upper_arg_bounds hu
    have hsin : η / ‖z‖ < Real.sin (u*z).arg := by
      rw [← Complex.norm_mul_sin_arg, norm_mul] at h
      rw [div_lt_iff₀ hn]
      exact (mul_lt_mul_iff_left₀ hnu).mp (by linarith only [h])
    have hright := Real.sin_le (sub_nonneg.mpr hr'.le)
    rw [Real.sin_pi_sub] at hright
    exact ⟨hsin.le.trans (Real.sin_le hl.le), le_sub_comm.mp (hsin.le.trans hright)⟩
  · rw [decay, norm_mul]
    have hlt := (lt_div_iff₀ (by positivity : 0 < 8 * Real.log 2 * ‖z‖)).mp hr
    linarith only [hlt]

variable {g : ℂ → ℂ} {c : ℕ → ℂ} {p : ℝ≥0∞}

/-- Realization of a scalar Taylor coefficient as a weighted \(L^p\) element. -/
def profileCoeffLp (p : ℝ≥0∞) (c : ℕ → ℂ) (z : ℂ) (j : ℕ) : Lp ℂ p μ :=
  c j • (z ^ j • rawLp p j z)

theorem profileCoeffLp_apply (hp : p = 2 ∨ p = ∞) (hz : 0 < z.re) (c : ℕ → ℂ) (j : ℕ) :
    ∀ᵐ x ∂μ, profileCoeffLp p c z j x = c j * rotatedMoment z j x := by
  unfold profileCoeffLp
  filter_upwards [Lp.coeFn_smul (c j) (z ^ j • rawLp p j z),
    Lp.coeFn_smul (z ^ j) (rawLp p j z), rawLp_apply hp hz j] with x h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.smul_apply, h₃, smul_eq_mul, smul_eq_mul, rotatedMoment_eq]

theorem trunc_profileCoeffLp_apply [Fact (1 ≤ p)] (hp : p = 2 ∨ p = ∞) (hz : 0 < z.re)
    (c : ℕ → ℂ) (n : ℕ) (u : ℂ) :
    ∀ᵐ x ∂μ, trunc (profileCoeffLp p c z) n u x =
      attenuation z x * ∑ j ∈ range n, (u*z*(x : ℂ)) ^ j • c j := by
  have ht (j : ℕ) : ∀ᵐ x ∂μ, (u ^ j • profileCoeffLp p c z j : Lp ℂ p μ) x =
      attenuation z x * ((u*z*(x : ℂ)) ^ j • c j) := by
    filter_upwards [Lp.coeFn_smul (u ^ j) (profileCoeffLp p c z j),
      profileCoeffLp_apply hp hz c j] with x hu hc
    rw [hu, Pi.smul_apply, hc, rotatedMoment, smul_eq_mul, smul_eq_mul, mul_assoc u, mul_pow u]
    ring
  unfold trunc
  filter_upwards [Lp.coeFn_fun_finsetSum (range n) (fun j => u ^ j • profileCoeffLp p c z j),
    ae_all_iff.mpr ht] with x hx h
  rw [hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h j

theorem rawLp_common_bound {d : ℝ} [Fact (1 ≤ p)] (hp : p = 2 ∨ p = ∞)
    (hd : 0 < d) (hz : d ≤ z.re) (n : ℕ) :
    ‖rawLp p n z‖ ≤ (1 + √(1/d)) * ((2/d) ^ n * n.factorial) := by
  have hpos := hd.trans_le hz
  rcases hp with rfl | rfl
  · refine (rawLp_bound hpos n).trans ?_
    have hr : √(1 / z.re) ≤ 1 + √(1/d) :=
      (Real.sqrt_le_sqrt (one_div_le_one_div_of_le hd hz)).trans
        (le_add_of_nonneg_left zero_le_one)
    gcongr
  · apply Lp.norm_le_of_ae_bound_top (by positivity)
    filter_upwards [ae_pos, rawLp_apply (Or.inr rfl) hpos n] with x hx h
    rw [h]
    refine (rawMoment_bound hpos n hx).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    gcongr

theorem profileFn_error {A d : ℝ} (hA : 0 < A)
    (ha : (u*z).arg ∈ Icc δ (π-δ)) (hd : d ≤ decay z (u*z))
    (n : ℕ) (hb : ∀ t : ℂ, InUpperSector δ t →
      ‖g t - ∑ j ∈ range n, t ^ j • c j‖ ≤
        A * 2 ^ n * ‖t‖ ^ n * Real.exp (2 * Real.log 2 * ‖t‖))
    {x : ℝ} (hx : 0 < x) :
    ‖profileFn g z (u*z) x - attenuation z x * ∑ j ∈ range n, (u*z*(x : ℂ)) ^ j • c j‖ ≤
      (A * (2*‖z‖) ^ n * ‖u‖ ^ n) * ‖rawMoment (d : ℂ) n x‖ := by
  rw [profileFn, ← mul_sub, norm_mul, norm_rawMoment _ _ hx, Complex.ofReal_re]
  refine (mul_le_mul_of_nonneg_left (hb _ (upper_scale ha hx)) (norm_nonneg _)).trans ?_
  calc
    _ = (A * (2*‖z‖) ^ n * ‖u‖ ^ n * x ^ n) *
        (‖attenuation z x‖ * Real.exp (2 * Real.log 2 * ‖u*z*(x : ℂ)‖)) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, mul_pow]
      ring
    _ ≤ _ := by
      rw [← mul_assoc (A * (2 * ‖z‖) ^ n * ‖u‖ ^ n), mul_right_comm _ (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (damping_growth_le hd hx) (by positivity)

theorem HasProfile.expansion_bounds [Fact (1 ≤ p)] (hg : HasProfile g c)
    (hp : p = 2 ∨ p = ∞) (hz : 0 < z.re) (hδ : 0 < δ) (hπ : δ < π) :
    ∃ A M : ℝ, 0 < A ∧ 0 < M ∧
      (∀ n, ‖profileCoeffLp p c z n‖ ≤ A * M ^ n * n.factorial) ∧
      ∀ u : ℂ, RayWindow z δ u → ∀ n : ℕ,
        ‖profileLp p g z (u*z) - trunc (profileCoeffLp p c z) n u‖ ≤ scale A M n u := by
  obtain ⟨A, hA, hc, hb⟩ := hg.estimate hδ hπ
  let d := z.re / 2
  have hd : 0 < d := half_pos hz
  have hnorm := hz.trans_le (Complex.re_le_norm z)
  refine ⟨A * (1 + √(1/d)), 2*‖z‖*(2/d), by positivity, by positivity, ?_, ?_⟩
  · intro n
    rw [profileCoeffLp, norm_smul, norm_smul, norm_pow]
    refine (mul_le_mul (hc n)
      (mul_le_mul_of_nonneg_left (rawLp_common_bound hp hd (half_lt_self hz).le n)
        (by positivity : 0 ≤ ‖z‖ ^ n)) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow (2 * ‖z‖), mul_pow (2 : ℝ)]
    ring
  · intro u hw n
    let B := A * (2*‖z‖) ^ n * ‖u‖ ^ n
    have hB : 0 ≤ B := by unfold B; positivity
    have he : ‖profileLp p g z (u*z) - trunc (profileCoeffLp p c z) n u‖ ≤
        B * ‖rawLp p n (d : ℂ)‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [ae_pos, hg.apply hp (hw.admissible hz hδ), trunc_profileCoeffLp_apply hp hz c n u,
        rawLp_apply hp (z := (d : ℂ)) hd n,
        Lp.coeFn_sub (profileLp p g z (u*z)) (trunc (profileCoeffLp p c z) n u)]
          with x hx hf ht hd' hsub
      rw [hsub, Pi.sub_apply, hf, ht, hd']
      exact profileFn_error hA hw.angle hw.margin n (hb n) hx
    refine he.trans ((mul_le_mul_of_nonneg_left
      (rawLp_common_bound hp hd (z := (d : ℂ)) le_rfl n) hB).trans_eq ?_)
    unfold B scale
    rw [mul_pow (2 * ‖z‖)]
    ring

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
