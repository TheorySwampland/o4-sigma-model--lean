module

public import O4.Hankel.Probe
public import O4.Sector.Contour
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Tactic.Ring

/-!
# Real parts of complex Hankel kernels

For a complex linear operator T the real-part kernel acts by
(T + conjugation ∘ T ∘ conjugation) / 2. This construction is complex
linear, unlike taking the pointwise real part of the output of T.
Exponential test vectors are real, so the corresponding matrix entries
are the real parts of the original entries.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open MeasureTheory Complex Set Carleman
open scoped InnerProductSpace ComplexConjugate
noncomputable section

def mirror : HalfLine →L⋆[ℂ] HalfLine :=
  (starL ℂ (A := ℂ)).toContinuousLinearMap.compLpL 2 μ

theorem mirror_ae (x : HalfLine) : ∀ᵐ t ∂μ, mirror x t = conj (x t) :=
  (starL ℂ (A := ℂ)).toContinuousLinearMap.coeFn_compLpL x

theorem mirror_mirror (x : HalfLine) : mirror (mirror x) = x := by
  refine Lp.ext ?_
  filter_upwards [mirror_ae (mirror x), mirror_ae x] with t h₁ h₂
  rw [h₁, h₂, conj_conj]

theorem mirror_test {a : ℝ} (ha : 0 < a) : mirror (test ha) = test ha := by
  refine Lp.ext ?_
  filter_upwards [mirror_ae (test ha), test_ae ha] with t h h'
  simp [h, h', ← Complex.exp_conj]

theorem inner_mirror (x y : HalfLine) :
    ⟪mirror x, mirror y⟫_ℂ = conj ⟪x,y⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [mirror_ae x, mirror_ae y] with t hx hy
  simp [hx,hy, RCLike.inner_apply]

def realVector (x : HalfLine) : HalfLine := (2 : ℂ)⁻¹ • (x + mirror x)

theorem realVector_ae (x : HalfLine) : ∀ᵐ t ∂μ, realVector x t = ((x t).re : ℂ) := by
  filter_upwards [Lp.coeFn_smul ((2 : ℂ)⁻¹) (x + mirror x), Lp.coeFn_add x (mirror x),
    mirror_ae x] with t hs ha hm
  rw [realVector, hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply, hm, Complex.add_conj, ofReal_mul, ofReal_ofNat]
  ring

theorem test_realVector {a : ℝ} (ha : 0 < a) (x : HalfLine) :
    ⟪test ha, realVector x⟫_ℂ = ((⟪test ha, x⟫_ℂ).re : ℂ) := by
  have h := inner_mirror (test ha) x
  rw [mirror_test] at h
  rw [realVector, inner_smul_right, inner_add_right, h, Complex.add_conj, ofReal_mul, ofReal_ofNat]
  ring

def realOperator (T : HalfLine →L[ℂ] HalfLine) : HalfLine →L[ℂ] HalfLine :=
  (2 : ℂ)⁻¹ • (T + mirror.comp (T.comp mirror))

theorem test_realOperator (T : HalfLine →L[ℂ] HalfLine) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ⟪test ha, realOperator T (test hb)⟫_ℂ = ((⟪test ha, T (test hb)⟫_ℂ).re : ℂ) := by
  have h : realOperator T (test hb) = realVector (T (test hb)) := by
    change (2 : ℂ)⁻¹ • (T (test hb) + mirror (T (mirror (test hb)))) = _
    rw [mirror_test]
    rfl
  rw [h, test_realVector]

theorem realOperator_kernel {T : HalfLine →L[ℂ] HalfLine} {k : ℝ → ℂ}
    (h : Sector.HasHankelKernel T k)
    (hm : ∀ t > (0 : ℝ), MemLp (fun s ↦ k (t + s)) 2 μ) :
    Sector.HasHankelKernel (realOperator T) (fun u ↦ ((k u).re : ℂ)) := by
  intro x
  change ⇑((2 : ℂ)⁻¹ • (T x + mirror (T (mirror x)))) =ᵐ[μ] _
  filter_upwards [ae_pos, Lp.coeFn_smul ((2 : ℂ)⁻¹) (T x + mirror (T (mirror x))),
    Lp.coeFn_add (T x) (mirror (T (mirror x))), mirror_ae (T (mirror x)), h x, h (mirror x)]
    with t ht hs ha hr hx hy
  have h₁ : Integrable (fun s ↦ k (t+s) * x s) μ :=
    (hm t ht).integrable_mul (Lp.memLp x)
  have h₂ : Integrable (fun s ↦ k (t+s) * mirror x s) μ :=
    (hm t ht).integrable_mul (Lp.memLp _)
  have h₂' : Integrable (fun s ↦ conj (k (t+s) * mirror x s)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp h₂
  rw [hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply, hr, hx, hy, ← integral_conj,
    ← integral_add h₁ h₂', ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mirror_ae x] with s he
  rw [he, map_mul, conj_conj, ← add_mul, Complex.add_conj, ofReal_mul, ofReal_ofNat]
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
