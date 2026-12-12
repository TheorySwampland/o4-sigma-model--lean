module

public import O4.Gevrey.Equation
public import O4.Borel.Laplace
public import O4.Sector.Path
public import PaperLib.Analysis.Asymptotics.GevreyBorel.AnalyticBorelTransform
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform expansions on a tangent disc

This module connects the elementary remainder estimates to PaperLib.
The right-hand side, the coefficients and the resolvent bound appear
separately. In particular, the equation need not have a holomorphic
extension across the point of tangency.
-/

namespace O4.Gevrey
open Asymptotics
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Joint control of the coefficients and the remainders by one pair of constants. -/
structure Estimate (S : Set ℂ) (f : ℂ → E) (c : ℕ → E) (A M : ℝ) : Prop where
  amplitude : 0 < A
  rate : 0 < M
  coeff : ∀ n, ‖c n‖ ≤ A * M ^ n * n.factorial
  error : ∀ z ∈ S, ∀ n, ‖f z - trunc c n z‖ ≤ scale A M n z

variable {θ R A B M N : ℝ} {S : Set ℂ} {f : ℂ → E} {g : ℂ → F}
  {c : ℕ → E} {d : ℕ → F}

theorem Estimate.enlarge (h : Estimate S f c A M) (hmn : M ≤ N) :
    Estimate S f c A N where
  amplitude := h.amplitude
  rate := h.rate.trans_le hmn
  coeff n := by
    refine (h.coeff n).trans ?_
    have hA := h.amplitude
    have hM := h.rate
    gcongr
  error z hz n := (h.error z hz n).trans
    (scale_mono h.amplitude.le h.rate.le le_rfl hmn n z)

theorem Estimate.uniform (h : Estimate S f c A M) :
    HasUniformGevrey1On S f c :=
  hasUniformGevrey1On_iff.mpr ⟨A, h.amplitude, M, h.rate, fun n z hz ↦ h.error z hz n⟩

theorem estimate_of_disc (hR : 0 < R) (h : HasUniformGevrey1On (borelDisc θ R) f c) :
    ∃ A M, Estimate (borelDisc θ R) f c A M := by
  obtain ⟨C,hC,M,hM,hb⟩ := hasUniformGevrey1On_iff.mp h
  refine ⟨2*C, M, by positivity, hM,
    norm_coeff_le_of_hasUniformGevrey1On_borelDisc hR hC hM hb, ?_⟩
  intro z hz n
  exact (hb n z hz).trans (scale_mono hC.le hM.le (by linarith : C ≤ 2*C) le_rfl n z)

theorem bilinear (hR : 0 < R) (L : E →L[ℂ] F →L[ℂ] G)
    (hf : HasUniformGevrey1On (borelDisc θ R) f c)
    (hg : HasUniformGevrey1On (borelDisc θ R) g d) :
    HasUniformGevrey1On (borelDisc θ R) (fun z ↦ L (f z) (g z)) (conv L c d) := by
  obtain ⟨A, M, hf⟩ := estimate_of_disc hR hf
  obtain ⟨B, N, hg⟩ := estimate_of_disc hR hg
  have ha := hf.enlarge (le_max_left M N)
  have hb := hg.enlarge (le_max_right M N)
  have hA := ha.amplitude
  have hB := hb.amplitude
  have hM := ha.rate
  refine hasUniformGevrey1On_iff.mpr
    ⟨‖L‖ * A * B + 1, by positivity, 2 * max M N, by positivity, fun n z hz ↦ ?_⟩
  exact (bound_conv L hA.le hB.le hM.le ha.coeff (ha.error z hz) (hb.error z hz) n).trans
    (scale_mono (by positivity) (by positivity) (le_add_of_nonneg_right zero_le_one) le_rfl n z)

theorem Solves.uniform {T : ℂ → E →L[ℂ] F} {a : ℕ → E →L[ℂ] F} {K : ℝ}
    (he : Solves a d c) (hK : 0 < K) (hlead : ∀ x, ‖x‖ ≤ K * ‖a 0 x‖)
    (hinv : ∀ z ∈ S, ∀ x, ‖x‖ ≤ K * ‖T z x‖)
    (hsol : ∀ z ∈ S, T z (f z) = g z)
    (hT : Estimate S T a A M) (hg : Estimate S g d B N) :
    HasUniformGevrey1On S f c := by
  let U := max M N
  let V := K * A * U + U
  have ha := hT.enlarge (le_max_left M N)
  have hb := hg.enlarge (le_max_right M N)
  have hA := ha.amplitude
  have hB := hb.amplitude
  have hU : 0 < U := ha.rate
  have huv : U ≤ V := le_add_of_nonneg_left (by positivity)
  have hV := hU.trans_le huv
  have hc := he.coeff_bound hA.le hB.le hK.le hU.le hlead ha.coeff hb.coeff
  refine hasUniformGevrey1On_iff.mpr ⟨K * (B + K * B * A), by positivity,
    2 * V, by positivity, fun n z hz ↦ ?_⟩
  refine he.remainder_bound hA.le hB.le (by positivity : 0 ≤ K * B) hK.le hV.le
    (hinv z hz) ((ha.enlarge huv).error z hz) ?_ hc n
  rw [hsol z hz]
  exact (hb.enlarge huv).error z hz

theorem Solves.uniform_disc {T : ℂ → E →L[ℂ] F} {a : ℕ → E →L[ℂ] F} {K : ℝ}
    (he : Solves a d c) (hR : 0 < R) (hK : 0 < K) (hlead : ∀ x, ‖x‖ ≤ K * ‖a 0 x‖)
    (hinv : ∀ z ∈ borelDisc θ R, ∀ x, ‖x‖ ≤ K * ‖T z x‖)
    (hsol : ∀ z ∈ borelDisc θ R, T z (f z) = g z)
    (hT : HasUniformGevrey1On (borelDisc θ R) T a)
    (hg : HasUniformGevrey1On (borelDisc θ R) g d) :
    HasUniformGevrey1On (borelDisc θ R) f c := by
  obtain ⟨_, _, ht⟩ := estimate_of_disc hR hT
  obtain ⟨_, _, hb⟩ := estimate_of_disc hR hg
  exact he.uniform hK hlead hinv hsol ht hb

end
end O4.Gevrey

/-!
# Nevanlinna–Sokal in the normalization of Atlas 62

Use a separate tangent disc in each sufficiently small positive direction.
Only agreement with the same real-analytic function on a short real
interval is required. There is no common positive lower bound on the
diameters and no boundary-value assumption on the positive ray.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction
open Asymptotics Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- The coefficient array convention here has no factorials. -/
def formalCoeff (F : PowerSeries ℂ) : ℕ → ℂ := fun k ↦ PowerSeries.coeff k F

/-- A sufficient analytic criterion for the prescribed upper sum. -/
def HasUpperGevrey (F : PowerSeries ℂ) (s : ℝ → ℂ) : Prop :=
  AnalyticOnNhd ℝ s physicalInterval ∧
  ∃ δ ∈ Ioc (0 : ℝ) (Real.pi / 2), ∀ θ ∈ Ioo (0 : ℝ) δ,
    ∃ R > 0, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (borelDisc θ R) ∧
      HasUniformGevrey1On (borelDisc θ R) f (formalCoeff F) ∧
      ∃ r > (0 : ℝ), ∀ v ∈ Ioo (0 : ℝ) r, f v = s v

theorem branch_of_rayTube {θ ε : ℝ} {F : PowerSeries ℂ} {φ : ℂ → ℂ}
    (hε : 0 < ε) (hφ : DifferentiableOn ℂ φ (rayTube θ ε))
    (h : ∀ ξ ∈ Metric.ball (0 : ℂ) ε,
      HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℂ)) • formalCoeff F (k+1)) (φ ξ)) :
    IsBorelBranch F θ φ := by
  constructor
  · refine ⟨ε, hε, fun z hz ↦ ?_⟩
    have hsum := h z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    refine hsum.congr_fun (fun k ↦ ?_)
    simp only [smul_eq_mul, formalCoeff]
    ring
  · intro t ht
    rw [ray_eq]
    exact hφ.analyticOnNhd (isOpen_rayTube θ ε) _ (ray_mem_rayTube hε ht)

/-- Recover the exact truncated-integral limit, with the original constant term. -/
theorem tendsto_of_rayTube {θ ε M L v : ℝ} {φ : ℂ → ℂ} (c : ℂ)
    (hε : 0 < ε) (hφ : DifferentiableOn ℂ φ (rayTube θ ε))
    (hexp : ∀ ξ ∈ rayTube θ ε, ‖φ ξ‖ ≤ M * Real.exp (L * ‖ξ‖))
    (hL : L < (Complex.exp ((θ : ℂ) * Complex.I) / (v : ℂ)).re) :
    Tendsto (fun R : ℝ => c +
      ∫ t in (0 : ℝ)..R, Complex.exp (-ray θ t / (v : ℂ)) * φ (ray θ t) * ray θ 1)
      atTop (𝓝 (c + laplaceTransformDir θ φ (v : ℂ))) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Ioi 0) :=
    hφ.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      (fun _ ht ↦ ray_mem_rayTube hε (le_of_lt ht))
  rw [laplaceTransformDir_apply]
  refine tendsto_ray_integral c
    (integrableOn_laplaceTransformDir (θ := θ) (M := M) (L := L) (φ := φ)
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_ hL)
  intro t ht
  have h := hexp _ (ray_mem_rayTube hε ht)
  rwa [← ray_eq, ray_norm ht, ray_eq] at h

theorem HasUpperGevrey.isUpperSum {F : PowerSeries ℂ} {s : ℝ → ℂ}
    (hs : HasUpperGevrey F s) : IsUpperSum F s := by
  obtain ⟨ha, δ, hδ, hd⟩ := hs
  refine ⟨ha, δ, hδ, fun θ hθ ↦ ?_⟩
  obtain ⟨R, hR, f, hf, hg, r, hr, he⟩ := hd θ hθ
  obtain ⟨ε, hε, M, L, hL, φ, hφ, hbound, hsum, hrep⟩ :=
    exists_borelTransform_of_hasUniformGevrey1On_borelDisc hR hf hg
  have hcos := upper_cos_pos hδ.2 hθ
  refine ⟨φ, branch_of_rayTube hε hφ hsum, min r (Real.cos θ * (R/2)),
    lt_min hr (mul_pos hcos (half_pos hR)), fun v hv ↦ ?_⟩
  obtain ⟨hvr, hvd⟩ := lt_min_iff.mp hv.2
  have hd' := re_ray_quotient_gt (half_pos hR) (θ := θ) (v := v) ⟨hv.1, hvd⟩
  have hvD : (v : ℂ) ∈ borelDisc θ (R/2) :=
    mem_borelDisc_iff.mpr ⟨Complex.ofReal_ne_zero.mpr hv.1.ne', hd'⟩
  rw [← he v ⟨hv.1, hvr⟩, hrep _ hvD]
  rw [show (1 : ℝ) / (R / 2) = 2 / R by ring] at hd'
  exact tendsto_of_rayTube _ hε hφ hbound (hL.trans_lt hd')

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction

/-!
# Finite path algebra for upper-lateral sums

Use a common smaller tangent disc for each finite calculation. The product
is justified at the level of all-orders remainder bounds before applying
Nevanlinna–Sokal. This never exchanges an infinite sector sum with a
directional Laplace integral.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction
open Set Asymptotics O4.Gevrey
noncomputable section

variable {F G : PowerSeries ℂ} {s t : ℝ → ℂ}

theorem formalCoeff_mul (F G : PowerSeries ℂ) :
    formalCoeff (F * G) = conv (ContinuousLinearMap.mul ℂ ℂ) (formalCoeff F) (formalCoeff G) := by
  funext n
  rw [formalCoeff, PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i F * PowerSeries.coeff j G) n

/-- A finite pair of expansions always admits a common smaller domain. -/
theorem HasUpperGevrey.common (hf : HasUpperGevrey F s) (hg : HasUpperGevrey G t) :
    ∃ δ ∈ Ioc (0 : ℝ) (Real.pi / 2), ∀ θ ∈ Ioo (0 : ℝ) δ,
      ∃ R > 0, ∃ f g : ℂ → ℂ,
        DifferentiableOn ℂ f (borelDisc θ R) ∧ DifferentiableOn ℂ g (borelDisc θ R) ∧
        HasUniformGevrey1On (borelDisc θ R) f (formalCoeff F) ∧
        HasUniformGevrey1On (borelDisc θ R) g (formalCoeff G) ∧
        ∃ r > (0 : ℝ), ∀ v ∈ Ioo (0 : ℝ) r, f v = s v ∧ g v = t v := by
  obtain ⟨_, α, ha, hα⟩ := hf
  obtain ⟨_, β, hb, hβ⟩ := hg
  refine ⟨min α β, ⟨lt_min ha.1 hb.1, (min_le_left _ _).trans ha.2⟩, fun θ hθ ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hθ.2
  obtain ⟨R, hR, f, hdf, hgf, a, ha, he⟩ := hα θ ⟨hθ.1, h₁⟩
  obtain ⟨S, hS, g, hdg, hgg, b, hb, he'⟩ := hβ θ ⟨hθ.1, h₂⟩
  have hmin := lt_min hR hS
  have hsub := borelDisc_mono (θ := θ) hmin (min_le_left R S)
  have hsub' := borelDisc_mono (θ := θ) hmin (min_le_right R S)
  refine ⟨min R S, hmin, f, g, hdf.mono hsub, hdg.mono hsub',
    hgf.mono_set hsub, hgg.mono_set hsub', min a b, lt_min ha hb, fun v hv ↦ ?_⟩
  exact ⟨he v ⟨hv.1, (lt_min_iff.mp hv.2).1⟩, he' v ⟨hv.1, (lt_min_iff.mp hv.2).2⟩⟩

theorem HasUpperGevrey.const (c : ℂ) :
    HasUpperGevrey (PowerSeries.C c) (fun _ ↦ c) := by
  refine ⟨analyticOnNhd_const, Real.pi / 2, ⟨half_pos Real.pi_pos, le_rfl⟩,
    fun θ _ ↦ ⟨1, one_pos, fun _ ↦ c, differentiableOn_const _, ?_, 1, one_pos,
      fun _ _ ↦ rfl⟩⟩
  have h : formalCoeff (PowerSeries.C c) = fun k ↦ if k = 0 then c else 0 :=
    funext fun k ↦ PowerSeries.coeff_C k c
  rw [h]
  exact HasUniformGevrey1On.const _ _

theorem HasUpperGevrey.add (hf : HasUpperGevrey F s) (hg : HasUpperGevrey G t) :
    HasUpperGevrey (F + G) (fun v ↦ s v + t v) := by
  obtain ⟨δ,hδ,h⟩ := hf.common hg
  refine ⟨hf.1.add hg.1, δ,hδ, fun θ hθ ↦ ?_⟩
  obtain ⟨R,hR,f,g,hf',hg',hgf,hgg,r,hr,he⟩ := h θ hθ
  refine ⟨R,hR,fun z ↦ f z + g z,hf'.add hg',?_, r,hr,fun v hv ↦
    congrArg₂ (· + ·) (he v hv).1 (he v hv).2⟩
  have e : formalCoeff (F + G) = fun i ↦ formalCoeff F i + formalCoeff G i :=
    funext fun i ↦ map_add (PowerSeries.coeff i) F G
  rw [e]
  exact hgf.add hgg

theorem HasUpperGevrey.mul (hf : HasUpperGevrey F s) (hg : HasUpperGevrey G t) :
    HasUpperGevrey (F * G) (fun v ↦ s v * t v) := by
  obtain ⟨δ,hδ,h⟩ := hf.common hg
  refine ⟨hf.1.mul hg.1, δ,hδ, fun θ hθ ↦ ?_⟩
  obtain ⟨R,hR,f,g,hf',hg',hgf,hgg,r,hr,he⟩ := h θ hθ
  refine ⟨R,hR,fun z ↦ f z * g z,hf'.mul hg',?_,r,hr,fun v hv ↦
    congrArg₂ (· * ·) (he v hv).1 (he v hv).2⟩
  rw [formalCoeff_mul]
  exact bilinear hR (ContinuousLinearMap.mul ℂ ℂ) hgf hgg

theorem HasUpperGevrey.sum {ι : Type*} (S : Finset ι)
    {P : ι → PowerSeries ℂ} {u : ι → ℝ → ℂ} (h : ∀ i, HasUpperGevrey (P i) (u i)) :
    HasUpperGevrey (∑ i ∈ S, P i) (fun v ↦ ∑ i ∈ S, u i v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasUpperGevrey.const 0
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

variable {p : WeightedBasis} {A : ℕ → ℕ → ℝ → ℂ}

/-- The Stokes multiplier is attached to each internal node, including the last. -/
theorem path_upperGevrey (h : ∀ a b, HasUpperGevrey (basisEntry p a b) (A a b))
    (a : ℕ) (ls : List ℕ) :
    HasUpperGevrey (pathProduct p a ls)
      (fun v ↦ evalPath (fun i j ↦ A i j v) a ls) := by
  induction ls generalizing a with
  | nil => exact h a 0
  | cons l ls ih =>
    exact ((h a l).mul (HasUpperGevrey.const (Complex.I * residue l))).mul (ih l)

theorem sector_upperGevrey (h : ∀ a b, HasUpperGevrey (basisEntry p a b) (A a b))
    (n : ℕ) :
    HasUpperGevrey (sector p n) (fun v ↦ evalSector (fun i j ↦ A i j v) n) := by
  have htwo : HasUpperGevrey (2 : PowerSeries ℂ) (fun _ ↦ (2 : ℂ)) := by
    simpa only [map_ofNat] using HasUpperGevrey.const 2
  exact htwo.mul (HasUpperGevrey.sum (P := fun c : Composition n ↦ pathProduct p 0 c.blocks)
    (u := fun c v ↦ evalPath (fun i j ↦ A i j v) 0 c.blocks)
    Finset.univ (fun c ↦ path_upperGevrey h 0 c.blocks))

/-- A single all-orders criterion on the edges supplies the *pinned* upper sum
for every finite sector. This does not assume multiplicativity of Borel sums. -/
theorem sector_isUpperSum (h : ∀ a b, HasUpperGevrey (basisEntry p a b) (A a b))
    (n : ℕ) :
    IsUpperSum (sector p n) (fun v ↦ evalSector (fun i j ↦ A i j v) n) :=
  (sector_upperGevrey h n).isUpperSum

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
