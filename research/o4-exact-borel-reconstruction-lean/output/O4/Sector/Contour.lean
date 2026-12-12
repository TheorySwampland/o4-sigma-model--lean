module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import O4.Sector.Mode
public import O4.Sector.Reconstruction
public import O4.Sector.Gap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Swapping the factors of the contour operator

The two operators may act on different Banach spaces. In the application,
`U` is the tilted Laplace transform and `Z` includes the contour multiplier.
The formulas are identities of bounded maps and require no termwise expansion.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open ContinuousLinearMap
noncomputable section

variable {𝕜 E H F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem map_inverse_apply {A : H →L[𝕜] H} (hu : IsUnit A) (v : H) :
    A (Ring.inverse A v) = v := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]

theorem inverse_map_apply {A : H →L[𝕜] H} (hu : IsUnit A) (v : H) :
    Ring.inverse A (A v) = v := by
  rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]

variable {U : H →L[𝕜] E} {Z : E →L[𝕜] H}

/-- Candidate inverse on the contour space from the inverse on the Hankel space. -/
def swappedInverse (U : H →L[𝕜] E) (Z : E →L[𝕜] H) : E →L[𝕜] E :=
  1 - U ∘L Ring.inverse (1 + Z ∘L U) ∘L Z

theorem swapped_right (hu : IsUnit (1 + Z ∘L U)) :
    (1 + U ∘L Z) * swappedInverse U Z = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  let y := Ring.inverse (1 + Z ∘L U) (Z x)
  have hy : y + Z (U y) = Z x := map_inverse_apply hu (Z x)
  change x - U y + U (Z (x - U y)) = x
  have hsub : Z x - Z (U y) = y := sub_eq_iff_eq_add.mpr hy.symm
  rw [map_sub, hsub, sub_add_cancel]

theorem swapped_left (hu : IsUnit (1 + Z ∘L U)) :
    swappedInverse U Z * (1 + U ∘L Z) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have hy : Ring.inverse (1 + Z ∘L U) (Z x + Z (U (Z x))) = Z x :=
    inverse_map_apply hu (Z x)
  change x + U (Z x) - U (Ring.inverse (1 + Z ∘L U) (Z (x + U (Z x)))) = x
  rw [map_add, hy, add_sub_cancel_right]

theorem swapped_unit (hu : IsUnit (1 + Z ∘L U)) : IsUnit (1 + U ∘L Z) :=
  ⟨⟨_, swappedInverse U Z, swapped_right hu, swapped_left hu⟩, rfl⟩

theorem swapped_unit_iff : IsUnit (1 + U ∘L Z) ↔ IsUnit (1 + Z ∘L U) :=
  ⟨swapped_unit, swapped_unit⟩

/-- Bounded Woodbury identity between the two spaces. -/
theorem swapped_inverse (hu : IsUnit (1 + Z ∘L U)) :
    Ring.inverse (1 + U ∘L Z) = 1 - U ∘L Ring.inverse (1 + Z ∘L U) ∘L Z := by
  change _ = swappedInverse U Z
  calc
    _ = Ring.inverse (1 + U ∘L Z) * ((1 + U ∘L Z) * swappedInverse U Z) := by
      rw [swapped_right hu, mul_one]
    _ = _ := Ring.inverse_mul_cancel_left _ _ (swapped_unit hu)

/-- The push-through identity identifies the negative-index sources. -/
theorem swapped_push (hu : IsUnit (1 + Z ∘L U)) (v : H) :
    Ring.inverse (1 + U ∘L Z) (U v) = U (Ring.inverse (1 + Z ∘L U) v) := by
  let y := Ring.inverse (1 + Z ∘L U) v
  have hy : y + Z (U y) = v := map_inverse_apply hu v
  have hu' : (1 + U ∘L Z) (U y) = U v := by
    change U y + U (Z (U y)) = U v
    rw [← map_add, hy]
  rw [← hu', inverse_map_apply (swapped_unit hu)]

theorem analytic_operator_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {L : P → E →L[𝕜] F} {v : P → E} {x : P}
    (hL : AnalyticAt 𝕜 L x) (hv : AnalyticAt 𝕜 v x) :
    AnalyticAt 𝕜 (fun y => L y (v y)) x :=
  ((ContinuousLinearMap.apply 𝕜 F).analyticAt_bilinear (v x, L x)).comp₂ hv hL

theorem analytic_operator_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {L : P → E →L[𝕜] F} {K : P → H →L[𝕜] E} {x : P}
    (hL : AnalyticAt 𝕜 L x) (hK : AnalyticAt 𝕜 K x) :
    AnalyticAt 𝕜 (fun y => L y ∘L K y) x :=
  ((compL 𝕜 H E F).analyticAt_bilinear (L x, K x)).comp₂ hL hK

/-- Holomorphic dependence of the continuum inverse under the Hankel-space
invertibility condition. The factors themselves need only be analytic locally. -/
theorem analytic_swapped_inverse [CompleteSpace E]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {U : P → H →L[𝕜] E} {Z : P → E →L[𝕜] H} {x : P}
    (hU : AnalyticAt 𝕜 U x) (hZ : AnalyticAt 𝕜 Z x)
    (hu : IsUnit (1 + Z x ∘L U x)) :
    AnalyticAt 𝕜 (fun y => Ring.inverse (1 + U y ∘L Z y)) x := by
  have hi : AnalyticAt 𝕜 Ring.inverse (1 + U x ∘L Z x) :=
    analyticAt_inverse (swapped_unit hu).unit
  exact hi.comp_of_eq (analyticAt_const.fun_add (analytic_operator_comp hU hZ)) rfl

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

/-!
# From the contour equation to the compressed energy

The contour and Hankel spaces may differ. `U` maps the Hankel space to the
contour space. `Z` maps in the other direction. The source and output at a
negative index are determined by the same exponential mode.

The theorem assumes explicit operator and boundary identities. Nothing here
identifies a contour entry with the Borel transform or a compressed energy
with the independent Bethe observable.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

/-- The zeroth coefficient in each edge, with the exact BBV indices. -/
def constantEdge (a b : ℕ) : ℂ := ((index a + index b)⁻¹ : ℝ)

theorem constantEdge_zero : constantEdge 0 0 = 1 / 2 := by
  norm_num [constantEdge, index]

theorem constantEdge_zero_succ (j : ℕ) : constantEdge 0 (j + 1) = poleValue j := by
  simp [constantEdge, index, poleValue, sub_eq_add_neg]

theorem constantEdge_succ_zero (j : ℕ) : constantEdge (j + 1) 0 = poleValue j := by
  rw [← constantEdge_zero_succ, constantEdge, constantEdge, add_comm]

theorem index_succ_rate (j : ℕ) : index (j + 1) = -rate j := by
  simp [index, rate]

theorem constantEdge_succ_succ (j k : ℕ) :
    constantEdge (j + 1) (k + 1) = -⟪mode k, mode j⟫_ℂ := by
  rw [constantEdge, mode_gram, index_succ_rate, index_succ_rate,
    ← neg_add, inv_neg, Complex.ofReal_neg, add_comm (rate j)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A positive source `u` and the negative sources `-U eⱼ`. -/
def contourSource (U : Continuum →L[ℂ] F) (u : F) : ℕ → F
  | 0 => u
  | j + 1 => -U (mode j)

/-- A positive output `l` and the negative tests `-⟪eⱼ, Z ·⟫`. -/
def contourTest (Z : F →L[ℂ] Continuum) (l : F →L[ℂ] ℂ) : ℕ → F →L[ℂ] ℂ
  | 0 => l
  | j + 1 => -(innerSL ℂ (mode j) ∘L Z)

/-- Array associated with the factorized contour equation. -/
def contourEntry (U : Continuum →L[ℂ] F) (Z : F →L[ℂ] Continuum)
    (u : F) (l : F →L[ℂ] ℂ) (a b : ℕ) : ℂ :=
  constantEdge a b +
    contourTest Z l b (Ring.inverse (1 + U ∘L Z) (contourSource U u a))

/-- Both factorizations give exactly the same edges at all pairs of labels. -/
theorem contourEntry_eq_hankelEntry {U : Continuum →L[ℂ] F} {Z : F →L[ℂ] Continuum}
    (u : F) (l : F →L[ℂ] ℂ) (hu : IsUnit (1 + Z ∘L U)) :
    contourEntry U Z u l =
      hankelEntry (Ring.inverse (1 + Z ∘L U)) mode (Z u) (l ∘L U) (l u) := by
  let R := Ring.inverse (1 + Z ∘L U)
  let P := Ring.inverse (1 + U ∘L Z)
  have hPu : P u = u - U (R (Z u)) := by
    unfold P R
    rw [swapped_inverse hu]
    rfl
  have hZ : Z (P u) = R (Z u) := (swapped_push (swapped_unit hu) u).symm
  have hP (j : ℕ) : P (-U (mode j)) = -U (R (mode j)) := by
    rw [map_neg]
    exact congrArg Neg.neg (swapped_push hu _)
  funext a b
  cases a with
  | zero =>
    cases b with
    | zero =>
      change constantEdge 0 0 + l (P u) = 1 / 2 + l u - l (U (R (Z u)))
      rw [constantEdge_zero, hPu, map_sub, add_sub_assoc]
    | succ k =>
      change constantEdge 0 (k + 1) + -⟪mode k, Z (P u)⟫_ℂ =
        poleValue k - ⟪mode k, R (Z u)⟫_ℂ
      rw [constantEdge_zero_succ, hZ, sub_eq_add_neg]
  | succ j =>
    cases b with
    | zero =>
      change constantEdge (j + 1) 0 + l (P (-U (mode j))) = poleValue j - l (U (R (mode j)))
      rw [constantEdge_succ_zero, hP, map_neg, sub_eq_add_neg]
    | succ k =>
      change constantEdge (j + 1) (k + 1) + -⟪mode k, Z (P (-U (mode j)))⟫_ℂ =
        -⟪mode k, R (mode j)⟫_ℂ
      have he : R (mode j) + Z (U (R (mode j))) = mode j := map_inverse_apply hu _
      have he' : ⟪mode k, R (mode j)⟫_ℂ + ⟪mode k, Z (U (R (mode j)))⟫_ℂ =
          ⟪mode k, mode j⟫_ℂ := by rw [← inner_add_right, he]
      rw [constantEdge_succ_succ, hP, map_neg, inner_neg_right, neg_neg, ← he']
      ring

/-- Local holomorphic dependence at any invertible parameter. -/
theorem contourEntry_analyticAt [CompleteSpace F]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {U : P → Continuum →L[ℂ] F} {Z : P → F →L[ℂ] Continuum}
    {u : P → F} {l : P → F →L[ℂ] ℂ} {z : P}
    (hU : AnalyticAt ℂ U z) (hZ : AnalyticAt ℂ Z z)
    (hu : AnalyticAt ℂ u z) (hl : AnalyticAt ℂ l z)
    (hi : IsUnit (1 + Z z ∘L U z)) (a b : ℕ) :
    AnalyticAt ℂ (fun t => contourEntry (U t) (Z t) (u t) (l t) a b) z := by
  have hs : AnalyticAt ℂ (fun t => contourSource (U t) (u t) a) z := by
    cases a with
    | zero => exact hu
    | succ j => exact (analytic_operator_apply hU (analyticAt_const (v := mode j))).neg
  have ht : AnalyticAt ℂ (fun t => contourTest (Z t) (l t) b) z := by
    cases b with
    | zero => exact hl
    | succ j =>
      exact (analytic_operator_comp (analyticAt_const (v := innerSL ℂ (mode j))) hZ).neg
  exact analyticAt_const.add (analytic_operator_apply ht
    (analytic_operator_apply (analytic_swapped_inverse hU hZ hi) hs))

/-- Direct link between contour boundary data and the full sector sum. -/
theorem contour_reconstruction {B δ : ℝ} {A : Continuum →L[ℂ] Continuum}
    {U : Continuum →L[ℂ] F} {Z : F →L[ℂ] Continuum} {u : F} {l : F →L[ℂ] ℂ}
    {W : Continuum} {J : ℂ} (hB : 0 < B) (hA : HasGap A δ) (hs : IsSelfAdjoint A)
    (hD : 1 + Z ∘L U = dissipative A (synthesis B))
    (hW : W = Z u + Complex.I • synthesis B (poleVector B))
    (hl : ∀ x : Continuum, ⟪W, x⟫_ℂ = l (U x) +
      Complex.I * ⟪poleVector B, (synthesis B).adjoint x⟫_ℂ)
    (hJ : J = l u + Complex.I * scalarCorrection B - Complex.I * (nu B : ℂ)) :
    Summable (fun n => nu B ^ (2 * n) * ‖evalSector (contourEntry U Z u l) n‖) ∧
      compressed A W J = -2 * Complex.I * (nu B : ℂ) +
        ∑' n, (nu B : ℂ) ^ (2 * n) * evalSector (contourEntry U Z u l) n := by
  have hi : IsUnit (1 + Z ∘L U) := by
    rw [hD]
    exact (hA.damped (synthesis B)).isUnit
  rw [contourEntry_eq_hankelEntry u l hi, hD]
  rw [scalarCorrection_eq hB] at hJ
  exact reconstruction (f := l ∘L U) hB hA hs mode_norm_le (synthesis_unit hB)
    (poleVector_apply hB) hW hl hJ

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

/-!
# Passing boundary identities from kernels to operators

The Hankel kernel, one-source kernel and scalar are the three independent
boundary identities. Once they are obtained by deformation, the correction
operators, the inverse and the weighted sum are determined.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- An integral kernel acts pointwise almost everywhere on the half-line. -/
def HasHankelKernel (X : Continuum →L[ℂ] Continuum) (k : ℝ → ℂ) : Prop :=
  ∀ x : Continuum, ⇑(X x) =ᵐ[Carleman.μ]
    fun t => ∫ s in Ioi (0 : ℝ), k (t + s) * x s

variable {B : ℝ} {X T : Continuum →L[ℂ] Continuum} {W g : Continuum}
  {k h : ℝ → ℂ}

theorem damping_section (hB : 0 < B) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun s => dampingKernel B (t + s)) 2 Carleman.μ := by
  obtain ⟨y, hy⟩ := probe_exists hB ht
  exact (Lp.memLp (synthesis B y)).ae_eq (probe_synthesis hB hy)

theorem kernel_integral (hB : 0 < B) (x : Continuum) {t : ℝ} (ht : 0 < t)
    (hk : MemLp (fun s => k (t + s)) 2 Carleman.μ)
    (hb : ∀ u > (0 : ℝ), h u = k u - Complex.I * dampingKernel B u) :
    (∫ s in Ioi (0 : ℝ), h (t + s) * x s) =
      (∫ s in Ioi (0 : ℝ), k (t + s) * x s) -
      Complex.I * ∫ s in Ioi (0 : ℝ), dampingKernel B (t + s) * x s := by
  have hd : Integrable (fun s => dampingKernel B (t + s) * x s) Carleman.μ :=
    (damping_section hB ht.le).integrable_mul (Lp.memLp x)
  have hkx : Integrable (fun s => k (t + s) * x s) Carleman.μ :=
    hk.integrable_mul (Lp.memLp x)
  rw [← integral_const_mul, ← integral_sub hkx (hd.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [Carleman.ae_pos] with s hs
  rw [hb _ (add_pos ht hs), sub_mul, mul_assoc]

/-- A scalar residue expansion for the kernel gives the bounded operator identity. -/
theorem kernel_identity (hB : 0 < B) (hX : HasHankelKernel X k) (hT : HasHankelKernel T h)
    (hk : ∀ t > (0 : ℝ), MemLp (fun s => k (t + s)) 2 Carleman.μ)
    (hb : ∀ t > (0 : ℝ), h t = k t - Complex.I * dampingKernel B t) :
    1 + T = dissipative (1 + X) (synthesis B) := by
  let V := synthesis B
  have he : T = X - Complex.I • (V ∘L V.adjoint) := by
    apply ContinuousLinearMap.ext
    intro x
    change T x = X x - Complex.I • V (V.adjoint x)
    apply Lp.ext
    filter_upwards [Carleman.ae_pos, hT x, hX x, dampingKernel_apply hB x,
      Lp.coeFn_sub (X x) (Complex.I • V (V.adjoint x)),
      Lp.coeFn_smul Complex.I (V (V.adjoint x))] with t ht htx hxx hd hs hm
    rw [hs, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul, htx, hxx]
    change (∫ s in Ioi (0 : ℝ), h (t + s) * x s) =
      (∫ s in Ioi (0 : ℝ), k (t + s) * x s) -
        Complex.I * synthesis B ((synthesis B).adjoint x) t
    rw [hd]
    exact kernel_integral hB x ht (hk t ht) hb
  rw [he, dissipative, add_sub_assoc]

theorem source_identity (hB : 0 < B)
    (hg : ∀ᵐ t ∂Carleman.μ, g t = W t - Complex.I * sourceCorrection B t) :
    W = g + Complex.I • synthesis B (poleVector B) := by
  let z := synthesis B (poleVector B)
  apply Lp.ext
  filter_upwards [hg, synthesis_pole_ae hB, Lp.coeFn_add g (Complex.I • z),
    Lp.coeFn_smul Complex.I z] with t ht hz ha hm
  rw [ha, Pi.add_apply, hm, Pi.smul_apply, smul_eq_mul, ht]
  change _ = _ + Complex.I * synthesis B (poleVector B) t
  rw [hz, sub_add_cancel]

/-- The contour pairing is bilinear. Both vectors on the real side are real,
so the correction converts it to a Hermitian Hilbert pairing. -/
theorem output_identity (hB : 0 < B)
    (hW : W = g + Complex.I • synthesis B (poleVector B))
    (hreal : ∀ᵐ t ∂Carleman.μ, conj (W t) = W t) (x : Continuum) :
    ⟪W, x⟫_ℂ = (∫ t in Ioi (0 : ℝ), g t * x t) +
      Complex.I * ⟪poleVector B, (synthesis B).adjoint x⟫_ℂ := by
  let z := synthesis B (poleVector B)
  have hi : Integrable (fun t => g t * x t) Carleman.μ := (Lp.memLp g).integrable_mul (Lp.memLp x)
  have hj := (L2.integrable_inner (𝕜 := ℂ) z x).const_mul Complex.I
  rw [adjoint_inner_right, L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_add hi hj]
  refine integral_congr_ae ?_
  have hw : ∀ᵐ t ∂Carleman.μ, W t = g t + Complex.I * z t := by
    rw [hW]
    filter_upwards [Lp.coeFn_add g (Complex.I • z), Lp.coeFn_smul Complex.I z] with t ha hm
    rw [ha, Pi.add_apply, hm, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hw, hreal, synthesis_pole_ae hB] with t ht hr hz
  have hz' : conj (z t) = z t := by
    change conj (synthesis B (poleVector B) t) = _
    rw [hz, conj_sourceCorrection]
  change ⟪W t, x t⟫_ℂ = g t * x t + Complex.I * ⟪z t, x t⟫_ℂ
  rw [RCLike.inner_apply', RCLike.inner_apply', hr, hz', ht, add_mul, mul_assoc]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Compressed reconstruction from the scalar boundary data and a gap. -/
theorem boundary_reconstruction {δ : ℝ} {U : Continuum →L[ℂ] F}
    {Z : F →L[ℂ] Continuum} {u : F} {l : F →L[ℂ] ℂ} {J : ℂ}
    (hB : 0 < B) (hA : HasGap (1 + X) δ) (hs : IsSelfAdjoint X)
    (hX : HasHankelKernel X k) (hZU : HasHankelKernel (Z ∘L U) h)
    (hk : ∀ t > (0 : ℝ), MemLp (fun s => k (t + s)) 2 Carleman.μ)
    (hb : ∀ t > (0 : ℝ), h t = k t - Complex.I * dampingKernel B t)
    (hg : ∀ᵐ t ∂Carleman.μ, Z u t = W t - Complex.I * sourceCorrection B t)
    (hreal : ∀ᵐ t ∂Carleman.μ, conj (W t) = W t)
    (hl : ∀ x : Continuum, l (U x) = ∫ t in Ioi (0 : ℝ), Z u t * x t)
    (hJ : J = l u + Complex.I * scalarCorrection B - Complex.I * (nu B : ℂ)) :
    Summable (fun n => nu B ^ (2 * n) * ‖evalSector (contourEntry U Z u l) n‖) ∧
      compressed (1 + X) W J = -2 * Complex.I * (nu B : ℂ) +
        ∑' n, (nu B : ℂ) ^ (2 * n) * evalSector (contourEntry U Z u l) n := by
  have hW := source_identity hB hg
  have hs' : IsSelfAdjoint (1 + X) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change ⟪x + X x, y⟫_ℂ = ⟪x, y + X y⟫_ℂ
    rw [inner_add_left, inner_add_right]
    exact congrArg (⟪x, y⟫_ℂ + ·) (hs.isSymmetric x y)
  refine contour_reconstruction hB hA hs'
    (kernel_identity hB hX hZU hk hb) hW ?_ hJ
  intro x
  rw [hl]
  exact output_identity hB hW hreal x

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
