/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import O4.Sector.Mode
import Mathlib.Tactic.NormNum
import O4.Bethe.Plancherel
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Compactness from square-summable columns

Modified extract for Lean 4.37.0-rc1. Source is the Normed section of
TauCeti/Analysis/InnerProductSpace/HilbertSchmidt/Columns.lean, lines 61–194,
at d91980bdc255e6e50506be147ad9bcb88eb9fcc0. The original imports of
Hilbert–Schmidt energy and completion are replaced by the Mathlib dependencies
of this section. See license/TauCeti.txt for the Apache 2.0 license.
-/

open scoped InnerProductSpace ENNReal lp

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace HilbertBasis

section Normed

variable [NormedAddCommGroup F] (b : HilbertBasis ι 𝕜 E)

/-- The series `∑' i, ⟪bᵢ, x⟫ • fᵢ` defining the operator represented by `f ∈ ℓ²(ι, F)` converges
absolutely: by Cauchy–Schwarz in `ℓ²`, `∑' i, ‖⟪bᵢ, x⟫‖ ‖fᵢ‖ ≤ ‖x‖ ‖f‖`. -/
theorem summable_norm_inner_mul_norm (f : ℓ²(ι, F)) (x : E) :
    Summable fun i ↦ ‖⟪b i, x⟫_𝕜‖ * ‖f i‖ := by
  simpa [b.repr_apply_apply] using lp.summable_mul (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) (lp.toNorm (b.repr x)) (lp.toNorm f)

/-- **Cauchy–Schwarz for the column series.** `∑' i, ‖⟪bᵢ, x⟫‖ ‖fᵢ‖ ≤ ‖x‖ ‖f‖`. -/
theorem tsum_norm_inner_mul_norm_le (f : ℓ²(ι, F)) (x : E) :
    ∑' i, ‖⟪b i, x⟫_𝕜‖ * ‖f i‖ ≤ ‖x‖ * ‖f‖ := by
  simpa [b.repr_apply_apply, lp.norm_toNorm] using lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) (lp.toNorm (b.repr x)) (lp.toNorm f)

variable [NormedSpace 𝕜 F]

/-- The column series is bounded by `‖f‖ ‖x‖`. -/
theorem norm_tsum_inner_smul_le (f : ℓ²(ι, F)) (x : E) :
    ‖∑' i, ⟪b i, x⟫_𝕜 • f i‖ ≤ ‖f‖ * ‖x‖ := by
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [norm_smul] using b.summable_norm_inner_mul_norm f x
  · simpa only [norm_smul, mul_comm ‖f‖] using b.tsum_norm_inner_mul_norm_le f x

variable [CompleteSpace F]

/-- The column series `∑' i, ⟪bᵢ, x⟫ • fᵢ` converges in a complete target. -/
theorem summable_inner_smul (f : ℓ²(ι, F)) (x : E) : Summable fun i ↦ ⟪b i, x⟫_𝕜 • f i :=
  .of_norm <| by simpa only [norm_smul] using b.summable_norm_inner_mul_norm f x

/-- The **operator represented by an `ℓ²` family of columns**: relative to a Hilbert basis `(bᵢ)`
of `E`, the family `f ∈ ℓ²(ι, F)` represents `x ↦ ∑' i, ⟪bᵢ, x⟫ • fᵢ`, whose columns are
`fᵢ` (`columnOperator_apply_self`). The assignment `f ↦ T_f` is linear and bounded with norm at
most `1`. -/
noncomputable def columnOperator : ℓ²(ι, F) →L[𝕜] E →L[𝕜] F :=
  LinearMap.mkContinuous₂
    { toFun f :=
        { toFun x := ∑' i, ⟪b i, x⟫_𝕜 • f i
          map_add' x y := by
            simp only [inner_add_right, add_smul]
            exact (b.summable_inner_smul f x).tsum_add (b.summable_inner_smul f y)
          map_smul' c x := by
            simp only [inner_smul_right, mul_smul, RingHom.id_apply]
            exact tsum_const_smul'' c }
      map_add' f g := by
        ext x
        simp only [lp.coeFn_add, Pi.add_apply, smul_add, LinearMap.add_apply, LinearMap.coe_mk,
          AddHom.coe_mk]
        exact (b.summable_inner_smul f x).tsum_add (b.summable_inner_smul g x)
      map_smul' c f := by
        ext x
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_comm _ c, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        exact tsum_const_smul'' c }
    1 fun f x ↦ by rw [one_mul]; exact b.norm_tsum_inner_smul_le f x

theorem columnOperator_apply (f : ℓ²(ι, F)) (x : E) :
    b.columnOperator f x = ∑' i, ⟪b i, x⟫_𝕜 • f i :=
  (rfl)

/-- The column series sums to the value of the represented operator. -/
theorem hasSum_columnOperator_apply (f : ℓ²(ι, F)) (x : E) :
    HasSum (fun i ↦ ⟪b i, x⟫_𝕜 • f i) (b.columnOperator f x) :=
  (b.summable_inner_smul f x).hasSum

/-- **The columns of the represented operator.** `T_f bᵢ = fᵢ`. -/
@[simp]
theorem columnOperator_apply_self (f : ℓ²(ι, F)) (i : ι) : b.columnOperator f (b i) = f i := by
  classical
  rw [columnOperator_apply, tsum_eq_single i fun j hj ↦ by simp [b.orthonormal.2 hj]]
  simp [b.orthonormal.1 i]

/-- **Injectivity of the column representation.** An operator determines the `ℓ²` family of
columns representing it. -/
theorem columnOperator_injective : Function.Injective (b.columnOperator (F := F)) := fun f g h ↦
  lp.ext <| funext fun i ↦ by rw [← b.columnOperator_apply_self f, h, columnOperator_apply_self]

/-- An `ℓ²` family represents the operator `T` exactly when it is the column family of `T`. -/
theorem columnOperator_eq_iff {f : ℓ²(ι, F)} {T : E →L[𝕜] F} :
    b.columnOperator f = T ↔ ∀ i, f i = T (b i) := by
  refine ⟨fun h i ↦ by rw [← h, columnOperator_apply_self], fun h ↦ ?_⟩
  ext x
  refine (b.hasSum_columnOperator_apply f x).unique ?_
  simpa [h, b.repr_apply_apply] using (b.hasSum_repr x).mapL T

/-- **Reconstruction from columns.** An operator whose columns `i ↦ T bᵢ` are square-summable is
the operator represented by its columns. -/
theorem columnOperator_mk (T : E →L[𝕜] F) (hT : Memℓp (fun i ↦ T (b i)) 2) :
    b.columnOperator ⟨fun i ↦ T (b i), hT⟩ = T :=
  b.columnOperator_eq_iff.2 fun _ ↦ rfl

/-- **Operator-norm bound.** `‖T_f‖ ≤ ‖f‖`. -/
theorem norm_columnOperator_apply_le (f : ℓ²(ι, F)) : ‖b.columnOperator f‖ ≤ ‖f‖ :=
  (b.columnOperator f).opNorm_le_bound (norm_nonneg f) (b.norm_tsum_inner_smul_le f)

/-- The column representation `f ↦ T_f` has norm at most `1`. -/
theorem norm_columnOperator_le : ‖b.columnOperator (F := F)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- The squared columns of `T_f` sum to `‖f‖²`. -/
theorem tsum_norm_columnOperator_apply_self_sq (f : ℓ²(ι, F)) :
    ∑' i, ‖b.columnOperator f (b i)‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f).symm

/-- The family supported at one index represents a rank-one operator. -/
theorem columnOperator_single [DecidableEq ι] (i : ι) (v : F) :
    b.columnOperator (lp.single 2 i v) = (innerSL 𝕜 (b i)).smulRight v := by
  ext x
  rw [columnOperator_apply, tsum_eq_single i fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
  simp

/-- **The represented operators are compact**: `T_f` is the norm limit of the finite-rank operators
represented by the finitely supported truncations of `f`. -/
theorem isCompactOperator_columnOperator (f : ℓ²(ι, F)) :
    IsCompactOperator (b.columnOperator f) := by
  classical
  have hsum := (lp.hasSum_single ENNReal.ofNat_ne_top f).mapL b.columnOperator
  refine isCompactOperator_of_tendsto hsum (.of_forall fun s ↦ ?_)
  refine (compactOperator (RingHom.id 𝕜) E F).sum_mem fun i _ ↦ ?_
  rw [columnOperator_single]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 (b i))).clm_comp
    ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (f i))

end Normed

end HilbertBasis

/-!
# Compactness from a square-integrable row estimate

Use the square-summable column construction of Tau Ceti. The kernel estimate
below adapts the Parseval argument of Google DeepMind's
`PaperLib/Analysis/IntegralEquation/HilbertSchmidtNorm.lean` (lines 95–136,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819, Apache-2.0).
Using finite sets of columns avoids a separability assumption and gives
an upper bound without constructing the operator a second time.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ENNReal lp
noncomputable section

/-- Bessel estimate for the bilinear integral of a complex row against a basis. -/
theorem row_bessel {ι : Type*} (b : HilbertBasis ι ℂ Continuum)
    {f : ℝ → ℂ} (hf : MemLp f 2 Carleman.μ) (s : Finset ι) :
    ∑ i ∈ s, ‖∫ u, f u * b i u ∂Carleman.μ‖ ^ 2 ≤
      ∫ u, ‖f u‖ ^ 2 ∂Carleman.μ := by
  let k : Continuum := hf.star.toLp (star f)
  have he : ⇑k =ᵐ[Carleman.μ] star f := hf.star.coeFn_toLp
  have hinner (i : ι) : ⟪k, b i⟫_ℂ = ∫ u, f u * b i u ∂Carleman.μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he] with u hu
    rw [hu, Pi.star_apply, RCLike.star_def, RCLike.inner_apply', starRingEnd_self_apply]
  calc
    _ = ∑ i ∈ s, ‖⟪b i, k⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hinner i, norm_inner_symm]
    _ ≤ ∑' i, ‖⟪b i, k⟫_ℂ‖ ^ 2 := (b.summable_norm_inner_sq k).sum_le_tsum s
      fun _ _ => sq_nonneg _
    _ = ‖k‖ ^ 2 := b.tsum_norm_inner_sq k
    _ = _ := by
      rw [Bethe.lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [he] with u hu
      rw [hu, Pi.star_apply, norm_star]

/-- A uniform bound on the sum of squared column norms gives a compact operator. -/
theorem compact_of_column_bound {ι : Type*} (b : HilbertBasis ι ℂ Continuum)
    {T : Continuum →L[ℂ] Continuum} {C : ℝ}
    (h : ∀ s : Finset ι, ∑ i ∈ s, ‖T (b i)‖ ^ 2 ≤ C) : IsCompactOperator T := by
  have hs := summable_of_sum_le (f := fun i => ‖T (b i)‖ ^ 2) (fun _ => sq_nonneg _) h
  have hm : Memℓp (fun i => T (b i)) 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
  rw [← b.columnOperator_mk T hm]
  exact b.isCompactOperator_columnOperator _

/-- Hilbert–Schmidt criterion stated for an already constructed bounded map.
It suffices to have almost-everywhere equality of representatives, separately
for each input. -/
theorem compact_of_kernel {T : Continuum →L[ℂ] Continuum}
    {K : ℝ → ℝ → ℂ} {M : ℝ → ℝ}
    (hT : ∀ x : Continuum, ⇑(T x) =ᵐ[Carleman.μ] fun t => ∫ u, K t u * x u ∂Carleman.μ)
    (hK : ∀ t > (0 : ℝ), MemLp (K t) 2 Carleman.μ)
    (hbound : ∀ t > (0 : ℝ), (∫ u, ‖K t u‖ ^ 2 ∂Carleman.μ) ≤ M t)
    (hM : Integrable M Carleman.μ) : IsCompactOperator T := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ Continuum
  refine compact_of_column_bound b (C := ∫ t, M t ∂Carleman.μ) fun s => ?_
  have hi (i : w) : Integrable (fun t => ‖T (b i) t‖ ^ 2) Carleman.μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have he : ∀ᵐ t ∂Carleman.μ, ∀ i : s,
      T (b i.val) t = ∫ u, K t u * b i.val u ∂Carleman.μ :=
    ae_all_iff.mpr fun i => hT (b i.val)
  calc
    _ = ∫ t, ∑ i ∈ s, ‖T (b i) t‖ ^ 2 ∂Carleman.μ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      exact Finset.sum_congr rfl fun i _ => Bethe.lp_norm_sq_eq_integral (T (b i))
    _ ≤ _ := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hM ?_
      filter_upwards [he, Carleman.ae_pos] with t ht ht₀
      refine le_trans ?_ ((row_bessel b (hK t ht₀) s).trans (hbound t ht₀))
      exact le_of_eq (Finset.sum_congr rfl fun i hi' => congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (ht ⟨i, hi'⟩))

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
