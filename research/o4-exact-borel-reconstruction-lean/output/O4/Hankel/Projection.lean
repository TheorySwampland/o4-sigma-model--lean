module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import O4.Sector.Reconstruction
public import O4.Borel.Upper
public import O4.Bethe.Density
public import O4.Carleman.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# An exact Hilbert-space reduction of the physical Fourier equation

In the application, `N` is the Fourier isometry of one half-line into the
boundary space, `p` is the reflected exponential source, and `J` is the
self-adjoint reflection followed by the Wiener–Hopf multiplier and shift.
The equation is tested against this same half-line and then against `p`.
There is no assumption about the Borel sums of any sector.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def block (N : H →L[ℂ] K) (J : K →L[ℂ] K) : H →L[ℂ] H :=
  N.adjoint ∘L J ∘L N

def forcing (N : H →L[ℂ] K) (J : K →L[ℂ] K) (p : K) : H :=
  N.adjoint (J p)

variable {N : H →L[ℂ] K} {J : K →L[ℂ] K} {p Y : K} {x : H}

theorem inner_block (N : H →L[ℂ] K) (J : K →L[ℂ] K) (u v : H) :
    ⟪u, block N J v⟫_ℂ = ⟪N u, J (N v)⟫_ℂ := N.adjoint_inner_right u _

theorem inner_forcing (N : H →L[ℂ] K) (J : K →L[ℂ] K) (p : K) (u : H) :
    ⟪u, forcing N J p⟫_ℂ = ⟪N u, J p⟫_ℂ := N.adjoint_inner_right u _

theorem block_selfAdjoint (N : H →L[ℂ] K) (hJ : IsSelfAdjoint J) :
    IsSelfAdjoint (block N J) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪N.adjoint (J (N u)), v⟫_ℂ = ⟪u, N.adjoint (J (N v))⟫_ℂ
  rw [adjoint_inner_left, adjoint_inner_right]
  exact hJ.isSymmetric (N u) (N v)

theorem norm_block_le (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ ≤ 1) : ‖block N J‖ ≤ 1 := by
  unfold block
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  have hm : ‖J ∘L N‖ ≤ 1 := (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg N) hJ).trans hN)
  exact (mul_le_of_le_one_left (norm_nonneg _) hN).trans hm

/-- `Y` and `p` are orthogonal to the compressed half-line. The unknown
regular part of the Fourier solution has the form `-N x`. -/
theorem projected_equation (hN : ∀ v, N.adjoint (N v) = v) (hp : N.adjoint p = 0)
    (hY : N.adjoint Y = 0) (he : Y = (p - N x) + J (p - N x)) :
    (1 + block N J) x = forcing N J p := by
  rw [he] at hY
  simp only [map_add, map_sub, hp, hN, zero_sub] at hY
  change x + N.adjoint (J (N x)) = N.adjoint (J p)
  calc
    _ = N.adjoint (J p) - (-x + (N.adjoint (J p) - N.adjoint (J (N x)))) := by abel
    _ = _ := by rw [hY, sub_zero]

/-- Exact diagonal formula. The coefficient 1 is twice the norm square of
the unit-decay source; the second term is the reflected source pairing. -/
theorem projected_energy (hJ : IsSelfAdjoint J) (hN : ∀ v, N.adjoint (N v) = v)
    (hp : N.adjoint p = 0) (hp₂ : ⟪p,p⟫_ℂ = 1 / 2) (hY : N.adjoint Y = 0)
    (he : Y = (p - N x) + J (p - N x)) (hu : IsUnit (1 + block N J)) :
    2 * ⟪p, Y⟫_ℂ = 1 + 2 * ⟪p, J p⟫_ℂ -
      2 * ⟪forcing N J p, Ring.inverse (1 + block N J) (forcing N J p)⟫_ℂ := by
  have hleft : Ring.inverse (1 + block N J) (forcing N J p) = x := by
    rw [← projected_equation hN hp hY he, ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  have hzero : ⟪p, N x⟫_ℂ = 0 := by rw [← N.adjoint_inner_left, hp, inner_zero_left]
  have hpj : ⟪p, J (N x)⟫_ℂ = ⟪forcing N J p, x⟫_ℂ := by
    rw [forcing, N.adjoint_inner_left]
    exact (hJ.isSymmetric p (N x)).symm
  rw [hleft, he, map_sub, inner_add_right, inner_sub_right, inner_sub_right, hp₂, hzero, hpj]
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Hankel

/-!
# Reduction to a Fourier realization and estimates on individual edges

This is a conditional theorem. The real equation and the formal basis
are solved independently. The remaining input consists of the projected
Fourier equation, a positive lower bound, and a formula for each edge
together with its holomorphic asymptotic estimates.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction
open scoped InnerProductSpace
noncomputable section

namespace Hankel

/-- At a fixed rapidity the continuum and frequency spaces may be any
two complex Hilbert spaces. There are no axioms attached to these data. -/
structure Model (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  N : H →L[ℂ] K
  J : K →L[ℂ] K
  p : K
  e : ℕ → H
  V : Sector.Channel →L[ℂ] H
  d : Sector.Channel

namespace Model
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def A (D : Model H K) : H →L[ℂ] H := 1 + block D.N D.J

def source (D : Model H K) := forcing D.N D.J D.p

def direct (D : Model H K) := ⟪D.p, D.J D.p⟫_ℂ

def edge (D : Model H K) (B : ℝ) : ℕ → ℕ → ℂ :=
  Sector.hankelEntry (Ring.inverse (Sector.dissipative D.A D.V)) D.e
    (D.source - Complex.I • D.V D.d)
    (innerSL ℂ D.source - Complex.I • (innerSL ℂ D.d ∘L D.V.adjoint))
    (D.direct - Complex.I * ⟪D.d,D.d⟫_ℂ + Complex.I * (nu B : ℂ))

structure Valid (D : Model H K) (B : ℝ) : Prop where
  reflection : IsSelfAdjoint D.J
  isometry : ∀ x, D.N.adjoint (D.N x) = x
  orthogonal : D.N.adjoint D.p = 0
  mass : ⟪D.p,D.p⟫_ℂ = 1 / 2
  gap : ∃ δ, Sector.HasGap D.A δ
  bounded : ∃ E : ℝ, ∀ j, ‖D.e j‖ ≤ E
  synthesis : ∀ j, D.V (Sector.unitVector j) = residueWeight B j • D.e j
  pole : ∀ j, D.d j = residueWeight B j * Sector.poleValue j

/-- The Bethe trace is matched against the opposite half-line and one
source vector. This predicate mentions no power series or sector sum. -/
def Matches (D : Model H K) {B : ℝ} (χ : RapiditySpace B) : Prop :=
  ∃ Y : K, ∃ x : H, D.N.adjoint Y = 0 ∧
    Y = (D.p - D.N x) + D.J (D.p - D.N x) ∧
    (energy B χ : ℂ) = 2 * ⟪D.p,Y⟫_ℂ

variable {D : Model H K} {B : ℝ}

theorem Valid.series (h : D.Valid B) (hB : 0 < B) :
    Summable (fun n : ℕ => nu B ^ (2*n) * ‖evalSector (D.edge B) n‖) ∧
      Sector.compressed D.A D.source D.direct = -2 * Complex.I * (nu B : ℂ) +
        ∑' n : ℕ, (nu B : ℂ) ^ (2*n) * evalSector (D.edge B) n := by
  obtain ⟨_,hgap⟩ := h.gap
  obtain ⟨_,he⟩ := h.bounded
  have hs : IsSelfAdjoint D.A := (IsSelfAdjoint.one _).add (block_selfAdjoint D.N h.reflection)
  unfold edge
  refine Sector.reconstruction (e := D.e) (V := D.V) (d := D.d) (W := D.source)
    (J := D.direct) hB hgap hs he h.synthesis h.pole ?_ ?_ ?_
  · exact (sub_add_cancel _ _).symm
  · intro x
    simp only [_root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, sub_add_cancel]
  · ring

theorem Valid.observed (h : D.Valid B) {χ : RapiditySpace B} (hm : D.Matches χ) :
    (energy B χ : ℂ) = Sector.compressed D.A D.source D.direct := by
  obtain ⟨Y,x,hY,hx,hχ⟩ := hm
  obtain ⟨_,hgap⟩ := h.gap
  exact hχ.trans (projected_energy h.reflection h.isometry h.orthogonal h.mass hY hx hgap.isUnit)

end Model
end Hankel

/-- Conditional reduction with the exact quantifiers, powers and complex
identity of the pinned problem. The stated hypotheses still require proofs
for the physical Fourier and contour operators. -/
theorem reconstruction_of_model {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (D : ℝ → Hankel.Model H K) (F : ℕ → ℕ → ℝ → ℂ)
    (hg : ∀ a b, HasUpperGevrey (basisEntry Carleman.basis a b) (F a b))
    (hv : ∀ B : ℝ, 0 < B → (D B).Valid B)
    (hm : ∀ B : ℝ, 0 < B → ∀ χ : RapiditySpace B, IsRapidityDensity B χ → (D B).Matches χ)
    (he : ∀ B : ℝ, 0 < B → (fun i j ↦ F i j (coupling B)) = (D B).edge B) :
    ∃ (p : WeightedBasis) (s : ℕ → ℝ → ℂ),
      IsPerturbativeBasis p ∧
      (∀ n, IsUpperSum (sector p n) (s n)) ∧
      ∀ B : ℝ, 0 < B → ∃ χ : RapiditySpace B, IsRapidityDensity B χ ∧
        Summable (fun n : ℕ => nu B ^ (2 * n) * ‖s n (coupling B)‖) ∧
        (energy B χ : ℂ) = -2 * Complex.I * (nu B : ℂ) +
          ∑' n : ℕ, (nu B : ℂ) ^ (2 * n) * s n (coupling B) := by
  refine ⟨Carleman.basis, fun n v ↦ evalSector (fun i j ↦ F i j v) n,
    Carleman.isBasis, sector_isUpperSum hg, fun B hB ↦ ?_⟩
  obtain ⟨χ,hχ,_⟩ := existsUnique_rapidityDensity hB
  have hd := hv B hB
  obtain ⟨hs,h⟩ := hd.series hB
  refine ⟨χ,hχ,?_⟩
  rw [← he B hB] at hs h
  exact ⟨hs,(hd.observed (hm B hB χ hχ)).trans h⟩

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
