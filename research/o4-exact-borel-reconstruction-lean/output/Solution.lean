module

public import O4.Carleman.Cone
public import O4.Sector.Matching
public import O4.Hankel.Energy
public import O4.Hankel.Representation
public import O4.Bethe.Density
public import O4.Borel.Upper
import Mathlib.Tactic.Ring

/-!
# O(4) reconstruction

The physical entries use one fixed ray on the full physical interval.
For each admissible direction they agree with the rotated Carleman solution
on a possibly shorter initial interval. The Fourier model comes from the
independent finite-interval Bethe density. The proof imports the pinned
definitions and does not import the challenge.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction
noncomputable section

/-- Inverse of the specified coupling. -/
def rapidity (v : ℝ) : ℝ := v⁻¹ / 2 - Real.log 2

theorem rapidity_coupling (B : ℝ) : rapidity (coupling B) = B := by
  rw [rapidity, coupling, inv_inv]
  ring

/-- The values at all positive couplings come from one fixed physical ray. -/
def physicalEdge (a b : ℕ) (v : ℝ) : ℂ := Sector.fixedEntry (rapidity v) a b

theorem physicalEdge_analytic (a b : ℕ) :
    AnalyticOnNhd ℝ (physicalEdge a b) physicalInterval := by
  intro v hv
  apply Sector.analyticAt_fixedEntry _ hv a b
  intro B hB
  exact ⟨Hankel.X B, _, Hankel.X_gap hB,
    (Hankel.represents (ρ := 1 + Complex.I) hB (by simp) (by simp)).kernel⟩

theorem physicalEdge_cone (a b : ℕ) :
    HasConeExpansion (basisEntry Carleman.basis a b) (physicalEdge a b) := by
  apply Carleman.entry_hasConeExpansion
  intro z hz hi
  obtain ⟨ε,hε,he⟩ := Sector.fixedEntry_eq_actual_initial hz hi
    (fun B hB ↦ ⟨Hankel.X B,Hankel.W B,Hankel.direct B,_,Hankel.X_gap hB,
      fun _ hr hi ↦ Hankel.represents hB hr hi⟩)
  refine ⟨ε,hε,fun v hv ↦ ?_⟩
  exact congrFun (congrFun (he v hv) a) b

theorem physicalEdge_upper (a b : ℕ) :
    HasUpperGevrey (basisEntry Carleman.basis a b) (physicalEdge a b) :=
  (physicalEdge_cone a b).upper (physicalEdge_analytic a b)

/-- These sectors use the original order over all compositions of n. -/
def physicalSector (n : ℕ) (v : ℝ) : ℂ := evalSector (Sector.fixedEntry (rapidity v)) n

theorem physicalSector_upper (n : ℕ) :
    IsUpperSum (sector Carleman.basis n) (physicalSector n) :=
  sector_isUpperSum (A := physicalEdge) physicalEdge_upper n

theorem physicalSector_energy {B : ℝ} (hB : 0 < B)
    {χ : RapiditySpace B} (hχ : IsRapidityDensity B χ) :
    Summable (fun n : ℕ => nu B ^ (2*n) * ‖physicalSector n (coupling B)‖) ∧
    (energy B χ : ℂ) = -2 * Complex.I * (nu B : ℂ) +
      ∑' n : ℕ, (nu B : ℂ) ^ (2*n) * physicalSector n (coupling B) := by
  have h := Hankel.represents (ρ := 1 + Complex.I) hB (by simp) (by simp)
  have ha := Hankel.X_gap hB
  obtain ⟨hs,he⟩ := Sector.fixed_reconstruction h hB ha (Hankel.X_selfAdjoint B)
  simp only [physicalSector, rapidity_coupling]
  exact ⟨hs,(Hankel.energy_exact hB hχ).trans he⟩

/-- Concrete instantiation of the independent Hilbert reduction. -/
def physicalModel (B : ℝ) : Hankel.Model Hankel.HalfLine Hankel.Frequency where
  N := Hankel.N
  J := Hankel.J B
  p := Hankel.pole
  e := Sector.mode
  V := Sector.synthesis B
  d := Sector.poleVector B

theorem physicalModel_valid (B : ℝ) (hB : 0 < B) : (physicalModel B).Valid B where
  reflection := Hankel.J_selfAdjoint B
  isometry := Hankel.N_isometry
  orthogonal := Hankel.pole_orthogonal
  mass := Hankel.pole_mass
  gap := ⟨_, Hankel.X_gap hB⟩
  bounded := ⟨1, Sector.mode_norm_le⟩
  synthesis := Sector.synthesis_unit hB
  pole := Sector.poleVector_apply hB

theorem physicalModel_matches (B : ℝ) (hB : 0 < B)
    (χ : RapiditySpace B) (hχ : IsRapidityDensity B χ) : (physicalModel B).Matches χ := by
  obtain ⟨x,y,h,he⟩ := Hankel.physical_trace hB hχ
  exact ⟨Hankel.reflect (Hankel.N y),x,Hankel.N_orthogonal y,h,he⟩

theorem physicalModel_edge (B : ℝ) (hB : 0 < B) :
    (fun a b ↦ physicalEdge a b (coupling B)) = (physicalModel B).edge B := by
  have h := Hankel.represents (ρ := 1 + Complex.I) hB (by simp) (by simp)
  change Sector.fixedEntry (rapidity (coupling B)) = _
  rw [rapidity_coupling, Sector.fixedEntry, h.entry (by simp) (by simp) hB (Hankel.X_gap hB),
    Sector.commonEntry, Sector.scalarCorrection_eq hB]
  rfl

end

/-- Atlas 62. The fixed upper lateral sums of the O(4) energy sectors extend
along the entire physical coupling interval. Their absolutely convergent sum,
together with the separate bulk term, recovers the independent Bethe energy. -/
theorem exact_borel_reconstruction :
    ∃ (p : WeightedBasis) (s : ℕ → ℝ → ℂ),
      IsPerturbativeBasis p ∧
      (∀ n, IsUpperSum (sector p n) (s n)) ∧
      ∀ B : ℝ, 0 < B → ∃ χ : RapiditySpace B, IsRapidityDensity B χ ∧
        Summable (fun n : ℕ => nu B ^ (2 * n) * ‖s n (coupling B)‖) ∧
        (energy B χ : ℂ) = -2 * Complex.I * (nu B : ℂ) +
          ∑' n : ℕ, (nu B : ℂ) ^ (2 * n) * s n (coupling B) := by
  exact reconstruction_of_model physicalModel physicalEdge physicalEdge_upper physicalModel_valid
    physicalModel_matches physicalModel_edge

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
