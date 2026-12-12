module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Bethe energy and Borel sectors of the O(4) sigma model

Atlas 62 fixes both the finite-rapidity observable and the upper lateral Borel prescription.
The perturbative coefficients come from equations (57) and (59) of Bajnok–Balog–Vona
(https://arxiv.org/html/2501.16435v2), specialized to O(4) using equations (100)–(108).
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable section

/-- The inverse Fourier transform of the real, even O(4) multiplier, using the
cosine part. See the specified proposition in Atlas 62 and BBV (6), (100), (107). -/
def betheKernel (x : ℝ) : ℝ :=
  (∫ ω : ℝ, 2 * Real.cos (ω * x) / (1 + Real.exp (Real.pi * |ω|))) / (2 * Real.pi)

/-- The finite-rapidity Hilbert space, with Lebesgue measure on the closed interval. -/
abbrev RapiditySpace (B : ℝ) : Type := Lp ℝ 2 (volume.restrict (Icc (-B) B))

/-- BBV (6) with the energy source. The equality is in the finite-interval space. -/
def IsRapidityDensity (B : ℝ) (χ : RapiditySpace B) : Prop :=
  ∀ᵐ x ∂volume.restrict (Icc (-B) B),
    χ x - (∫ y in Icc (-B) B, betheKernel (x - y) * χ y) = Real.cosh x

/-- The mass-independent energy of Atlas 62, normalized as twice BBV's W₁,₁. -/
def energy (B : ℝ) (χ : RapiditySpace B) : ℝ :=
  16 * Real.exp (-2 * B) * (∫ x in Icc (-B) B, χ x * Real.cosh x) / (2 * Real.pi)

/-- BBV (46) with a = b = 0 and L = −2 log 2. -/
def coupling (B : ℝ) : ℝ := (2 * B + 2 * Real.log 2)⁻¹

/-- BBV's exponential scale at finite rapidity. Sector n has weight ν^(2n). -/
def nu (B : ℝ) : ℝ := Real.exp (-2 * B)

/-- The O(4) germ in BBV (101), (102), (107):
exp(−Lz) H(−z)/H(z), with Δ = 1/2. Only derivatives at zero are used. -/
def kernelGerm (z : ℝ) : ℝ :=
  Real.exp (2 * Real.log 2 * z) *
    (Real.Gamma (1 - z / 2) * Real.Gamma ((1 + z) / 2)) /
    (Real.Gamma (1 + z / 2) * Real.Gamma ((1 - z) / 2))

/-- Coefficient of z^j in the kernel germ. -/
def kernelCoeff (j : ℕ) : ℝ := iteratedDeriv j kernelGerm 0 / j.factorial

/-- The label 0 denotes the external rapidity index +1.
The positive label ℓ denotes the internal index −2ℓ. -/
def index (l : ℕ) : ℝ := if l = 0 then 1 else -2 * (l : ℝ)

/-- The coefficient functions of BBV's P, multiplied by exp(−x/2).
The first index selects α and the second index is the degree in v. -/
abbrev WeightedBasis : Type := ℕ → ℕ → Lp ℝ 2 (volume.restrict (Ioi 0 : Set ℝ))

/-- Equation (57) of BBV, coefficient by coefficient on the positive half-line.
Conjugating by exp(−x/2) makes the leading integral kernel symmetric. -/
def IsPerturbativeBasis (p : WeightedBasis) : Prop :=
  ∀ a m : ℕ, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
    p a m x + ∑ j ∈ Finset.range (m + 1),
      (∫ y in Ioi (0 : ℝ), Real.exp (-(x + y) / 2) *
        kernelCoeff j * y ^ j * p a (m - j) y / (Real.pi * (x + y))) =
      Real.exp (-x / 2) * x ^ m / index a ^ (m + 1)

/-- Equation (59) of BBV in the case α + β ≠ 0, valid for all pairs of our
labels. In positive degree m+1 the three degrees from the kernel, P and
1/(β−vy) sum to m. -/
def basisEntry (p : WeightedBasis) (a b : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun
    | 0 => ((index a + index b)⁻¹ : ℝ)
    | m + 1 =>
      ((∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - j + 1),
        (∫ y in Ioi (0 : ℝ), Real.exp (-y / 2) * kernelCoeff j * y ^ j * p a k y *
          y ^ (m - j - k) / (Real.pi * index b ^ (m - j - k + 1)))) : ℝ)

/-- The positive residue magnitude for ℓ ≥ 1 in the Atlas path formula. -/
def residue (l : ℕ) : ℂ :=
  (Nat.doubleFactorial (2 * l - 1) : ℂ) ^ 2 /
    (2 ^ (2 * l - 1) * (l.factorial : ℂ) * ((l - 1).factorial : ℂ))

/-- Traverse the internal nodes, including the final edge back to external
label 0. Every internal node contributes the upper-side factor +i s_ℓ. -/
def pathProduct (p : WeightedBasis) (a : ℕ) : List ℕ → PowerSeries ℂ
  | [] => basisEntry p a 0
  | l :: rest =>
    basisEntry p a l * PowerSeries.C (Complex.I * residue l) * pathProduct p l rest

/-- All ordered compositions of n occur exactly once. The empty composition
at n = 0 gives 2 A₁,₁. All multiplications are formal Cauchy products. -/
def sector (p : WeightedBasis) (n : ℕ) : PowerSeries ℂ :=
  2 * ∑ c : Composition n, pathProduct p 0 c.blocks

/-- Parametrization of the Borel ray by its positive arclength. -/
def ray (θ t : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)

/-- Continuation of the derivative Borel germ along the indicated straight ray.
Analyticity at every point of the ray enforces continuation of the same germ. -/
def IsBorelBranch (F : PowerSeries ℂ) (θ : ℝ) (f : ℂ → ℂ) : Prop :=
  (∃ r > (0 : ℝ), ∀ z : ℂ, ‖z‖ < r →
    HasSum (fun k : ℕ => PowerSeries.coeff (k + 1) F * z ^ k / k.factorial) (f z)) ∧
  ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ f (ray θ t)

/-- Upper lateral Borel–Laplace germ and its nonsingular continuation along
the physical v interval. Each sufficiently small upper direction produces the
same initial germ. Its interval of initial convergence may depend on the direction. -/
def IsUpperSum (F : PowerSeries ℂ) (s : ℝ → ℂ) : Prop :=
  (∀ v ∈ Ioo (0 : ℝ) (2 * Real.log 2)⁻¹, AnalyticAt ℝ s v) ∧
  ∃ δ ∈ Ioc (0 : ℝ) (Real.pi / 2), ∀ θ ∈ Ioo (0 : ℝ) δ, ∃ f : ℂ → ℂ,
    IsBorelBranch F θ f ∧ ∃ ε > (0 : ℝ), ∀ v ∈ Ioo (0 : ℝ) ε,
      Tendsto (fun R : ℝ => PowerSeries.coeff 0 F +
        ∫ t in (0 : ℝ)..R, Complex.exp (-ray θ t / (v : ℂ)) * f (ray θ t) * ray θ 1)
        atTop (𝓝 (s v))

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
