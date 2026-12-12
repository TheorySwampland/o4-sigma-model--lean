# O(4) Borel reconstruction in Lean

This package targets `ResearchAtlas.Atlas0062O4ExactBorelReconstruction.exact_borel_reconstruction` at [Atlas Comparator 72201c4](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction). The proof is incomplete. The source tree contains an unmodified copy of [Definition.lean](ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Definition.lean). The challenge file belongs only to the archived input.

## Recovery

Use the included `lean-toolchain` with elan and run Lake in this directory. The project pins Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The dependency lock keeps Mathlib and its transitive dependencies at their original revisions. The unrelated constructive QFT package is unused by the definition and is omitted. Lake restores the dependencies from the lock. On a new system with no shared cache, retrieve Mathlib's binary cache first.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build O4.Gamma.Diagonal O4.Gamma.Pole O4.Borel.Laplace O4.Gevrey.Bound
lake env lean audit/Initial.lean
```

The local development machine has the same Mathlib checkout and its dependencies mounted through `.lake/package-overrides.json`. The overrides and generated artifacts are optional and excluded from version control. No component needs an olean from the statement repository. Rebuilding in another directory uses the checked-in Lean source. The statement and manuscript are private research inputs with no general redistribution license asserted here.

## Reading guide

| Module | 结论 | Meaning |
| --- | --- | --- |
| [Gamma.Germ](O4/Gamma/Germ.lean) | 复 Gamma 商的实轴限制及单位圆盘内的全阶核系数 | Every Taylor coefficient comes from the fixed real germ |
| [Gamma.Pole](O4/Gamma/Pole.lean) | 正偶极点的解析分子与题定留数 | Laurent principal part at every positive even pole |
| [Gamma.Diagonal](O4/Gamma/Diagonal.lean) | 对角导数及有限正则值前的零因子 | Bulk correction after the coincident-label formula is established |
| [Borel.Uniqueness](O4/Borel/Uniqueness.lean) | 给定上侧和见证后，整个物理区间的唯一性 | Analytic continuation fixes each lateral sum if it exists |
| [Borel.Laplace](O4/Borel/Laplace.lean) | 射线切向量、短区间与截断积分极限 | The arclength integral converges under the stated integrability assumption |
| [Gevrey.Bound](O4/Gevrey/Bound.lean) | 有界双线性运算的定量 Gevrey-1 余项 | Factorial control is preserved by bilinear pairing |

The statements in [audit/Initial.lean](audit/Initial.lean) expose the precise hypotheses. A real-valued sum or the residue computation alone cannot identify the independent energy.

## Independent object

Build the following modules for the exact density, all formal coefficients and the discrete convergence criterion.

```sh
export LEAN_NUM_THREADS=1
lake build O4.Bethe.Symmetry O4.Carleman.Basis O4.Gamma.Factor O4.Gamma.Weight O4.Sector.Decay O4.Gevrey.Equation
lake env lean audit/Object.lean
```

In the namespace `ResearchAtlas.Atlas0062O4ExactBorelReconstruction` the following two statements are unconditional.

```lean
theorem existsUnique_perturbativeBasis :
    ∃! p : WeightedBasis, IsPerturbativeBasis p

theorem existsUnique_rapidityDensity {B : ℝ} (hB : 0 < B) :
    ∃! χ : RapiditySpace B, IsRapidityDensity B χ
```

* [Carleman.Basis](O4/Carleman/Basis.lean) constructs one real sequence for all labels and degrees. A weighted Schur bound controls the Laplace operator. Its square divided by π gives the positive Carleman operator. Exponential multipliers allow the same leading inverse at every degree.
* [Bethe.Density](O4/Bethe/Density.lean) constructs the density for any real square-integrable source, then specializes to `cosh`. With ordinary Fourier frequency ξ, at most half the squared norm can be concentrated in the window `|ξ| ≤ 1/(8B)`. On its complement the multiplier is strictly bounded below one. This gives a quantitative gap for each B without dividing by the symbol at frequency zero.
* [Gamma.Factor](O4/Gamma/Factor.lean) checks the exact boundary factorization and normalization, including the vanishing reciprocal at zero. [Gamma.Weight](O4/Gamma/Weight.lean) bounds all residue magnitudes.
* [Sector.Series](O4/Sector/Series.lean) takes an arbitrary edge array. The finite-section estimates in [Sector.Bound](O4/Sector/Bound.lean) and the weight splitting in [Sector.Recurrence](O4/Sector/Recurrence.lean) are hypotheses. The proof bounds accumulated squared norms with one delay for every node index. This yields absolute convergence **in total sector order** and a bilinear formula valid for any square-summable solution of the discrete equation.
* [Gevrey.Equation](O4/Gevrey/Equation.lean) propagates factorial estimates through a bounded operator equation with separate lower bounds for its leading coefficient and its exact value.

The Lean sources depend on [Mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8), selected files from [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) and [PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819). Their Apache-2.0 licenses are in [license/](license/). Files taken from the latter two projects are included locally. [Plancherel.lean](O4/Bethe/Plancherel.lean) credits the selected portions of their Fourier theory. None of the large upstream Lake packages needs a second build tree.

## Borel germ and lateral criterion

Use the same pinned toolchain for the following incremental targets.

```sh
export LEAN_NUM_THREADS=1
lake build O4.Borel.Coefficient O4.Borel.Upper O4.Sector.Gap O4.Hankel.Compression O4.Bethe.Decay PaperLib.Analysis.Complex.HardySpace.PaleyWiener
lake env lean audit/Lateral.lean
```

[Coefficient](O4/Borel/Coefficient.lean) proves an unconditional theorem for every formal sector of the canonical basis. The radius is allowed to depend on the sector.

```lean
theorem sector_borel_germ (n : ℕ) :
    ∃ r > (0 : ℝ), ∀ z : ℂ, ‖z‖ < r →
      AnalyticAt ℂ (borelJet (sector Carleman.basis n)).sum z ∧
      HasSum (fun k : ℕ ↦ PowerSeries.coeff (k+1) (sector Carleman.basis n) *
        z ^ k / k.factorial) ((borelJet (sector Carleman.basis n)).sum z)
```

* [Entry](O4/Carleman/Entry.lean) proves integrability and reindexes the exact coefficient in BBV (59). [Remainder](O4/Gamma/Remainder.lean) gives a geometric bound for the pinned coefficients. The triangular estimate gives a uniform factorial bound on positive-degree edge coefficients. [Germ](O4/Borel/Germ.lean) uses the Cauchy-product theorem in PaperLib and constructs the analytic function with the shifted coefficients.
* [Upper](O4/Borel/Upper.lean) derives `sector_isUpperSum` under a hypothesis on **each edge**. The edge must have a common real trace analytic throughout the specified physical interval. For each sufficiently small positive direction it must also have a holomorphic representative with the prescribed uniform Gevrey-1 expansion on a tangent disc, agreeing with that trace on a short positive interval. The diameters and matching intervals may depend on the direction. A quantitative bilinear estimate proves closure for finite path products. PaperLib's Nevanlinna–Sokal theorem then gives the ray tube, growth and integral formula. The passage to the exact integral limit uses the tangent `ray θ 1`.
* [Dissipative](O4/Sector/Dissipative.lean) proves strict norm contraction for the discrete transfer built from a self-adjoint operator with a positive lower bound. [Gap](O4/Sector/Gap.lean) and [Compression](O4/Hankel/Compression.lean) give sufficient conditions involving compactness and analytic extension. [Decay](O4/Bethe/Decay.lean) proves positivity, integrability, a quadratic decay bound and total mass one for the Bethe kernel.

The existence of the local Borel germ does not supply the all-direction analytic extension, the physical coercivity bound, or the energy identity. See the research unit's status log for the verified frontier.

## From two cones to a tangent disc

[Angle](O4/Borel/Angle.lean) reduces the all-direction analytic criterion to estimates on **fixed first-quadrant scales**. The two scales for a given direction d are exp(−id)(±a+i), with a = min(cos d, sin d)/2. The corresponding open convex domains overlap on a positive real interval, so holomorphic uniqueness pastes the two representatives. No estimate at zero angle is assumed. See [the derivation](../work/BRIDGE.md) and the exact hypotheses in `HasConeExpansion.upper`.

[Reconstruction](O4/Sector/Reconstruction.lean) establishes a separate conditional theorem. For bounded modes and a self-adjoint continuum operator with a positive real-part bound, the prescribed residue weights and endpoint identities yield the sector-order absolute sum and the exact compressed scalar. The identification of this scalar with the independent physical observable still needs the Fourier trace.

## Conditional reduction of the full statement

[Projection](O4/Hankel/Projection.lean) proves `reconstruction_of_model`. Its conclusion has the original quantifiers, both original predicates, the norm series in the original order, and the complex equality with the separate bulk term. **It has additional premises.** A proof of the Atlas theorem must instantiate these premises.

| Premise | Meaning |
| --- | --- |
| `hg` | Each edge of the proposed numerical array has the required uniform Gevrey estimates, physical analyticity and common initial germ. |
| `hv` | For each B > 0, the Fourier realization satisfies `Model.Valid`, including a self-adjoint reflection, half-line isometry, orthogonal source of mass 1/2, a positive real-part bound, and the specified exponentially weighted modes. |
| `hm` | An independent solution of the finite Bethe equation gives a boundary vector satisfying the reflection identity. Testing that vector against the source yields its energy. |
| `he` | At every positive rapidity the proposed numerical entries agree with `Model.edge`, the dissipative inverse with the exact endpoint corrections. |

The proof itself supplies the independent solution, the entire formal sequence, the prescribed sum of every finite sector, and the absolutely convergent sector regrouping. The true physical calculation of the data remains separate. See [the Lean check](audit/Reduction.lean) for the declarations and the definitions of `Model.Valid`, `Model.Matches` and `Model.edge`.

```sh
export LEAN_NUM_THREADS=1
lake build O4.Borel.Angle O4.Hankel.Projection
lake env lean audit/Reduction.lean
```

## Growth and factorization

[Gamma.Phase](O4/Gamma/Phase.lean) controls the phase without selecting a logarithm of the Euler product. [Gamma.Sector](O4/Gamma/Sector.lean) uses [TauCeti's translation inequality](TauCeti/Analysis/Complex/SectorBounds.lean) and bounds both a balanced Gamma ratio and its inverse. This gives the original kernel's Taylor remainder at every order on fixed closed upper subsectors. [Gamma.HalfPlane](O4/Gamma/HalfPlane.lean) proves the sharp unit bound for the reciprocal factors in their respective half-planes. Zero frequency is treated separately.

[Carleman.AnalyticLp](O4/Carleman/AnalyticLp.lean) gives a holomorphy criterion under a local majorant for every $1\le p\le\infty$. [Carleman.Damping](O4/Carleman/Damping.lean) gives a uniform leading inverse estimate for exponentially damped symmetric contractions. [Bethe.Exterior](O4/Bethe/Exterior.lean) proves exact cancellation at zero frequency from the full-line equation. The seven base Bethe modules and this exterior calculation have no dependence on a proposed Borel sum.

```sh
export LEAN_NUM_THREADS=1
lake build O4.Carleman.AnalyticLp O4.Carleman.Damping O4.Gamma.Phase O4.Gamma.HalfPlane O4.Bethe.Exterior
lake env lean audit/Growth.lean
```

## Independent boundary equation

[Physical](O4/Bethe/Physical.lean) proves the reflected frequency identity for every real frequency, including zero. [Boundary](O4/Bethe/Boundary.lean) gives the right half-plane Hardy representatives and the two Cauchy projections of the finite-interval density. The pole-subtracted equation holds at the source parameter 1. The other projection there is exactly half the energy minus one half. These identities require only a positive interval parameter and the original density equation.

```sh
lake build O4.Bethe.Boundary
lake env lean audit/Physical.lean
```

## Half-line projection

[Hardy.Trace](O4/Hardy/Trace.lean) adapts the converse Paley–Wiener theorem from PaperLib. The local uniqueness argument applies the Fourier isometry on a vertical line in the right half-plane. [Hankel.Fourier](O4/Hankel/Fourier.lean) embeds the half-line by zero extension and Fourier transformation. [Hankel.Boundary](O4/Hankel/Boundary.lean) constructs the shifted reflection and its compression. [Hankel.Match](O4/Hankel/Match.lean) projects the actual Bethe functions. The projected equation and the pairing formula follow from the density equation at every positive rapidity. The inverse formula in this module takes invertibility as a hypothesis.

```sh
lake build O4.Hankel.Match
lake env lean audit/Frequency.lean
```

## Exact real-axis energy

[Hankel.Gap](O4/Hankel/Gap.lean) proves a uniform lower bound $1-1/\sqrt2$ for the real part of the compressed equation at every $B>0$. The proof compares the shifted angular-frequency reflection with the midpoint of a quarter of the unit circle. The compressed comparison operator is exactly $D^*D/(2\pi)$ for a damped Laplace transform $D$.

[Hankel.Energy](O4/Hankel/Energy.lean) discharges the invertibility hypothesis. Its theorem `energy_identity` asserts existence and uniqueness of the original density together with the complex identity
$$
E=1+2\langle p,J_Bp\rangle-2\langle W,(I+X_B)^{-1}W\rangle.
$$
Here $p$ is the reflected pole source, $N$ the half-line embedding, $X_B=N^*J_BN$ and $W=N^*J_Bp$. This step is independent of any summability claim.

```sh
lake build O4.Hankel.Energy
lake env lean audit/Gap.lean
```

## Identification at every order

[Carleman.Identification](O4/Carleman/Identification.lean) proves that the rotated coefficients agree with the original real half-line solution for every pair of labels and every positive degree. Positive real dilations preserve the integral operator. Their Jacobian cancels the scalar ray factor in the readout. The identity theorem extends the coefficient identity to every complex scale with positive real part.

[Carleman.Gevrey](O4/Carleman/Gevrey.lean) supplies holomorphy and the Gevrey-1 error after every truncation for the actual operator on a small cone. [Carleman.Cone](O4/Carleman/Cone.lean) converts this estimate to a statement about a real function under the hypothesis of agreement on a short positive interval for each fixed ray.

```sh
lake build O4.Carleman.Cone
lake env lean audit/Cone.lean
```

## Ray operator

[Mode](O4/Sector/Mode.lean) identifies the discrete weights with exponential columns. [Contour](O4/Sector/Contour.lean) proves the four source and index combinations, including the sign of the complex-linear output functional. [Tilted](O4/Sector/Tilted.lean) and [Ray](O4/Sector/Ray.lean) implement the actual integral operators. [Scale](O4/Sector/Scale.lean) identifies their entries with those of the damped equation when the weights agree. The conditional reconstruction theorem in Ray takes a real-kernel representation and three scalar contour identities.

```sh
lake build O4.Sector.Scale O4.Hankel.Real
lake env lean audit/Ray.lean
```
