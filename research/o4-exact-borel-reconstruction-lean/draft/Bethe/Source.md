# Bethe source and proof map

## Version

The theorem `ResearchAtlas.Atlas0062O4ExactBorelReconstruction.existsUnique_rapidityDensity` has no premise other than `0 < B`. It gives an independent witness and uniqueness for the density in the original interval equation. No reconstruction formula is used. The proof takes the Fourier route suggested in the Atlas well-posedness note and adds a direct quantitative gap, so no Fredholm or eigenvalue-exclusion hypothesis is needed.

## Local import

The project uses the pinned Mathlib version. [Plancherel](../../output/O4/Bethe/Plancherel.lean) combines the following Apache-2.0 excerpts with project-local names. The upstream versions use Lean 4.36.0. For the adaptation to the Atlas toolchain we specialized to volume, used Mathlib's ordinary frequency, removed unused imports and derived the inverse transform formulas. The license files are included in [output/license](../../output/license/).

| Upstream file | Local declaration | Source SHA-256 |
| --- | --- | --- |
| [TauCeti, Fourier/Continuous](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Fourier/Continuous.lean#L49) | `continuous_fourier` | `012719cce0fec45680464bbf0379b717bc8499d94b89012f4b2d4a447b205f0f` |
| [TauCeti, TemperedDistribution/Lp](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Distribution/TemperedDistribution/Lp.lean#L143) | `eq_of_test`, lifting the Fourier integral against a Schwartz test function | `23dd36f2cda3a7a22b259134f507862c56aefbac4952c6f9d2255fb6fb7b06bc` |
| [TauCeti, Fourier/LpSpace](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Fourier/LpSpace.lean#L59) | `coeFn_fourier_toLp`, `memLp_fourier_two` | `645845c43b84a40075cbd9ee9d2daa538522c8f54581bf5c7c244a916fb09145` |
| [PaperLib, Fourier/BochnerPlancherel](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Fourier/BochnerPlancherel.lean#L449) | `lp_norm_sq_eq_integral`, `integral_norm_sq_fourier` | `493bf71fec33f4292071af594a0caf5963335414a7b5a5ede60a37b03bb3473f` |

The comparison with TauCeti HEAD `e0c9948c` found extra dilation and derivative material. The older revision is pinned by PaperLib. The inspected PaperLib Pólya, weighted Schur and Hilbert–Schmidt modules entail additional imports and do not supply the frequency gap on the actual finite interval. [WienerHopf.lean](https://github.com/google-deepmind/formal-papers-2021/blob/44d59df0aa601f2129f6a1eab8d44caedfddbccc/arxiv/2106.05326/Papers/arxiv_2106_05326/WienerHopf.lean#L462) requires pointwise nonvanishing of both factors at every frequency. That premise fails for this symbol at zero.

## Proof

* [Kernel](../../output/O4/Bethe/Kernel.lean) proves that the original real function is the complex Fourier transform of the multiplier with angular frequency $ω=2πξ$. In particular $m(0)=1$ and $0<m(ξ)<1$ off zero.
* [Convolution](../../output/O4/Bethe/Convolution.lean) zero-extends the density, computes the untruncated full-line convolution and identifies it pointwise with the inverse transform of $m\widehat χ$.
* [Gap](../../output/O4/Bethe/Gap.lean) bounds $|\widehat χ(ξ)|^2$ by $2B\|χ\|_2^2$ and chooses $δ=1/(8B)$. The interval $[-δ,δ]$ has at most half the transform mass. Therefore the squared norm of the output is at most $(1+m(δ)^2)\|χ\|_2^2/2$, strictly below the input's for nonzero $χ$. This bound is pointwise in $B$.
* [Density](../../output/O4/Bethe/Density.lean) restricts the output to the physical interval and applies `isUnit_one_sub_of_norm_lt_one`. Invertibility yields a unique solution for every real square-integrable source. The $\cosh$ specialization is the Atlas density.

### Section variable

The first module check at 03:01:32 UTC retained the implicit section instance of `CompleteSpace F` for `lp_norm_sq_eq_integral`. The linter reported that the isolated proof did not need completeness. A later edit inserted `omit` but had not been compiled with its dependents. The source has been returned to the previously checked signature to keep all uses in downstream modules consistent during incremental verification. Every application in the physical problem has complex scalars. A section-variable linter warning is expected at this declaration.
