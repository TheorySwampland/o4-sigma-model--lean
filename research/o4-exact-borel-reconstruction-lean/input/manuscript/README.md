# O(4) reconstruction research

## Current result

An affirmative analytic proof of the specified all-$B$ reconstruction proposition is assembled in [the result](output/result.md). **The result awaits independent review.** The proof identifies the pinned formal basis with its upper lateral Borel sum, proves nonsingular continuation for every $B>0$, proves absolute convergence in the prescribed sector ordering, and connects the result to the independent finite-interval energy with the bulk term fixed.

The main new mechanism is a dissipative Hankel representation. Its real part is a compressed unitary Wiener–Hopf reflection. A Fourier–Hardy support argument gives strict positivity of the shifted real operator, and the resulting discrete resolvent interaction is a strict contraction for every positive $B$.

## Record

| File | Role |
| --- | --- |
| [ENTRY.md](https://github.com/TheorySwampland/o4-sigma-model/blob/main/research/o4-exact-borel-reconstruction/ENTRY.md) | Research instruction and scope |
| [Input](input/README.md) | Version-locked question and reference authority |
| [Result](output/result.md) | Theorem statement, proof architecture, and scope |
| [Borel identification](work/borel-structure.md) | Weighted Carleman equation, Gevrey estimate, and upper lateral germ |
| [Operator argument](work/analytic-bridge.md) | All-$B$ invertibility and strict discrete contraction |
| [Sector convergence](work/sector-convergence.md) | Fixed-order partial-series bound and analytic regrouping |
| [Exact reconstruction](work/exact-reconstruction.md) | Bounded factorization, exact discrete equation, and bulk residue |
| [Numerical note](work/numerical-note.md) | Reproducible exploration, numerical limits, and unused observation |

The proposition does not require a limit at $B=0$, a prescribed auxiliary convergence radius, or a uniform error bound there. The argument makes none of these a substitute for its every-positive-$B$ conclusion. The exact radius of each fixed-perturbative-order partial series and its proposed inverse-square coefficient decay remain additional questions.
