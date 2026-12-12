# Frequency comparison

The physical comparison has been checked. The [verification log](../../work/STATE.md) and [final audit](../../work/check/Final.txt) give the individual and combined results. The argument and conventions are summarized in [the mathematical supplement](../../work/BRIDGE.md).

| Module | Result |
| --- | --- |
| [Projection](../../output/O4/Hankel/Projection.lean) | Project an equation of the form Y = (p − Nx) + J(p − Nx), first against the embedded half-line and then against the source. |
| [Fourier](../../output/O4/Hankel/Fourier.lean) | Use Mathlib's ordinary frequency, prove orthogonality of the reflected half-line, construct Hardy traces, and prove that positive exponential probes separate vectors. |
| [Boundary](../../output/O4/Hankel/Boundary.lean) | Construct the shifted self-adjoint Fourier reflection, including a specified value at zero. |
| [Match](../../output/O4/Hankel/Match.lean) | Derive the compressed energy from the independent Bethe boundary data and invertibility. |
| [Probe](../../output/O4/Hankel/Probe.lean) | Reduce each matrix element of the compression to an angular-frequency integral on the imaginary axis with two rational test factors. |
| [Real](../../output/O4/Hankel/Real.lean) | Realize the real part of an integral kernel as a complex-linear operator by conjugation on both sides. |
| [Rotate](../../output/O4/Hankel/Rotate.lean) | Move the matrix element to a fixed first-quadrant ray by [logarithmic coordinates and quadratic decay](../../output/O4/Contour/Rotate.lean). |
| [Representation](../../output/O4/Hankel/Representation.lean) | Derive the same three real-part moments for every ray, separately identifying the operator, forcing and scalar. |
| [Gap](../../output/O4/Hankel/Gap.lean) | Approximate the imaginary-axis phase by the midpoint of a chord, compute the compressed reference form, and bound the remaining operator in norm. |
| [Energy](../../output/O4/Hankel/Energy.lean) | Combine the uniform inverse estimate, the independent density and the physical projection to give the exact energy before the contour expansion. |

The normalization is fixed. A vector with decay rate a has profile 1/(a+z), and the reflected source has profile 1/(1−z). On the negative real frequency half-line the multiplier is exp(−2iBω) i R(iω) with ω positive. The conjugate half-line and the change of variable ω=2πξ together give Re of the directed integral divided by π. The projection has source mass 1/2. These factors determine both the sign of the shift and the constant term in the compressed energy.
