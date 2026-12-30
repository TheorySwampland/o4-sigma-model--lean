# 62. Exact Borel reconstruction of the O(4) finite-density ground-state energy

[Main comparison table](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/hep-th-open-problems-significance-2026-09-28.md#problem-62) · [Evaluation criteria](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/evaluation-criteria-v2-2026-09-28.md) · [Research and review record](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/hep-th-expansion-smatrix-resurgence-thermalization-2026-10-09.md)

Stable problem ID: 62. Prepared and checked 2026-10-09. **Well-posedness: Pass for the specified candidate formulation. Precision: A. Open status: Supported open.**

**Specified proposition.** Fix the two-dimensional O(4) nonlinear sigma model's zero-temperature Bethe-ansatz energy observable in the following integral-equation formulation. For every real Fermi rapidity $B>0$, let $\chi_B\in L^2([-B,B])$ be the solution of

$$
\chi_B(\theta)-\int_{-B}^{B}K(\theta-\theta')\chi_B(\theta')\,d\theta'
=\cosh\theta,
\qquad
K(x)=\int_{\mathbb R}\frac{d\omega}{2\pi}
\frac{2e^{-i\omega x}}{1+e^{\pi|\omega|}}.
$$

Define the dimensionless normalized energy and fixed expansion variables by

$$
\widehat E(B)=16e^{-2B}\int_{-B}^{B}\frac{d\theta}{2\pi}
\chi_B(\theta)\cosh\theta,
\qquad
v(B)=\frac{1}{2B+2\log2},
\qquad
\nu(B)=e^{-2B}.
$$

These conventions are the O(4) specialization of [Bajnok–Balog–Vona, arXiv:2501.16435v2, equations (6), (8), (28), (46), (48), (100) and (107)](https://arxiv.org/html/2501.16435v2). In their notation, $a=b=0$, $L=-2\log2$, $G_+(i)^2=\pi/2$ and $\widehat E=2W_{1,1}$. The mass scale has been divided out. The physical magnetic field couples to the O(4) charge generating rotations in the 12-plane; $B$ parametrizes the resulting charged ground state.

Freeze the formal perturbative basis $A_{\alpha,\beta}(v)$ to **arXiv:2501.16435v2, equations (57) and (59)**, with the O(4) specialization of (100)–(108) and the above choice of $L$. The coefficients are defined before Borel summation. The equivalent construction using Volin matching and (67)–(69) must retain the integration constants fixed by that matching; the differential equations alone are insufficient. This pinned reference specifies the full asymptotic series, not a finite truncation or a fitted approximant.

For clarity, define the nonperturbative sectors by their finite path expansion. Set

$$
F_0(v)=2A_{1,1}(v),
\qquad
s_\ell=\frac{[(2\ell-1)!!]^2}{2^{2\ell-1}\ell!(\ell-1)!}
\quad (\ell\ge1),
$$

and, for every integer $n\ge1$, set

$$
F_n(v)=2\sum_{r=1}^{n}
\sum_{\substack{\ell_1,\ldots,\ell_r\ge1\\\ell_1+\cdots+\ell_r=n}}
\left(\prod_{j=1}^{r}i s_{\ell_j}\right)
A_{1,-2\ell_1}(v)
\left(\prod_{j=1}^{r-1}A_{-2\ell_j,-2\ell_{j+1}}(v)\right)
A_{-2\ell_r,1}(v).
$$

The empty product equals 1; the symbol $(2\ell-1)!!$ is the odd double factorial. This is the O(4) specialization of [BBV, Phys. Lett. B 844 (2023) 138075, equations (6.12) and (6.15)](https://doi.org/10.1016/j.physletb.2023.138075), equivalently the paths in BBV 2025 (70)–(71), (134)–(135). The factors $+i s_\ell$ use the source's upper-lateral Stokes prescription. The separate bulk term is $-2i\nu$. All these constants are fixed; no free trans-series parameter is to be selected by fitting the exact energy.

For a formal series $F(v)=\sum_{k\ge0}f_kv^k$, define the upper lateral Borel sum initially for sufficiently small positive $v$ by

$$
\mathcal S_+F(v)=f_0+
\int_{0}^{\infty e^{i0^+}}e^{-t/v}
\left(\sum_{k\ge1}\frac{f_k t^{k-1}}{\Gamma(k)}\right)dt.
$$

The power series in parentheses first defines a Borel germ at $t=0$, which is analytically continued along the contour passing above the positive real singularities. At larger positive $v$, use continuation of this lateral-sum germ along the positive $v$-interval. Existence of the Borel germ, the initial lateral sum and nonsingular continuation is part of the conclusion. This convention does not define the sum by appealing to $\widehat E$.

**Conjecture.** For every $n\ge0$, the upper lateral sum $\mathcal S_+F_n$ exists in the preceding sense and extends nonsingularly to

$$
0<v<\frac{1}{2\log2}.
$$

For every $B>0$, its sector sum converges absolutely and reconstructs the independently defined energy:

$$
\sum_{n=0}^{\infty}\nu(B)^{2n}
\left|\mathcal S_+F_n(v(B))\right|<\infty,
\qquad
\boxed{
\widehat E(B)=-2i\nu(B)+
\sum_{n=0}^{\infty}\nu(B)^{2n}\mathcal S_+F_n(v(B)).
}
$$

The equality is complex equality; in particular, all imaginary ambiguities must cancel. The proposition requires pointwise absolute convergence for every positive $B$. It does not require compact-uniform convergence, a prescribed radius in an auxiliary complex variable, convergence at $B=0$, or a uniform remainder estimate as $B\downarrow0$.

**Precision A.** The model, observable, formal coefficient arrays, coupling scheme, lateral prescription, continuation path, sector ordering and quantifiers are fixed. Unproved summability and equality are the conclusion, not missing definitions. The exact integral-equation observable exists independently of the proposed reconstruction.

**Scope: original-conjecture subproblem / candidate formalization / TBA-defined observable.** The source proposes reconstruction and convergence for a wider collection of models and charges. This row selects O(4) and one energy observable, with explicit summation and continuation requirements. It does not reconstruct every correlation function or prove the equivalence of the Bethe-ansatz description to an independently constructed continuum path integral. O(4) is fixed; no large-$N$ or all-$N$ assertion is included.

**Existing baseline, reviewed 2026-10-09.** The exact integral equation and the all-sector formal expansion are already known. [Bajnok–Balog, *Analytic resurgence in the O(4) model*, arXiv:2111.15390](https://arxiv.org/abs/2111.15390), analyzes leading large-order behavior and nearest Borel singularities. [BBV 2023, §§4–6](https://doi.org/10.1016/j.physletb.2023.138075), supplies the formal path expansion. Those advances are not credited again to the present target.

The remaining analytic bridge is explicit in [BBV 2025, §4.2 immediately after (88), §7 and §9](https://arxiv.org/html/2501.16435v2): the authors identify reconstruction by lateral Borel summation as an unproved assumption, test convergence numerically, and distinguish that evidence from an analytic proof. Their detailed O(4) resummation test uses $B=0.1$; a further coefficient comparison uses $B=0.01$. Their all-$B$ claim is conjectural, supported by the observed behavior rather than a uniform analytic estimate.

**Pure theoretical physics: Tier 2, lower.** The remaining result would establish that this finite-rank, renormalon trans-series completely reconstructs a thermodynamic observable throughout the positive-density regime, without additional undetected contributions. This is substantive control of nonperturbative reconstruction. Its scope is nevertheless limited by an existing exact integral equation, known formal sectors and strong numerical evidence. It would not establish a universal resurgence principle, construct the sigma-model continuum limit or provide a new QCD prediction. Restricting the conclusion to eventual large $B$ would be a weaker result requiring separate assessment.

**Mathematics: Tier 2, lower.** The theorem would identify an infinite sum of resummed asymptotic sectors with an independently specified integral-equation observable, beyond formal expansion and cancellation identities. Its direct content is a mathematical-physics reconstruction theorem for one model and one observable. An all-$N$ theory, general summability machinery or broader classification cannot be credited before it is established.

**Cross-field contribution.** The direct bridge is between Borel analysis of factorially divergent perturbative series, their fixed nonperturbative sectors and exact Bethe-ansatz thermodynamics. It connects formal renormalon data to an actual real-valued observable, with completeness and summation analytically controlled.

**Plausible range and confidence.** Physics: Tier 3 upper–Tier 2 upper, medium confidence. Mathematics: Tier 3 upper–Tier 2 upper, medium confidence. The range reflects different weights placed on proving nonperturbative completeness after the observable and formal expansion are already available. Neither difficulty nor unspecified future applications is included.

## Internal milestones and stronger versions

Writing $F_n(v)=\sum_{j\ge0}f_{j,n}v^j$, a useful preliminary question is the radius of the partial series

$$
\sum_{n\ge0}f_{j,n}z^n
$$

for every fixed $j$. In the frozen BBV convention, the numerical evidence suggests a common radius of 1. The related convergence discussion in [Mariño–Miravitllas–Reis, SIGMA 21 (2025), 065 / arXiv:2302.08363v3, equations (2.5)–(2.9) and §6](https://arxiv.org/html/2302.08363v3) distinguishes such partial series from the infinite sum after Borel resummation. A radius obtained in a different coupling convention must not be copied into this one.

Partial-series convergence alone does not prove the main proposition: it supplies neither the needed control of the Borel sums as $n$ grows nor the absence of additional contributions smaller than the specified sectors. It is a milestone within this dossier, not an independent atlas entry.

A stronger analytic conclusion would be normal convergence on compact positive-$B$ intervals:

$$
\forall J\Subset(0,\infty),\qquad
\sum_{n\ge0}\sup_{B\in J}
\left|\nu(B)^{2n}\mathcal S_+F_n(v(B))\right|<\infty.
$$

This is not included in the active statement. Conversely, proving reconstruction only for $B>B_0$ for some finite $B_0$ is a weaker subproblem. Neither alteration is silently substituted for the every-$B$ proposition.

## Well-posedness and open-status check

**Verdict: PASS for the specified candidate formulation; precision A; supported open through 2026-10-09.**

The well-posedness check addresses the following points:

- **Independent exact object.** The finite-interval convolution operator is compact and self-adjoint. Its Fourier multiplier is nonnegative and strictly below 1 almost everywhere. A nonzero eigenfunction cannot attain eigenvalue 1, so the Fredholm equation has a unique solution. This elementary operator argument establishes the left side, not the trans-series assertion.
- **Fixed normalization and signs.** Substituting $N=4$, $\Delta=1/2$ in the source kernel gives the displayed Fourier multiplier. Its Wiener–Hopf factors give $G_+(i)^2=\pi/2$ and the normalization $\widehat E=2W_{1,1}$. The upper-side residues give $+i s_\ell$ and the separate term $-2i\nu$. These conventions were independently checked against the primary formulas.
- **Complete formal input.** Every sector coefficient is defined by a finite sum of formal products. The source's perturbative basis fixes the integration constants and all asymptotic coefficients. None of the indices occurring in the displayed path formula requires the pole subtraction used elsewhere for $\alpha=-\beta$. The path definition also avoids relying on indexing slips in intermediate numerical recursions.
- **Summation and continuation.** The Borel direction, side of positive-axis singularities and continuation along positive $v$ are fixed. The derivative-Borel convention above is equivalent to BBV (81) by integration by parts where both integrals exist. Reconstructing the energy by a definition chosen from the answer is excluded.
- **Quantifiers and endpoint.** Since $B>0$ corresponds to $0<\nu^2<1$ and $0<v<(2\log2)^{-1}$, the source's all-physical-$B$ proposal has a precise meaning. The active statement does not assert anything at $B=0$ or impose uniformity there. The source's radius estimate is evidence for this proposal, not a proof of the quantifier.
- **Completeness.** Reality of a resummed expression, finitely many matching terms, a finite Padé approximation or formal alien-derivative identities do not imply the required equality. Nor does ordinary existence of the exact energy prove that the chosen sector expansion exhausts it.

The open-status check compared several results that could otherwise be mistaken for a solution:

1. **The full formal trans-series.** The BBV papers already supply it. Their later explicit statement that analytic reconstruction remains unproved prevents the formal construction from being counted as a resolution of the present claim.
2. **Partial-series convergence.** The SIGMA 2025 discussion treats convergence at fixed perturbative order as a proxy for the resummed sum and retains the latter as an open analytic problem. The two statements are not interchanged here.
3. **Recent cusp and mass-gap formulas.** [Boldis–le Plat, arXiv:2607.13140v1, §5.4, equations (119)–(120), and §6](https://arxiv.org/html/2607.13140v1), supplies formal all-order relations for the cusp anomalous dimension and O(6) mass gap in a Fredholm/BES setting. It does not prove this finite-density O(4) reconstruction theorem. Those newly supplied formal relations are not added here as open questions.
4. **Condensate reconstruction.** [Liu–Mariño, arXiv:2507.02605v2, revised 2026-04-21, §§2–4](https://arxiv.org/html/2507.02605v2), reproduces a two-point nonperturbative correction at next-to-leading order in $1/N$. It is not a fixed-$N=4$, infinite-sector thermodynamic convergence theorem.
5. **Unqualified strong resurgence.** O(3) has independent instanton data invisible to some perturbative resurgence relations, as separated in BBV 2025 §6.1. This entry does not assert reconstruction from perturbative growth alone for every $O(N)$ theory. Its formal sectors and Stokes data are independently fixed.

Targeted searches on 2026-10-09 combined the exact source identifiers with O(4), Borel, resurgence, trans-series, convergence, proof and 2026. No reviewed source supplies the stated theorem or a counterexample. The cached 2026-10-07 OpenAI mathematics release catalog was also screened for resurgence, renormalons, trans-series, Wiener–Hopf, Gross–Neveu and principal chiral terms; no matching announced result was identified. The audit supports the open status without claiming exhaustive coverage of every possible publication or independently verifying the cited papers' full derivations.

**Overlap.** This is different from [#33, local-P² TS/ST](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/33-local-p2-ts-st-correspondence.md), which concerns a quantum-mirror-curve spectral determinant. It is also different from [#29, O(3) exponential spin decay](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/29-o3-lattice-mass-gap.md), whose status is tracked separately: a lattice spin-correlation estimate does not supply the O(4) Borel reconstruction statement.
