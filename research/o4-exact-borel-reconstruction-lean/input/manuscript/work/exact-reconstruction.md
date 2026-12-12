# Exact reconstruction from the contour equation

## Purpose

This note supplies the exact-equation identification after the local Borel identification and the all-positive-$B$ operator estimates. It uses the Wiener–Hopf transformation of the independently specified finite-interval equation, not the reconstruction assumption in BBV §4.2. The relevant exact formulas are in [BBV 2025, §3](../input/arxiv-2501.16435v2/source/paper_compact_plain2.tex), at the labels `eq:intX`, `eq:Qeq`, `eq:Onm`, and the coinciding-label formula `eq:Waa`.

Together with the other notes this is an exploratory proof, awaiting independent review.

## Bounded factorization

Fix $B>0$ and a ray $\kappa=\rho x$, $x>0$, with $\rho=e^{i\phi}$ and $0<\phi<\pi/2$. In the unscaled variable the contour equation is

$$
P_\alpha(\kappa)+\frac1\pi\int_{C_+}
\frac{e^{-2B\lambda}R(\lambda)P_\alpha(\lambda)}{\kappa+\lambda}\,d\lambda
=\frac1{\alpha-\kappa}.
$$

Its scalar output is

$$
\mathsf A_{\alpha,\beta}
=\frac1{\alpha+\beta}
+\frac1\pi\int_{C_+}
\frac{e^{-2B\lambda}R(\lambda)P_\alpha(\lambda)}{\beta-\lambda}\,d\lambda.
$$

The labels used below avoid $\alpha+\beta=0$. These expressions define a contour basis independently of the physical energy.

To make the correspondence with the Hankel operator explicit, let

$$
(Uf)(x)=\int_0^\infty e^{-\rho xt}f(t)\,dt,
$$

$$
(Zg)(t)=\frac\rho\pi\int_0^\infty
e^{-\rho xt}e^{-2B\rho x}R(\rho x)g(x)\,dx.
$$

Both maps are bounded on the relevant copies of $L^2(0,\infty)$. For example, taking absolute values bounds the Laplace transform by the positive real Laplace transform with scale $\cos\phi$, and its squared norm is bounded by a constant times the Carleman norm. The multiplier $e^{-2B\rho x}R(\rho x)$ is bounded. Direct integration gives

$$
UZ=K_{B,C_+},\qquad ZU=\mathcal H_B.
$$

Thus invertibility of $I+\mathcal H_B$ from [the operator argument](analytic-bridge.md) implies invertibility of the contour equation through

$$
(I+UZ)^{-1}=I-U(I+ZU)^{-1}Z.
$$

The sources $1/(\alpha-\rho x)$ belong to $L^2$ for all required real nonzero labels. This proves that the contour functions used in the Borel argument have one nonsingular continuation along every $B>0$. The same factorization justifies the negative-index and positive-source formulas in the operator note.

The basis is symmetric. Indeed, with the bilinear contour measure $d\mu=\pi^{-1}e^{-2B\lambda}R(\lambda)d\lambda$, the Cauchy kernel is symmetric and

$$
\mathsf A_{\alpha,\beta}-\frac1{\alpha+\beta}
=\int \frac{P_\alpha(\lambda)}{\beta-\lambda}\,d\mu(\lambda).
$$

The transpose resolvent identity makes this expression symmetric in $\alpha,\beta$. The exponentially damped contour integrals justify the transpose and Fubini operations, or equivalently these follow from the bounded factorizations above.

## Exact discrete equation

Write

$$
d_\ell=i s_\ell e^{-4B\ell},\qquad q_\ell=Q_1(2\ell).
$$

The exact contour deformation of the Wiener–Hopf equation for the physical source $\cosh\theta$ gives

$$
Q_1(\kappa)+K_{B,C_+}Q_1(\kappa)
+\sum_{\ell\geq1}\frac{d_\ell q_\ell}{\kappa+2\ell}
=\frac1{1-\kappa}.
$$

There is no separate source-residue term because $R(1)=0$. Applying the continuum inverse yields

$$
Q_1=P_1+\sum_{\ell\geq1}d_\ell q_\ell P_{-2\ell}.
$$

Evaluation at $2m$, using the analytic extension supplied by the Cauchy integral, gives

$$
q_m=b_m+\sum_{\ell\geq1}d_\ell q_\ell
\mathsf A_{-2\ell,-2m},\qquad
b_m=\mathsf A_{1,-2m}.
$$

Let $r_\ell=\sqrt{s_\ell}e^{-2B\ell}$, $p_\ell=r_\ell b_\ell$, and $y_\ell=r_\ell q_\ell$. The negative-index Gram formula gives the bounded equation

$$
(I+iT_B)y=p,
\qquad y=(I+iT_B)^{-1}p.
$$

The inverse exists and its Neumann expansion converges because $\|T_B\|<1$. In particular the discrete system has a unique solution in this weighted space. All residue sums used to restore $Q_1$ are absolutely convergent: $r\in\ell^2$, $y\in\ell^2$, and $d_\ell q_\ell=i r_\ell y_\ell$. The uniform bounds on the continuum solutions and evaluations supply the corresponding bounded operator interpretation.

There is no merely formal exchange at this step. At a finite residue cutoff the algebra is ordinary finite-dimensional resolvent algebra. The exponentially weighted maps converge in Hilbert–Schmidt norm, their resolvents converge by the strict contraction, and the cut integrals converge in the bounded factorization above. Hence the finite-cutoff identities pass to the infinite exact system.

One can identify the solution by transforming the already existing physical solution forward, rather than assuming an inverse contour transformation. In BBV's notation, let $R_{\rm ext}(\theta)$ denote the auxiliary exterior source supported on $\theta>B$; this is distinct from the gamma quotient $R(\kappa)$. The physical transform is

$$
X_\alpha(\omega)=\frac{G_+(\omega)}{G_+(i\alpha)}
\left[2e^{-(\alpha+i\omega)B}\widetilde R_{\rm ext}(\omega)
+\frac1{\alpha+i\omega}\right].
$$

The zero-frequency full-line equation gives

$$
\widetilde R_{\rm ext}(0)=-\frac{e^{\alpha B}}{2\alpha},
$$

because $1-\widetilde K(0)=0$ and the modified source has integral $e^{\alpha B}/\alpha$. Thus the constant term in the square bracket cancels. The exterior source has a $\theta^{-2}$ tail, inherited from $K$, so the bracket is $O(\kappa\log\kappa)$ at $\omega=i\kappa$ near zero. Since $G_+(i\kappa)=O(\kappa^{-1/2})$, the physical $Q_\alpha(\kappa)=X_\alpha(i\kappa)$ is $O(\kappa^{1/2}\log\kappa)$ and belongs to $L^2$ near the contour origin. At large $\kappa$ on a right-quadrant ray, the exterior Laplace transform and its finite edge value give $Q_\alpha(\kappa)=O(\kappa^{-1})$. The same bound at the positive even evaluation points places its residue vector in the weighted $\ell^2$ space.

These bounds justify the contour deformation of the exact Wiener–Hopf equation, including the vanishing small arc and the exponentially damped large arc. The forward transform of the physical solution therefore belongs to the space in which the displayed contour/discrete system has a unique solution. It must equal the solution constructed by the bounded inverses. This proves the exact-equation identification without inferring completeness merely from asymptotics.

This use of the exact Wiener–Hopf equation is separate from BBV's unproved assumption that its formal perturbative coefficients can be Borel summed. That latter identification is supplied by [the local Gevrey argument](borel-structure.md).

## Diagonal observable and bulk residue

For distinct positive source and output labels near one, the exact observable formula of BBV gives the cut contribution, the discrete residue contribution, and the two source residues. The coinciding-label limit is

$$
W_{\alpha,\alpha}
=\widehat{\mathsf A}_{\alpha,\alpha}
-\partial_\alpha d_\alpha
+2d_\alpha\widehat{\mathsf A}_{\alpha,-\alpha}
+d_\alpha^2\widehat{\mathsf A}_{-\alpha,-\alpha},
$$

with the source-pole subtraction convention of that formula and

$$
d_\alpha=-iR(\alpha)e^{-2B\alpha}.
$$

Only the derivative term survives at $\alpha=1$. The gamma reflection formula gives

$$
R(1)=0,\qquad R'(1)=-1,
\qquad d_1=0,\qquad d'_1=i e^{-2B}.
$$

Consequently

$$
W_{1,1}=\widehat{\mathsf A}_{1,1}-i e^{-2B}.
$$

The convergent discrete solution supplies

$$
\widehat{\mathsf A}_{1,1}
=\mathsf A_{1,1}+\sum_{\ell\geq1}d_\ell q_\ell b_\ell
=\mathsf A_{1,1}
+i p^{\mathsf T}(I+iT_B)^{-1}p.
$$

The product is bilinear; it is not a Hermitian quadratic form. Since $G_+(i)^2=\pi/2$, the normalization in the problem gives $\widehat E=2W_{1,1}$. Thus the exact identity is

$$
\boxed{\displaystyle
\widehat E(B)=-2i e^{-2B}
+2\mathsf A_{1,1}(B)
+2i p^{\mathsf T}(I+iT_B)^{-1}p.
}
$$

This is an equality of complex numbers with the independently defined real energy on the left. Reality is a consequence of the exact-equation identification; it has not been used to fit a constant or choose a trans-series parameter.

## Relation to sector order

The auxiliary-variable argument in [the sector note](sector-convergence.md#conditional-analytic-sector-regrouping) identifies the Taylor coefficient of $\lambda^{2n}$ in

$$
2\mathsf A_{1,1}
+2i p_\lambda^{\mathsf T}(I+iT_{B,\lambda})^{-1}p_\lambda
$$

with the finite path formula for $e^{-4Bn}F_n$ evaluated in the contour basis. That function is holomorphic in a disk $|\lambda|<r_B$ with $r_B>1$. Cauchy's estimate therefore proves absolute convergence in the actual sector ordering, not just convergence in path length.

After identifying $\mathsf A$ with the pinned upper lateral sums, multiplicativity for finite products turns the displayed exact identity into the specified Borel reconstruction. No limit at $B=0$, no uniform remainder there, and no exact auxiliary radius of one are needed.
