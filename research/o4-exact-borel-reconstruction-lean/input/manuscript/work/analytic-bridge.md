# Analytic bridge

## Status

This note develops the operator argument for every positive $B$. It does not by itself identify the contour-defined functions with the pinned lateral Borel sums. That identification is treated separately. The calculation below gives a route from the contour basis to a strict contraction for the discrete sector interaction; it is stronger than entrywise numerical domination and does not require that domination.

The source of the contour equation and the definition of $A_{\alpha,\beta}$ is [BBV 2025, §3](../input/arxiv-2501.16435v2/source/paper_compact_plain2.tex), particularly the equations labelled `eq:Qeq`, `eq:Qn`, `eq:Aab`, and `eq:qn`. The Fourier support argument below was developed jointly with the root agent. These deductions are exploratory results and await independent review.

## O(4) kernel

Put

$$
H(\kappa)=\sqrt2\frac{\Gamma(1+\kappa/2)}{\Gamma((1+\kappa)/2)},\qquad
R(\kappa)=\frac{H(-\kappa)}{H(\kappa)}.
$$

The reflection identity gives

$$
R(\kappa)=\frac2\kappa
\left[\frac{\Gamma((1+\kappa)/2)}{\Gamma(\kappa/2)}\right]^2
\cot\frac{\pi\kappa}{2}.
$$

The apparent singularity at zero is removable, with $R(0)=1$. Its positive poles are $2\ell$, their residues are precisely the positive $s_\ell$ in the problem, and its positive odd zeros are simple. Along the imaginary axis,

$$
|R(it)|=1.
$$

Write $G_+(i\kappa)=\kappa^{-1/2}H(\kappa)$ and $G_-(\omega)=G_+(-\omega)$. For real nonzero $t$,

$$
R(it)=-i\operatorname{sgn}(t)\frac{G_+(t)}{G_-(t)},\qquad
\sigma(t)=\frac{G_-(t)}{G_+(t)}.
$$

The identity $1/(G_+G_-)=1-\widetilde K$ gives $|\sigma(t)|=1$ and

$$
|1/G_\pm(t)|^2=1-\widetilde K(t)=\tanh(\pi|t|/2)\leq1.
$$

The reciprocal factors are bounded analytic functions in their respective half-planes. This also follows directly from the canonical Wiener–Hopf factorization of the nonnegative multiplier, or from its harmonic logarithm.

## Hankel representation

For fixed $B>0$, define the upper-lateral Laplace transform

$$
h_B(u)=\frac1\pi\int_{C_+}e^{-(2B+u)\kappa}R(\kappa)\,d\kappa,
\qquad u\geq0,
$$

and the operator $\mathcal H_B$ on $\mathscr H=L^2(0,\infty;dt)$ by the kernel $h_B(t+s)$. The contour can be taken on a fixed ray in the upper right quadrant and then continued to the upper boundary. Exponential damping for $B>0$ makes the residue contribution summable.

Since

$$
R(\kappa+i0)=\operatorname{PV}R(\kappa)
-i\pi\sum_{\ell\geq1}s_\ell\delta(\kappa-2\ell),
$$

we have

$$
\mathcal H_B=X_B-iVV^*,\qquad
(Vc)(t)=\sum_{\ell\geq1}c_\ell\sqrt{s_\ell}\,e^{-2B\ell}e^{-2\ell t},
$$

where $X_B$ is the real, self-adjoint part of $\mathcal H_B$. In particular,

$$
\|V\|_{\mathrm{HS}}^2
=\sum_{\ell\geq1}\frac{s_\ell e^{-4B\ell}}{4\ell}<\infty.
$$

The small-$\kappa$ expansion and Watson's Laplace estimate give

$$
h_B(u)=\frac1{\pi(2B+u)}+O_B((1+u)^{-2}).
$$

Here the remainder is bounded also for $u$ in a compact nonnegative interval. One may prove the estimate directly on a fixed tilted ray, where $R$ has no poles and has bounded large-argument gamma-ratio growth. Thus $\mathcal H_B$, and separately $X_B$, differ by a Hilbert–Schmidt operator from the positive shifted Carleman operator

$$
(J_Bf)(t)=\int_0^\infty\frac{f(s)}{\pi(2B+t+s)}\,ds.
$$

Indeed the squared Hilbert–Schmidt norm of a Hankel remainder $r(t+s)$ is $\int_0^\infty u|r(u)|^2du$. It follows that $I+X_B$ and $I+\mathcal H_B$ are Fredholm of index zero.

## Strict positivity of the real operator

Rotation to the imaginary axis, in the Fourier-distribution sense, yields

$$
\operatorname{Re}h_B(u)
=\frac1{2\pi}\int_{\mathbb R}
e^{i\omega(2B+u)}\sigma(\omega)\,d\omega.
$$

The sign here is positive. A check is $\sigma(\omega)\sim-i\operatorname{sgn}(\omega)$ near zero, which gives the positive tail $1/[\pi(2B+u)]$.

Consequently $X_B$ is the compression to $L^2(0,\infty)$ of a full-line reflection followed by a unitary Fourier multiplier and translation. Therefore $\|X_B\|\leq1$ and $I+X_B\geq0$.

To exclude an eigenvector at $-1$, use the Fourier convention

$$
\widehat f(\omega)=\int_0^\infty e^{i\omega t}f(t)\,dt.
$$

If $X_Bf=-f$, equality in the compression norm forces the full-line transformed output to equal $-f$ and to vanish on the negative half-line. Its Fourier transform gives

$$
\widehat f(-\omega)
=-e^{2iB\omega}\sigma(\omega)\widehat f(\omega).
$$

Equivalently,

$$
e^{-iB\omega}\frac{\widehat f(-\omega)}{G_-(\omega)}
=-e^{iB\omega}\frac{\widehat f(\omega)}{G_+(\omega)}.
$$

The left side is the boundary value of a lower Hardy function whose inverse Fourier transform is supported in $(-\infty,-B]$. The right side is an upper Hardy boundary value whose inverse transform is supported in $[B,\infty)$. Multiplication by $1/G_\pm$ preserves the appropriate Hardy space because those reciprocal factors are bounded and analytic. The disjoint supports imply that both sides vanish, and hence $f=0$.

Together with the Fredholm statement, this proves

$$
I+X_B\geq\delta_B I\quad\text{for some }\delta_B>0
$$

for every fixed $B>0$. This is a pointwise statement; no bound uniform as $B\downarrow0$ is asserted.

The real part of $I+\mathcal H_B$ is $I+X_B$. Coercivity therefore gives an invertible operator

$$
\mathcal R_B=(I+\mathcal H_B)^{-1},\qquad
\|\mathcal R_B\|\leq\delta_B^{-1}.
$$

This proves nonsingular continuation of the contour resolvent along the whole positive $B$ axis. Local holomorphic dependence follows by using fixed tilted contours on a complex neighborhood of each $B>0$ and applying the bounded inverse theorem.

## Basis and discrete interaction

Let $e_a(t)=e^{-at}$ for $a>0$. Factoring $1/(\kappa+\kappa')$ as a Laplace integral in the continuum equation shows that its solution with label $\alpha=-a$ is

$$
P_{-a}(\kappa)=-\int_0^\infty e^{-\kappa t}(\mathcal R_Be_a)(t)\,dt.
$$

Thus the negative-index contour basis has the exact representation

$$
A^{\mathrm{cont}}_{-a,-b}
=-\langle e_b,\mathcal R_Be_a\rangle.
$$

Define the compact operator

$$
T_B=V^*\mathcal R_BV.
$$

The weighted negative-index matrix is $-T_B$, and the weighted discrete interaction appearing in the path expansion is $-iT_B$. The two resolvent identities imply

$$
\frac{T_B-T_B^*}{2i}=T_B^*T_B=T_BT_B^*.
$$

Indeed $\mathcal H_B^*-\mathcal H_B=2iVV^*$, and applying the two forms of the resolvent identity gives the two products. Therefore $T_B$ is normal, and its spectrum lies on

$$
\operatorname{Im}\lambda=|\lambda|^2,
$$

the circle with center $i/2$ and radius $1/2$. In particular $\|T_B\|\leq1$. The only point on this circle with modulus one is $i$.

Finally,

$$
I+X_B=I+\mathcal H_B+iVV^*.
$$

The standard product-inverse identity makes invertibility of $I+X_B$ equivalent to invertibility of $I+iT_B$. Hence $i$ is not in the spectrum of $T_B$. Since $T_B$ is compact and normal,

$$
\boxed{\|T_B\|<1\quad(B>0).}
$$

This excludes the main all-$B$ obstruction in the discrete path expansion. The auxiliary-fugacity argument converting the contraction into absolute convergence of sectors is recorded in [Sector convergence](sector-convergence.md).

## Positive source

For $\alpha=1$, put

$$
g_1(t)=\frac1\pi\int_{C_+}
\frac{e^{-(2B+t)\kappa}R(\kappa)}{1-\kappa}\,d\kappa.
$$

The zero of $R$ at $\kappa=1$ removes the apparent source pole. This gives $g_1\in L^2(0,\infty)$ by the same Laplace estimate. The endpoint is

$$
b_\ell=A^{\mathrm{cont}}_{1,-2\ell}
=\frac1{1-2\ell}-\langle e_{2\ell},\mathcal R_Bg_1\rangle,
$$

so $b_\ell=O_B(\ell^{-1/2})$ suffices, and the weighted endpoint

$$
p_\ell=\sqrt{s_\ell}e^{-2B\ell}b_\ell
$$

is in $\ell^2$ with an exponential margin. The scalar generating expression, with $D_w=\operatorname{diag}(w^\ell)$, is

$$
2A^{\mathrm{cont}}_{1,1}
+2i\,p^{\mathsf T}D_w(I+iT_BD_w)^{-1}p.
$$

The transpose is bilinear, not Hermitian; norm estimates still apply. At $w=1$ it is the contour path sum before adding the separate bulk contribution $-2i\nu$.

## Bulk residue

The exact coinciding-label formula in BBV (`eq:Waa`) reads

$$
W_{\alpha,\alpha}
=\widehat A_{\alpha,\alpha}-\partial_\alpha d_\alpha
+2d_\alpha\widehat A_{\alpha,-\alpha}
+d_\alpha^2\widehat A_{-\alpha,-\alpha},
\qquad
d_\alpha=-iR(\alpha)e^{-2B\alpha}.
$$

The gamma-ratio expression immediately gives $R(1)=0$ and $R'(1)=-1$. Thus $d_1=0$ and $d'_1=i\nu$, giving

$$
W_{1,1}=\widehat A_{1,1}-i\nu,\qquad
\widehat E=2\widehat A_{1,1}-2i\nu.
$$

This is the fixed bulk term in the proposition. Its sign is determined by the upper-lateral contour and does not require a fit or a reality prescription.

## Complementary identification

The operator construction defines a contour basis independently of the energy, so it does not circularly define a Borel sum from the desired answer. Nevertheless a proof of the stated proposition must still establish two identifications explicitly:

* The pinned formal $A_{\alpha,\beta}$ is Gevrey-1, has the required upper Borel continuation, and its upper lateral sum equals $A^{\mathrm{cont}}_{\alpha,\beta}$. Formal asymptotics alone are insufficient.
* Resumming the convergent discrete equation and restoring the bulk term gives precisely the independently defined finite-interval energy. The limiting residue was computed above; the remaining exact equality uses the Wiener–Hopf equation and not just the formal path rule.

The first item is established in [the Borel argument](borel-structure.md). The second is established in [the exact reconstruction argument](exact-reconstruction.md). With those complementary identifications, the operator inequalities here yield the all-$B$ continuation and convergence used in [the assembled result](../output/result.md).
