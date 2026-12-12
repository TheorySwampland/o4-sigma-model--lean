# Sector convergence

## Result

For the frozen O(4) formal basis in the problem, write

$$
F_n(v)=\sum_{j\geq0}f_{j,n}v^j.
$$

The following preliminary result has a complete argument below, conditional only on the formal differential identities of the pinned BBV basis:

$$
\boxed{\quad
\text{For each fixed }j\geq0\text{ and }0\leq q<1,
\qquad \sum_{n\geq0}|f_{j,n}|q^n<\infty.
\quad}
$$

Thus every partial series at fixed perturbative order has radius at least one in the problem's specified variable. The argument bounds the sum of the absolute values of the individual path contributions before cancellations. It does not establish that the radius is exactly one, the observed inverse-square decay, or the convergence of the sum after Borel resummation. The constants in the argument depend on the perturbative order without a bound adequate for Borel summation.

The source is [BBV 2025](../input/arxiv-2501.16435v2/source/paper_compact_plain2.tex), especially the formal definitions around source lines 748–776 and the differential identities around lines 830–846. The complete formal input, including the master function used below, remains the pinned one; no integration constant is chosen from these identities. This is a research derivation awaiting independent review.

## Hilbert matrix estimate

Set

$$
c_\ell=\frac{\binom{2\ell}{\ell}}{4^\ell},
\qquad s_\ell=2\ell c_\ell^2.
$$

The ratio

$$
\frac{(\ell+1)c_{\ell+1}^2}{\ell c_\ell^2}
=1+\frac{1}{4\ell(\ell+1)}
$$

and the elementary central-binomial asymptotic show that

$$
0<s_\ell<\frac{2}{\pi},\qquad
\lim_{\ell\to\infty}s_\ell=\frac{2}{\pi}.
$$

The leading coefficients of the pinned basis are

$$
A_{\alpha,\beta}^{(0)}=\frac{1}{\alpha+\beta},\qquad
A_{1,-2\ell}^{(0)}=-\frac{1}{2\ell-1},\qquad
A_{-2\ell,-2m}^{(0)}=-\frac{1}{2(\ell+m)}.
$$

For \(q\in[0,1)\), introduce the positive vector and matrix on \(\ell^2(\mathbb N)\):

$$
b_\ell(q)=\frac{\sqrt{s_\ell q^\ell}}{2\ell-1},
\qquad
T_{\ell m}(q)=\frac{\sqrt{s_\ell s_m}\,q^{(\ell+m)/2}}{2(\ell+m)}.
$$

The matrix \(H_{\ell m}=1/(\ell+m)\) has norm at most \(\pi\). A short Schur-test proof uses the weight \(p_m=m^{-1/2}\) and the monotonicity of the integrand:

$$
\sum_{m\geq1}\frac{p_m}{\ell+m}
\leq\int_0^\infty\frac{x^{-1/2}}{\ell+x}\,dx
=\pi p_\ell.
$$

Consequently,

$$
\|T(1)\|\leq1,
\qquad
\|T(q)\|\leq q<1,
\qquad
\|b(q)\|^2
\leq\frac{2q}{\pi}\sum_{\ell\geq1}\frac{1}{(2\ell-1)^2}
=\frac{\pi q}{4}.
$$

Here the second bound follows by writing \(T(q)=Q(q)T(1)Q(q)\), with \(Q_{\ell\ell}(q)=q^{\ell/2}\).

For a path with \(r\) nodes, the product of its leading endpoint factors, internal factors, residues, and fugacity is precisely a term of \(b(q)^T T(q)^{r-1}b(q)\) after taking absolute values. Therefore

$$
\sum_{n\geq1}|f_{0,n}|q^n
\leq2\sum_{r\geq1}b(q)^TT(q)^{r-1}b(q)
\leq\frac{2\|b(q)\|^2}{1-q}
\leq\frac{\pi q}{2(1-q)}.
$$

The interchange of the path sums on this nonnegative majorant follows from monotone convergence. In particular, it does not assume the desired sector convergence.

## Bound at fixed perturbative order

Write

$$
a_\alpha(v)=\sum_{k\geq0}a_{\alpha,k}v^k,
\qquad f(v)=\sum_{m\geq2}f_mv^m,
\qquad a_{\alpha,0}=1.
$$

The formal differential identities inherited from the pinned basis are

$$
2\alpha\dot a_\alpha+\ddot a_\alpha=f a_\alpha,
\qquad
(\alpha+\beta)A_{\alpha,\beta}+\dot A_{\alpha,\beta}=a_\alpha a_\beta.
$$

In the specified O(4) scheme, \(\dot{}=d/dB=-2v^2\partial_v\). Comparing coefficients gives, for \(k\geq1\),

$$
a_{\alpha,k}
=\frac{4k(k-1)a_{\alpha,k-1}
-\sum_{m=2}^{k+1}f_m a_{\alpha,k+1-m}}{4\alpha k}.
$$

Induction shows that every \(a_{\alpha,k}\) is a polynomial in \(1/\alpha\), with coefficients determined by the already fixed \(f_m\). Therefore there are finite constants \(M_k\), with \(M_0=1\), such that

$$
\sup_{|\alpha|\geq1}|a_{\alpha,k}|\leq M_k.
$$

If \(A_{\alpha,\beta}(v)=\sum_{j\geq0}A_{\alpha,\beta}^{(j)}v^j\), the other identity yields

$$
(\alpha+\beta)A_{\alpha,\beta}^{(j)}
=\sum_{p=0}^j a_{\alpha,p}a_{\beta,j-p}
+2(j-1)A_{\alpha,\beta}^{(j-1)}
\quad (j\geq1).
$$

Whenever \(|\alpha|,|\beta|,|\alpha+\beta|\geq1\), this implies

$$
|A_{\alpha,\beta}^{(j)}|\leq\frac{C_j}{|\alpha+\beta|},
$$

where one may set \(C_0=1\) and

$$
C_j=\sum_{p=0}^jM_pM_{j-p}+2(j-1)C_{j-1}.
$$

All indices in the path formula satisfy these restrictions. In particular,

$$
|A_{1,-2\ell}^{(j)}|\leq\frac{C_j}{2\ell-1},
\qquad
|A_{-2\ell,-2m}^{(j)}|\leq\frac{C_j}{2(\ell+m)}.
$$

Fix \(j\) and define the finite polynomial with nonnegative coefficients

$$
D_j(t)=\sum_{k=0}^jC_kt^k,\qquad D_j(0)=1.
$$

There are \(r+1\) basis factors on a path with \(r\) nodes. Their coefficient of \(v^j\), in absolute value, is bounded by \([t^j]D_j(t)^{r+1}\) times the product of the leading magnitudes on the same path. It follows that

$$
\begin{aligned}
\sum_{n\geq1}|f_{j,n}|q^n
&\leq2\sum_{r\geq1}
[t^j]D_j(t)^{r+1}\;b(q)^TT(q)^{r-1}b(q)\\
&\leq2\|b(q)\|^2
[t^j]\frac{D_j(t)^2}{1-qD_j(t)}<\infty.
\end{aligned}
$$

For rigor in the last coefficient extraction, choose a sufficiently small positive \(t\) for which \(qD_j(t)<1\). All summands have nonnegative coefficients, so the coefficient sums are bounded by the convergent scalar geometric series. The missing \(n=0\) term is a single finite coefficient of the pinned \(2A_{1,1}\). This proves the stated result.

The same bound implies a coarse polynomial growth bound \(|f_{j,n}|=O_j(n^{j+1})\), by choosing \(q=1-1/n\). This is much weaker than the numerical inverse-square decay but sufficient for a lower bound of one on the convergence radius.

## Route after Borel summation

Let the lateral sums exist and preserve products, and write \(\mathsf A_{\alpha,\beta}(B)=\mathcal S_+A_{\alpha,\beta}(v(B))\). A sufficient, presently unproved estimate for absolute path convergence at every \(B>0\) is

$$
|\mathsf A_{-2\ell,-2m}(B)|\leq\frac{1}{2(\ell+m)},
\qquad
\sum_{\ell\geq1}s_\ell e^{-4B\ell}
|\mathsf A_{1,-2\ell}(B)|^2<\infty.
$$

The first estimate gives exactly the Hilbert matrix contraction above with \(q=e^{-4B}\). Even a bound with a factor \(C(B)\) would suffice whenever \(C(B)e^{-4B}<1\). This identifies what must be controlled; it is not yet an estimate for the actual lateral sums.

There is a useful reduction of the first estimate to the boundary functions. If lateral sums satisfy the differential identity and the selected solution has bounded large-\(B\) behavior, then for \(u,w>0\),

$$
\mathsf A_{-u,-w}(B)
=-\int_B^\infty e^{-(u+w)(t-B)}
\mathsf a_{-u}(t)\mathsf a_{-w}(t)\,dt.
$$

Thus \(|\mathsf a_{-u}(t)|\leq1\) for \(u=2,4,\ldots\) and \(t\geq B\) would imply the desired entrywise domination. The lateral master function is complex, so an ordinary real maximum principle cannot simply be applied to obtain this bound. Establishing lateral summability, this bound, and equality with the exact Fredholm energy remain separate requirements.

## Conditional analytic sector regrouping

The Hankel construction developed in the companion analytic exploration gives a stronger route that does not require entrywise domination. The argument in this section is an abstract implication. Its analytic and Borel hypotheses must be established by that construction before it becomes a proof about the conjecture.

Fix \(B>0\). Let \(\mathcal H=L^2(0,\infty)\), define \(e_a(t)=e^{-at}\), and define

$$
V:\ell^2(\mathbb N)\longrightarrow\mathcal H,
\qquad
Ve_\ell=\sqrt{s_\ell}\,e^{-2B\ell}e_{2\ell}.
$$

Here the \(e_\ell\) on the left denotes a sequence basis vector, distinguished by its domain from the function \(e_{2\ell}\) on the right. Suppose that a bounded, complex-symmetric operator \(\mathcal R\) represents the continued perturbative basis through

$$
\mathsf A_{-2\ell,-2m}=-\langle e_{2m},\mathcal R e_{2\ell}\rangle,
\qquad
\mathsf A_{1,-2\ell}=\frac{1}{1-2\ell}
-\langle e_{2\ell},\mathcal R g_1\rangle,
$$

for some \(g_1\in\mathcal H\). The first argument of the Hilbert inner product is conjugated; its displayed first arguments are real functions. Set

$$
T=V^*\mathcal R V,\qquad
p_\ell=\sqrt{s_\ell}\,e^{-2B\ell}\mathsf A_{1,-2\ell}.
$$

Assume the strict contraction

$$
\|T\|<1.
$$

The endpoint estimate

$$
|\mathsf A_{1,-2\ell}|
\leq\frac{1}{2\ell-1}
+\frac{\|\mathcal R g_1\|}{2\sqrt\ell}
$$

follows from \(\|e_{2\ell}\|=1/(2\sqrt\ell)\). Hence the endpoint vector has exponential decay.

Introduce an auxiliary complex variable \(\lambda\) and the diagonal matrix \(S_\lambda=\operatorname{diag}(\lambda^\ell)\). Define the operator and vector by their analytically continued exponentially weighted entries:

$$
T_\lambda=S_\lambda T S_\lambda,
\qquad p_\lambda=S_\lambda p.
$$

Although \(S_\lambda\) itself is unbounded when \(|\lambda|>1\), these two products are well-defined and holomorphic for \(|\lambda|<e^{2B}\). Indeed,

$$
\sum_{\ell\geq1}\|\lambda^\ell Ve_\ell\|^2
=\sum_{\ell\geq1}\frac{s_\ell}{4\ell}
\bigl(|\lambda|e^{-2B}\bigr)^{2\ell}<\infty.
$$

The holomorphic operator factorization is \(T_\lambda=V_\lambda^{\mathrm t}\mathcal R V_\lambda\), where \(V_\lambda e_\ell=\lambda^\ell Ve_\ell\) and \({}^{\mathrm t}\) denotes the bilinear transpose, not an adjoint depending antiholomorphically on \(\lambda\). Hilbert–Schmidt convergence locally uniform in \(\lambda\) makes this a trace-class holomorphic family. The endpoint estimate likewise proves \(\ell^2\)-valued holomorphy of \(p_\lambda\).

For \(|\lambda|\leq1\), the diagonal matrices are contractions, and therefore

$$
\|T_\lambda\|\leq\|T\|<1.
$$

Continuity on the compact closed unit disk gives some \(r_B>1\), with \(r_B<e^{2B}\), for which \(\sup_{|\lambda|\leq r_B}\|T_\lambda\|<1\). Consequently

$$
G_B(\lambda)
=2\mathsf A_{1,1}
+2i\,p_\lambda^{\mathrm t}
(I+iT_\lambda)^{-1}p_\lambda
$$

is holomorphic in a disk of radius strictly greater than one. It is even: if \(P=\operatorname{diag}((-1)^\ell)\), then \(T_{-\lambda}=PT_\lambda P\) and \(p_{-\lambda}=Pp_\lambda\), which leave the displayed scalar unchanged.

Near \(\lambda=0\), expand the inverse in its norm-convergent Neumann series. A term with \(r\) nodes has \(r-1\) factors of \(-iT_\lambda\). Since the negative-index basis matrix equals \(-T\) after weighting, its sign agrees with the original product of \(r\) residue factors \(i s_{\ell_j}\). Each node \(\ell\) contributes \(\lambda^{2\ell}\). Thus

$$
G_B(\lambda)=\sum_{n\geq0}C_n(B)\lambda^{2n},
$$

where \(C_n(B)\) is exactly the finite path formula evaluated in the represented basis and multiplied by \(e^{-4Bn}\). Every coefficient is a finite sum because all node indices are positive. The identification does not presume an exchange of a conditionally convergent sector sum.

For any \(1<r<r_B\), Cauchy's estimate gives

$$
|C_n(B)|\leq
\max_{|\lambda|=r}|G_B(\lambda)|\,r^{-2n},
\qquad
\sum_{n\geq0}|C_n(B)|<\infty.
$$

If the represented basis equals the prescribed upper lateral Borel sums and lateral summation is multiplicative for these finite products, then \(C_n(B)=e^{-4Bn}\mathcal S_+F_n(v(B))\). The conclusion is precisely the conjecture's absolute sector convergence at this \(B\). Equality with the energy additionally requires the independent exact-equation identification of \(G_B(1)-2ie^{-2B}\).

The role of the strict contraction is therefore sufficient to bridge the different summation orderings: path length in the operator Neumann series and total sector weight in the conjecture. A mere bound \(\|T\|\leq1\), or invertibility of \(I+iT\) alone, would not justify this particular argument on an entire disk larger than the unit disk.
