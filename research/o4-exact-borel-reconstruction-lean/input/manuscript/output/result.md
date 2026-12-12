# O(4) exact Borel reconstruction

## Result

The specified proposition has an affirmative proof assembled below and in the linked derivation. **This is a research result awaiting independent review.** The proof retains the pinned formal coefficients, the upper lateral prescription, the coupling $v=(2B+2\log2)^{-1}$, the finite path definition of each sector, and the bulk term $-2i e^{-2B}$.

More precisely, for every sector $n\geq0$, the prescribed upper lateral Borel-sum germ exists and continues without singularities along

$$
0<v<(2\log2)^{-1}.
$$

For every $B>0$,

$$
\sum_{n\geq0}e^{-4Bn}|\mathcal S_+F_n(v(B))|<\infty,
$$

and

$$
\boxed{\displaystyle
\widehat E(B)=-2i e^{-2B}
+\sum_{n\geq0}e^{-4Bn}\mathcal S_+F_n(v(B)).
}
$$

The equality is with the independent finite-interval Bethe-ansatz observable in [the problem](../input/62-o4-exact-borel-reconstruction.md). The construction does not choose a trans-series parameter from that observable.

## Proof architecture

The proof has four analytic steps. Each is given in a separate note so the local summability argument and the global operator argument can be read independently.

| Step | Main statement | Derivation |
| --- | --- | --- |
| Local Borel identification | The contour basis has the pinned Gevrey-1 expansion in sectors wider than $\pi$ and is its upper lateral sum. | [Borel identification](../work/borel-structure.md) |
| Continuation and contraction | The contour resolvent is invertible for every $B>0$; its discrete interaction is a strict contraction. | [Operator argument](../work/analytic-bridge.md) |
| Sector ordering | An auxiliary holomorphic generating function controls the finite path sectors absolutely at the physical value. | [Sector regrouping](../work/sector-convergence.md#conditional-analytic-sector-regrouping) |
| Exact observable | The convergent contour/residue solution is the exact Wiener–Hopf solution, with the required diagonal bulk residue. | [Exact reconstruction](../work/exact-reconstruction.md) |

The following summary identifies how these steps meet the proposition's quantifiers.

## Local summability

For O(4), put

$$
R(\kappa)=\frac{\Gamma(1-\kappa/2)\Gamma((1+\kappa)/2)}
{\Gamma(1+\kappa/2)\Gamma((1-\kappa)/2)},
\qquad a(\kappa)=4^\kappa R(\kappa).
$$

The factor $4^\kappa$ is essential: it preserves the specified coupling scheme. The formal kernel in BBV (57) is $a(vy)$ and $a(\kappa)=1+O(\kappa^3)$.

On an admissible upper ray, exponential weighting converts the formal equation into a bounded-operator equation on $L^2(0,\infty)$. Its leading operator is a complex-damped Carleman operator. Its inverse exists by a compact-perturbation argument and the strict norm decrease of its exponential multipliers. The Taylor remainder of the gamma quotient has a global bound on each closed upper angular sector; after integration this gives an operator remainder of size

$$
C D^N N! |v|^N.
$$

The inverse, the source, and the scalar output retain this Gevrey-1 bound. Formal coefficient uniqueness identifies the result directly with the pinned equations (57) and (59); differential equations are not used to select integration constants.

Contour rotation gives a common holomorphic solution on a $v$-sector of opening greater than $\pi$ about every strictly upper direction. Watson's summability theorem then supplies the Borel germ and its upper directional Laplace integrals. An explicit large-arc estimate identifies those integrals on overlapping small positive-$v$ intervals, so they define one upper lateral germ. One fixed upper contour gives an actual convergent initial Laplace integral. This uses the contour/germ meaning in the problem; pointwise absolute integrability of a boundary value directly on the singular ray is not an additional assumption.

Finite convolution and product identities for Laplace integrals identify the lateral sum of each finite path product. Thus every $F_n$ has the required initial lateral sum.

## Global operator estimate

Define the Hankel operator $\mathcal H_B$ by

$$
h_B(t+s)=\frac1\pi\int_{C_+}
e^{-(2B+t+s)\kappa}R(\kappa)\,d\kappa.
$$

Its upper boundary decomposition is

$$
\mathcal H_B=X_B-iV_BV_B^*,
\qquad
V_B e_\ell=\sqrt{s_\ell}e^{-2B\ell}e^{-2\ell t}.
$$

The real part $X_B$ is a self-adjoint contraction: it is the compression of a full-line reflection with the unimodular Wiener–Hopf multiplier $\sigma=G_-/G_+$. Both $X_B$ and $\mathcal H_B$ differ by a Hilbert–Schmidt operator from the positive shifted Carleman kernel $1/[\pi(2B+t+s)]$.

A Fourier–Hardy support argument excludes the eigenvalue $-1$ of $X_B$. If $X_Bf=-f$, equality in the compression norm would force

$$
e^{-iB\omega}\frac{\widehat f(-\omega)}{G_-(\omega)}
=-e^{iB\omega}\frac{\widehat f(\omega)}{G_+(\omega)}.
$$

The two inverse Fourier transforms have disjoint supports, in $(-\infty,-B]$ and $[B,\infty)$ respectively. The reciprocal Wiener–Hopf factors preserve the relevant Hardy spaces. Hence $f=0$. Fredholmness and positivity now give

$$
I+X_B\geq\delta_B I>0.
$$

Consequently $\mathcal R_B=(I+\mathcal H_B)^{-1}$ exists for every $B>0$ and depends holomorphically on $B$ in a neighborhood of each positive point. A bounded Laplace factorization transfers this statement to the original contour basis. This proves the nonsingular continuation of the same Borel-sum germ throughout the required interval.

The discrete interaction is controlled by

$$
T_B=V_B^*\mathcal R_BV_B,
\qquad
\frac{T_B-T_B^*}{2i}=T_B^*T_B=T_BT_B^*.
$$

It is compact and normal. Its spectrum lies on the circle $\operatorname{Im}\lambda=|\lambda|^2$. The identity

$$
I+X_B=I+\mathcal H_B+iV_BV_B^*
$$

excludes its only possible unit-modulus spectral point, $i$. Therefore

$$
\boxed{\|T_B\|<1\qquad\text{for every }B>0.}
$$

No estimate uniform at $B=0$ is needed.

## Absolute sector convergence

The contour basis satisfies

$$
\mathsf A_{-2\ell,-2m}
=-\langle e^{-2mt},\mathcal R_B e^{-2\ell t}\rangle.
$$

The endpoint vector $p_\ell=\sqrt{s_\ell}e^{-2B\ell}\mathsf A_{1,-2\ell}$ has an exponential margin of decay. Introduce $S_\lambda=\operatorname{diag}(\lambda^\ell)$ and define the exponentially weighted products

$$
T_{B,\lambda}=S_\lambda T_B S_\lambda,
\qquad p_\lambda=S_\lambda p.
$$

These products are holomorphic for $|\lambda|<e^{2B}$, even where $S_\lambda$ alone is unbounded. The strict contraction on $|\lambda|\leq1$ persists in a slightly larger disk. Therefore

$$
G_B(\lambda)=2\mathsf A_{1,1}
+2i p_\lambda^{\mathsf T}(I+iT_{B,\lambda})^{-1}p_\lambda
$$

is an even holomorphic function in some disk of radius $r_B>1$. Its coefficient of $\lambda^{2n}$ is precisely $e^{-4Bn}\mathcal S_+F_n(v(B))$: expanding the inverse near zero reproduces the specified finite paths, signs, and residue factors. Cauchy's estimate gives an exponentially summable majorant at $\lambda=1$. This proves convergence in total sector order, rather than just in the number of nodes in a path.

## Exact equality

The exact Wiener–Hopf contour equation for the original integral equation has the discrete residues $d_\ell=i s_\ell e^{-4B\ell}$. The bounded continuum inverse and the convergent discrete inverse above solve that equation, so its scalar output equals the independent energy. At the coinciding labels $\alpha=\beta=1$, the source residue is

$$
d_\alpha=-iR(\alpha)e^{-2B\alpha},
\qquad R(1)=0,\quad R'(1)=-1.
$$

The surviving diagonal residue is $-2d'_1=-2i e^{-2B}$. With $G_+(i)^2=\pi/2$, the stated normalization is $\widehat E=2W_{1,1}$, and the exact equation gives

$$
\widehat E(B)=-2i e^{-2B}+G_B(1).
$$

Substitution of the absolutely convergent Taylor expansion of $G_B$ proves the asserted reconstruction. Imaginary cancellation follows from this equality; it is not used to determine any coefficient.

## Additional result and computation

An auxiliary result, proved directly from the pinned formal identities, is

$$
\sum_{n\geq0}|f_{j,n}|q^n<\infty
\qquad(j\geq0\text{ fixed},\ 0\leq q<1).
$$

Thus every partial series at fixed perturbative order has radius at least one. The argument does not claim the radius is exactly one or establish the observed $n^{-2}$ decay. See [the Hilbert matrix derivation](../work/sector-convergence.md).

A separate [numerical probe](../work/contour_probe.py) compares the contour-resolvent formula to a direct Nyström solution of the original finite-interval equation. At $B=0.01,0.1,0.5,1,5$, the recorded absolute discrepancies are between approximately $10^{-15}$ and $1.3\times10^{-14}$; see [the numerical record](../work/numerical-note.md). These double-precision checks support the normalization and contour signs. The analytic proof, not those checks, supplies the all-$B$ conclusion.
