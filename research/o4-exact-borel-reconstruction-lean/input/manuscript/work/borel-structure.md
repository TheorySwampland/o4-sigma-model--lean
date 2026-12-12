# Borel identification from the O(4) continuum equation

This note develops an analytic identification of the frozen formal basis with upper lateral sums. It is a candidate proof component, not an independently reviewed theorem. The all-$B$ continuation and the infinite sector sum are separate arguments developed in `analytic-bridge.md`.

## Source and convention

The formal equation and scalar output are BBV 2025, equations (57) and (59), in the [version-locked source](../input/arxiv-2501.16435v2/source/paper_compact_plain2.tex). For O(4), $a=b=0$ and $L=-2\log 2$.

Write $R(\kappa)=H(-\kappa)/H(\kappa)$. The gamma reflection formula gives

$$
R(\kappa)=
\frac{\Gamma(1-\kappa/2)\Gamma((1+\kappa)/2)}
{\Gamma(1+\kappa/2)\Gamma((1-\kappa)/2)}
=\frac{2}{\kappa}
\left[\frac{\Gamma((1+\kappa)/2)}{\Gamma(\kappa/2)}\right]^2
\cot\frac{\pi\kappa}{2}.
$$

Thus the kernel in the frozen coupling is

$$
\mathcal A(y)=a(vy),\qquad a(\kappa)=4^\kappa R(\kappa),
\qquad a(\kappa)=1+O(\kappa^3).
$$

The last identity uses the specified coupling; replacing it by $R(vy)$ would change the perturbative coefficients. Also

$$
e^{-y}a(vy)=e^{-2B\kappa}R(\kappa),\qquad \kappa=vy.
$$

$R$ is meromorphic with its poles and zeros on the real axis. In each closed angular subsector of the upper half-plane, the gamma quotient estimate and $\cot(\pi\kappa/2)\to-i$ imply that $R$ is bounded at infinity. Consequently $|a(\kappa)|\leq C e^{c|\kappa|}$ there. The constants may depend on the subsector. They need not be uniform as its boundary approaches the real axis.

## Weighted equation

Let $\lambda=e^{i\theta}$ with $|\theta|<\pi/2$ and require $v\lambda$ to lie in the upper half-plane. On the ray $y=\lambda x$, $x>0$, put

$$
f_\alpha(x;v)=e^{-\lambda x/2}P_\alpha(\lambda x;v).
$$

The formal continuum equation becomes the genuine equation on $L^2(0,\infty)$

$$
(I+T_{v,\lambda})f_\alpha=g_{\alpha,v,\lambda},
$$

where

$$
T_{v,\lambda}(x,y)=
\frac{e^{-\lambda(x+y)/2}a(v\lambda y)}{\pi(x+y)},
\qquad
g_{\alpha,v,\lambda}(x)=
\frac{e^{-\lambda x/2}}{\alpha-v\lambda x}.
$$

For the basis entries used in the problem, $\alpha$ and $\beta$ are nonzero real numbers, and $\alpha+\beta\neq0$. A closed upper angular subsector keeps both rational source denominators uniformly away from zero after scaling.

The scalar output is

$$
A_{\alpha,\beta}^{(+)}(v)=
\frac1{\alpha+\beta}
+\frac{v\lambda}{\pi}
\int_0^\infty
\frac{e^{-\lambda y/2}a(v\lambda y)}{\beta-v\lambda y}
f_\alpha(y;v)\,dy.
$$

The integral is a continuous bilinear pairing on $L^2$; it is not a Hermitian pairing.

## Leading inverse

Let $C(x,y)=1/[\pi(x+y)]$ be the normalized Carleman operator. It is positive and has norm one. At $v=0$,

$$
T_{0,\lambda}=M_\lambda C M_\lambda,
\qquad M_\lambda(x)=e^{-\lambda x/2}.
$$

For $\lambda=1$ this is positive, so $I+T_{0,1}$ is invertible. For general $|\theta|<\pi/2$, $T_{0,\lambda}-T_{0,1}$ is Hilbert–Schmidt, since its squared Hilbert–Schmidt norm is

$$
\frac1{\pi^2}\int_0^\infty
\frac{|e^{-\lambda t/2}-e^{-t/2}|^2}{t}\,dt<\infty.
$$

The numerator vanishes quadratically at zero and decays exponentially at infinity. Hence $I+T_{0,\lambda}$ is Fredholm of index zero. Moreover, for every nonzero $f$,

$$
\|T_{0,\lambda}f\|
\leq\|M_\lambda f\|<\|f\|.
$$

It follows that $-1$ is not an eigenvalue and $I+T_{0,\lambda}$ is invertible. The inverse norm is uniformly bounded when $\theta$ ranges over a compact subinterval of $(-\pi/2,\pi/2)$, by operator-norm continuity.

## Gevrey estimate

Fix compact angular restrictions

$$
|\theta|\leq\frac\pi2-\eta,
\qquad
\delta\leq\arg(v\lambda)\leq\pi-\delta.
$$

The analytic germ of $a$ at zero and its exponential bound in this upper sector give, for all $N\geq0$,

$$
\left|a(\kappa)-\sum_{j=0}^{N-1}a_j\kappa^j\right|
\leq C D^N|\kappa|^N e^{c|\kappa|}.
$$

One elementary derivation splits at a radius smaller than the nearest pole. Inside that radius, Cauchy's estimate bounds the Taylor remainder. Outside it, the Taylor coefficient bound and the global exponential bound give the displayed estimate after increasing $D$. No large-order statement from resurgence is used.

For the operator remainder with $N\geq1$, use

$$
\int_0^\infty\frac{dx}{(x+y)^2}=\frac1y.
$$

For sufficiently small $|v|$, uniformly under the stated angular restrictions, its squared Hilbert–Schmidt norm is bounded by

$$
C D^{2N}|v|^{2N}
\int_0^\infty e^{-c_0y}y^{2N-1}\,dy
=C D^{2N}|v|^{2N}\frac{\Gamma(2N)}{c_0^{2N}}.
$$

Since $\sqrt{\Gamma(2N)}\leq C_1^N N!$, this is a Gevrey-1 remainder bound in operator norm. The same argument, with $\Gamma(2N+1)$, gives the $L^2$ bound for the rational source and output vector. The source remainder follows directly from the finite geometric-series identity, because the denominator has a fixed angular separation from its real pole.

In particular, $T_{v,\lambda}-T_{0,\lambda}=O(v^3)$ in Hilbert–Schmidt norm. Thus $I+T_{v,\lambda}$ is invertible for sufficiently small $v$. Holomorphic inversion and the usual factorial convolution estimate imply Gevrey-1 closure under inversion, multiplication and continuous bilinear pairing. Equivalently, one inserts the truncated formal inverse into the equation and estimates the residual using the uniformly bounded exact inverse. Therefore $A_{\alpha,\beta}^{(+)}$ has a Gevrey-1 expansion.

This expansion is exactly the frozen formal $A_{\alpha,\beta}$. At each order its defining equation is the BBV equation with the Taylor-expanded kernel and rational source, and the invertible leading operator fixes the coefficient uniquely. Formal contour rotation does not cross a pole because all expanded sources are polynomial and the Cauchy denominator has its pole on the opposite ray. This avoids using differential equations to choose integration constants.

## Angular gluing and summability

In the original $\kappa$ variable, each of these equations uses an upper-half-plane ray. The solution on that ray extends to other upper rays through its Cauchy integral representation. The potential Cauchy pole is at minus the integration variable and therefore lies in the lower half-plane; the source poles lie on the real boundary. For a closed wedge between two admissible upper rays, the Cauchy representation and Cauchy–Schwarz give $P_\alpha(\kappa)=O(|\kappa|^{-1/2})$ at the origin, while its exponentially integrable density gives $P_\alpha(\kappa)=O(|\kappa|^{-1})$ at infinity. These estimates remove the small and large connecting arcs, respectively. Exponential decay then allows contour rotation. Uniqueness of the small-$v$ solution identifies the rotated solution with the solution constructed on the second ray.

Fix any $d\in(0,\pi)$. Choose a sufficiently small $\epsilon>0$. The interval

$$
d-\frac\pi2-\epsilon
\leq\arg v\leq
d+\frac\pi2+\epsilon
$$

can be covered by finitely many choices of $\theta$ such that $|\theta|<\pi/2$ and $0<\arg v+\theta<\pi$, with positive angular margins. The preceding construction and gluing then give a holomorphic scalar function with a uniform Gevrey-1 expansion on a small sector of opening greater than $\pi$, centered at $d$.

Watson's Borel summability theorem identifies this function with the directional Borel–Laplace sum of its formal expansion in direction $d$. A convenient statement is O. Costin, *Asymptotics and Borel Summability*, [Theorem 4.135 in the author's book manuscript](https://people.math.osu.edu/costin.9/pages/p117.pdf). A constant term and finitely many initial powers may first be subtracted to match that statement. The theorem produces the derivative-Borel convention used by the problem after this harmless subtraction.

Thus every required basis entry is Borel summable in each strictly upper direction $0<d<\pi$. The derivative Borel germs supplied by Watson's theorem agree near zero, so uniqueness of analytic continuation identifies them throughout the upper half-plane. On each closed angular wedge $[d_1,d_2]\Subset(0,\pi)$, a finite covering by the theorem's continuation sectors gives a bound

$$
|\widehat A_{\alpha,\beta}(t)|\leq C e^{c|t|}.
$$

Here $C$ and $c$ may depend on the wedge.

For $0<d_1<d_2<\pi/2$, take positive $v$ so small that $\cos d_2/v>c$. The large connecting arc between the rays $d_1$ and $d_2$ then contributes at most a constant times

$$
r\exp[-(\cos d_2/v-c)r]\longrightarrow0.
$$

The small connecting arc vanishes because the Borel germ is analytic at zero. Cauchy's theorem therefore proves equality of the two actual Laplace integrals on a nonempty positive-$v$ interval. Consequently every fixed upper direction in $(0,\pi/2)$ defines the same germ on the positive $v$ axis.

This proves the required initial upper lateral sum: fix any one such direction $d_0$ and choose a sufficiently small positive-$v$ interval on which its Laplace integral converges. The resulting analytic germ is independent of the fixed upper contour. A radius uniform in $d_0\downarrow0$ is unnecessary for this germ statement. The problem explicitly continues a lateral-sum germ and prescribes passage above the positive singularities; it does not require the absolute integrability of a pointwise boundary value on the singular ray. This reading also matches the pinned BBV convention: the caption of the convergence figure in section 7 states that its lateral integrations use the fixed acute angle $\varphi=3/5$.

Finite sums and products preserve summability, so the same conclusion holds for each fixed sector $F_n$. The multiplication property follows from the Borel convolution formula and Fubini's theorem on a fixed nonsingular ray, followed by the same contour-independent continuation.

## Handoff

The local result identifies the continuum resolvent with the frozen Borel sums without defining them from the energy. The companion [operator argument](analytic-bridge.md) proves nonsingular continuation for every $B>0$ and strict contraction of the discrete interaction. [Sector regrouping](sector-convergence.md#conditional-analytic-sector-regrouping) then proves absolute convergence in total sector order, and [exact reconstruction](exact-reconstruction.md) identifies the result with the independent Bethe-ansatz energy. The assembled result is in [the report](../output/result.md).
