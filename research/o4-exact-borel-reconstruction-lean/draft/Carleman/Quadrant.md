# A quadrant bound for the shifted Hankel operator

这个备选推导把虚轴上的 Gamma 比值限制在第四象限，再减去该象限单位圆弧的弦中点。由此得到与正实数 B 无关的强制性下界。它可以代替[原稿](../../input/manuscript/work/analytic-bridge.md)中利用 Hardy 支撑排除 −1 特征值、再用 Fredholm 性得到强制性的步骤。下文为数学推导，尚未完成 Lean 核验。它只涉及 Hankel 实部的估计，物理解、留数和 Borel 识别仍需分别证明。

## Gamma ratio

Use the manuscript convention

$$
H(z)=\sqrt{2}\frac{\Gamma(1+z/2)}{\Gamma((1+z)/2)},\qquad
R(z)=\frac{H(-z)}{H(z)}.
$$

The corresponding Lean definitions are [whH and gammaRatio_eq_whH](../../output/O4/Gamma/Factor.lean). For $t\ge0$ put $y=t/2$ and

$$
P_n=\prod_{k=0}^{n-1}\frac{k+1/2+iy}{k+1+iy}=a_n+i b_n .
$$

The following inequalities avoid choices of argument or logarithm.

$$
a_n\ge b_n\ge0,\qquad
D_n=n(a_n^2-b_n^2)-2y a_n b_n\ge0 .
$$

At $n=0$ they follow from $P_0=1$. Write $a=a_n$, $b=b_n$ and

$$
C=(n+\tfrac12)(n+1)+y^2,\quad d=y/2,\quad
A=Ca-db,\quad B'=da+Cb .
$$

The next product is $(A+i B')/((n+1)^2+y^2)$. We have $C\ge d$ since $y^2-y/2+1/2=(y-1/4)^2+7/16$. In particular $A\ge0$ and $B'\ge0$. With $S=a^2-b^2$ an exact polynomial identity gives

$$
(n+1)(A^2-B'^2)-2y A B'
=\left((n+1)C+C^2-d^2\right)D_n
 +\left(\frac{(n+1)C}{2}-\frac{y^2}{4}\right)S .
$$

Both coefficients are nonnegative, using $C\ge y^2$ for the second. It follows that $A^2\ge B'^2$ and hence $A\ge B'$. Division by the positive denominator proves both inductive inequalities.

For $N\ge1$, the ratio of Euler approximants to $\Gamma(1+iy)$ and $\Gamma(1/2+iy)$ equals $\sqrt N\,P_{N+1}$. This indexing agrees with [Complex.GammaSeq](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean#L230). Apply `Complex.GammaSeq_tendsto_Gamma` to both arguments and use nonvanishing at positive real part. Since the cone is closed, $H(it)=a+ib$ satisfies $a\ge b\ge0$, with $a^2+b^2>0$. Therefore

$$
R(it)=\frac{a^2-b^2-2iab}{a^2+b^2},\qquad
|R(it)|=1,\quad \operatorname{Re}R(it)\ge0,\quad \operatorname{Im}R(it)\le0 .
$$

Put $R_0=(1-i)/2$ and $q=1/\sqrt2$. If $u=\operatorname{Re}R(it)$ and $v=-\operatorname{Im}R(it)$, then $u,v\ge0$ and $u^2+v^2=1$ imply $u+v\ge1$. This gives the uniform estimate

$$
|R(it)-R_0|^2=\tfrac32-u-v\le \tfrac12 .
$$

## Quadratic form

Fix $B>0$ and $0<\phi<\pi/2$. Let $\mathcal H_B$ be the Hankel operator of the manuscript with kernel

$$
h_B(t+s)=\frac1\pi\int_{0}^{\infty e^{i\phi}}
 e^{-(2B+t+s)z} R(z)\,dz .
$$

For $\phi\le\arg z\le\pi/2$, the reflected expression and the Euler beta integral give

$$
R(z)=\frac z2\left[\frac{\Gamma((1+z)/2)}{\Gamma(1+z/2)}\right]^2
\cot(\pi z/2),\qquad
\left|\frac{\Gamma((1+z)/2)}{\Gamma(1+z/2)}\right|
\le \frac{\mathrm{B}(1/2,1/2)}{\Gamma(1/2)}=\sqrt\pi .
$$

Indeed, the factor $u^{\operatorname{Re} z/2}$ in the beta integral has modulus at most one on $(0,1)$. For $|z|\ge1$ the cotangent factor is bounded by
$(1+e^{-\pi\sin\phi})/(1-e^{-\pi\sin\phi})$, using the exponential formula for cotangent. This gives $R(z)=O_\phi(|z|)$, sufficient for the following argument. The original quotient is analytic at zero and has no poles in the intervening sector. These bounds and contour exchanges still need their Lean counterparts.

For $f\in C_c^\infty(0,\infty)$ write

$$
F(z)=\int_0^\infty e^{-zs}f(s)\,ds,\qquad
G(z)=\overline{F(\overline z)} .
$$

Use the inner product linear in its second argument. Fubini's theorem gives

$$
\langle f,\mathcal H_B f\rangle
=\frac1\pi\int_{0}^{\infty e^{i\phi}}
e^{-2Bz}R(z)F(z)G(z)\,dz .
$$

The compact support and $\cos\phi>0$ justify this exchange. Both transforms are bounded at zero and $O(1/|z|^2)$ uniformly in the closed right half-plane by two integrations by parts. Split the integrand by $R=R_0+(R-R_0)$. Rotate the constant term down to the positive real axis, and the remainder up to the positive imaginary axis. No pole lies in either sector for the corresponding integrand. The small arcs contribute $O(r)$, the large arcs $O(1/r^2)$. This yields

$$
\begin{aligned}
\langle f,\mathcal H_B f\rangle
&=\frac{R_0}{\pi}\int_0^\infty e^{-2Bx}|F(x)|^2\,dx\\
&\quad+\frac{i}{\pi}\int_0^\infty e^{-2iB\omega}
(R(i\omega)-R_0)F(i\omega)\overline{F(-i\omega)}\,d\omega .
\end{aligned}
$$

The first term has nonnegative real part. The second has modulus at most

$$
\frac q\pi\int_0^\infty |F(i\omega)||F(-i\omega)|\,d\omega
\le\frac q{2\pi}\int_{\mathbb R}|F(i\omega)|^2\,d\omega
=q\|f\|_2^2 .
$$

The last normalization uses Plancherel with the angular frequency $\omega=2\pi\xi$, applied to the extension by zero of $f$. The available [Fourier comparison](../../output/O4/Bethe/Plancherel.lean) uses ordinary frequency $\xi$. The Hankel form extends continuously to the half-line $L^2$. One direct bound uses $|e^{-\rho xs}|=e^{-x s\cos\phi}$ for $\rho=e^{i\phi}$, the real [Schur estimate](../../output/O4/Carleman/Schur.lean) and dilation in $x$. The transform along this ray has operator norm at most $\sqrt{\pi/\cos\phi}$. The middle factor $e^{-2B\rho x}R(\rho x)$ is bounded. Thus the lower bound extends by density, and for $X_B=(\mathcal H_B+\mathcal H_B^*)/2$,

$$
\operatorname{Re}\langle f,(I+\mathcal H_B)f\rangle
=\langle f,(I+X_B)f\rangle
\ge (1-1/\sqrt2)\|f\|_2^2 .
$$

Both operators are invertible by coercivity, with inverse norm at most $(1-1/\sqrt2)^{-1}$. The proof requires no estimates as $B$ tends to zero and makes no endpoint claim.

## Discrete consequence

If the separate residue calculation gives $\mathcal H_B=X_B-iVV^*$, put $T=V^*(I+\mathcal H_B)^{-1}V$. The resolvent identities give

$$
\|T u\|^2+\|(I+iT)u\|^2=\|u\|^2,\qquad
(I+iT)^{-1}=I-iV^*(I+X_B)^{-1}V .
$$

Consequently $\|T\|^2\le 1-(1+\|V\|^2/(1-q))^{-2}<1$. The quadratic argument avoids compactness and the exclusion of the spectral point $-1$. It does not identify the physical observable with the residue equation.
