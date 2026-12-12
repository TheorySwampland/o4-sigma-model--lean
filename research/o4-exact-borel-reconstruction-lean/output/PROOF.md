# Atlas 62 · 证明索引 / Proof guide

[原题](../input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Challenge.lean) · [原始定义](ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Definition.lean) · [整题定理](Solution.lean#L112) · [实际类型和传递公理](../work/check/Final.txt)

所有本题声明在 `ResearchAtlas.Atlas0062O4ExactBorelReconstruction` 命名空间下。`Solution.lean` 只使用已证明的定理实例化四个条件。`exact_borel_reconstruction` 没有附加参数、正则性假设或可和性假设。

The theorem uses one formal basis and one family of upper sums for the whole physical interval. For each positive rapidity the finite Bethe equation determines the density independently. Write $v=(2B+2\log 2)^{-1}$ and $\nu=e^{-2B}$. The two conclusions at that rapidity are
$$
\sum_{n\ge 0}\nu^{2n}|s_n(v)|<\infty,
\qquad
E(B,\chi)=-2i\nu+\sum_{n\ge 0}\nu^{2n}s_n(v).
$$
The first sum takes the norm after the finite sum over ordered compositions of $n$. The second identity holds in $\mathbb C$. The range is $B>0$, equivalently $0<v<(2\log 2)^{-1}$.

## 引用 / Citation

| 对象 | Lean 声明 | Scope |
| --- | --- | --- |
| 完整题面 | [`exact_borel_reconstruction`](Solution.lean#L112) | The original existential statement, including every degree and every positive $B$. |
| 指定基 | [`existsUnique_perturbativeBasis`](O4/Carleman/Basis.lean#L85) | Existence and uniqueness in the prescribed real weighted $L^2$ space. |
| 独立密度 | [`existsUnique_rapidityDensity`](O4/Bethe/Density.lean#L114) | Existence and uniqueness for the finite-interval integral equation with source $\cosh$. |
| 明确的逐扇区上侧和 | [`physicalSector_upper`](Solution.lean#L60) | A specified `IsUpperSum` witness for each sector, with the original derivative Borel transform. |
| 任意题定密度的能量 | [`physicalSector_energy`](Solution.lean#L64) | Absolute summability and the exact equality for any solution of the density equation. |
| 实轴能量公式 | [`Hankel.energy_identity`](O4/Hankel/Energy.lean#L33) | A separate formula before deforming the contour or introducing a Borel sum. |

## 全阶系数 / Every coefficient

[原稿加权方程](../input/manuscript/work/borel-structure.md#weighted-equation) · [系数与余项核验](../work/check/Cone.txt)

`Carleman.basis` 在标号 $1,-2,-4,\dots$ 上求解 BBV (57) 的逐阶加权方程。BBV (59) 的常数项直接保留。正次数 $m+1$ 保留核、向量和分母展开次数之和为 $m$ 的全部项。[`rotatedReadout_eq_coeff`](O4/Carleman/Identification.lean#L362) 对所有标号及阶数证明，复尺度下的标量系数等于上述实基产生的原系数。

Positive real dilation intertwines the Carleman operator and cancels the Jacobian in the scalar pairing. Analytic uniqueness extends the **coefficient** identity to the open right half-plane. The actual equation is used only where its ray avoids the poles and the damping dominates growth. [`actualEntry_on_cone_regular`](O4/Carleman/Gevrey.lean#L95) proves the analytic estimates with the factorial remainder for every truncation order.

## 射线选择 / Ray selection

[原稿角域拼合](../input/manuscript/work/borel-structure.md#angular-gluing-and-summability) · [两尺度补证](../work/BRIDGE.md) · [上侧和核验](../work/check/Lateral.txt)

[`physicalEdge`](Solution.lean#L33) 在全部物理区间采用固定射线 $1+i$。这是实际条目的计算方式。题面 Borel 积分仍用每个充分小的正角 $\theta$。[`fixedEntry_eq_actual_initial`](O4/Sector/Matching.lean#L122) 给出每个第一象限尺度自己的匹配初段。[`HasConeExpansion.upper`](O4/Borel/Angle.lean#L196) 用两个凸锥覆盖该角的相切圆盘，交上的一致性来自短正实段。

The finite path products use ordinary Cauchy multiplication, including the factor $+i\,\mathrm{residue}(\ell)$ at each internal node. [`sector_isUpperSum`](O4/Borel/Upper.lean) uses the uniform Gevrey estimate and the adapted PaperLib Nevanlinna–Sokal theorem. Near zero the Borel branch sums the series with coefficients $[v^{k+1}]F/k!$. Along the ray it is analytic at every nonnegative parameter. The integral includes the tangent, the constant coefficient and the original truncation limit. A direction may have its own initial interval.

## 物理对象 / Independent observable

[原稿对角观测量](../input/manuscript/work/exact-reconstruction.md#diagonal-observable-and-bulk-residue) · [实轴核验](../work/check/Physical.txt) · [投影核验](../work/check/Frequency.txt) · [正下界核验](../work/check/Gap.txt)

从有限区间密度开始，先在零频证明外源常数抵消。只在非零频率除以 Wiener–Hopf 符号。[`physical_boundary_data`](O4/Bethe/Boundary.lean#L80) 给出两个 Hardy 代表。[`physical_trace`](O4/Hankel/Match.lean) 用逆 Paley–Wiener 定理和 $\omega=2\pi\xi$ 将它们化为半轴向量。反射源 $p_0$ 的范数平方为 $1/2$。令 $N$ 为半轴 Fourier 等距嵌入，$J_B$ 为带相位的反射，$X=N^*J_BN$，$W=N^*J_Bp_0$，$j_0=\langle p_0,J_Bp_0\rangle$。

The closed quadrant bound for the Gamma phase gives a comparison with the chord midpoint. The comparison compression is $D^*D/(2\pi)$ for a damped Laplace transform. [`X_gap`](O4/Hankel/Gap.lean#L171) proves $I+X\ge (1-1/\sqrt2)I$ for every $B>0$. The two projections then give
$$
E=1+2j_0-2\langle W,(I+X)^{-1}W\rangle.
$$

## 留数与总阶 / Residue and sector order

[原稿 Hankel 表示](../input/manuscript/work/analytic-bridge.md#hankel-representation) · [离散消去](../input/manuscript/work/exact-reconstruction.md#exact-discrete-equation) · [留数核验](../work/check/Jump.txt) · [射线算子核验](../work/check/Ray.txt)

[`Hankel.represents`](O4/Hankel/Representation.lean#L105) 分别证明实部核、列和标量表示。[`gammaMomentIntegral_jump`](O4/Gamma/Hankel.lean#L206) 对源分母次数 $k=0,1,2$ 求出全部正偶极点及源点的贡献。只在 $k=2$ 时，源点 $1$ 留下 $-e^{-A}$。令 $V$ 为指数列合成算子，$d$ 为极点向量。三项轮廓数据为
$$
T=X-iVV^*,\qquad
g=W-iVd,\qquad
C=j_0-i\langle d,d\rangle+i\nu .
$$
输出行是 $x\mapsto\langle W,x\rangle-i\langle d,V^*x\rangle$。内积第一槽取共轭，直接使用 $\langle g,x\rangle$ 会改变符号。

[`Represents.entry`](O4/Sector/Physical.lean#L265) identifies all four external and internal label combinations. [`transfer_norm_lt_one`](O4/Sector/Dissipative.lean#L143) and [`physical_sum_of_solution`](O4/Sector/Reconstruction.lean#L150) control the sum in the prescribed sector order. The leading empty composition and all return edges remain present. The scalar residue contributes the separate $-2i\nu$ when the energy is recovered.

## 从条件引理到整题 / Discharging the hypotheses

[`reconstruction_of_model`](O4/Hankel/Projection.lean#L180) 是可复用的条件引理。[`Solution.lean`](Solution.lean) 用以下四项实际证明完成实例化。两组精确类型分别见 [Reduction](../work/check/Reduction.txt) 和 [Final](../work/check/Final.txt)。

| Premise | 实例化 | Meaning |
| --- | --- | --- |
| `hg` | [`physicalEdge_upper`](Solution.lean#L53) | Every edge satisfies the analytic and Gevrey criterion for the original basis. |
| `hv` | [`physicalModel_valid`](Solution.lean#L84) | The concrete Fourier data have the required symmetry, normalization, gap and discrete columns. |
| `hm` | [`physicalModel_matches`](Solution.lean#L94) | The independent density supplies the projected boundary vector and its energy. |
| `he` | [`physicalModel_edge`](Solution.lean#L99) | The physical array at the specified coupling equals the corrected resolvent array. |

[详细映射](../work/MAP.md) · [上游来源](../work/UPSTREAM.md) · [项目与复现](README.md)
