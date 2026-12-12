# 原稿与 Lean

| 原稿位置 | 声明 | 核验范围 |
| --- | --- | --- |
| [Borel identification，Source and convention](../input/manuscript/work/borel-structure.md#source-and-convention) | `kernelCoeff_eq_complex`, `hasSum_complexKernelGerm` | 全部自然数阶，开单位圆盘上的实际幂级数 |
| [Operator argument，O(4) kernel](../input/manuscript/work/analytic-bridge.md#o4-kernel) | `gammaRatio_pole`, `tendsto_gammaRatio_residue` | 每个正整数 ℓ 的极点 2ℓ，原题双阶乘归一化 |
| [Exact reconstruction，Diagonal observable and bulk residue](../input/manuscript/work/exact-reconstruction.md#diagonal-observable-and-bulk-residue) | `hasDerivAt_gammaRatio_one`, `diagonal_bulk` | R(1)=0、R′(1)=−1 与固定体项。本引理允许任意有限正则值，独立 Bethe 对角公式见下文 Physical boundary 和 Uniform inverse |
| [Borel identification，Angular gluing](../input/manuscript/work/borel-structure.md#angular-gluing-and-summability) | `IsBorelBranch.eq_on_ray`, `IsUpperSum.eq_on_physical`, `tendsto_ray_integral` | 唯一性与可积假设下的极限。每个方向只在自己的初始区间上计算 |
| [Borel identification，Gevrey estimate](../input/manuscript/work/borel-structure.md#gevrey-estimate) | `O4.Gevrey.remainder_conv`, `O4.Gevrey.bound_conv` | 复 Banach 空间双线性配对，按三角截断逐项控制，系数界与两因子余项界为前提 |

[首批完整类型与公理](check/Initial.txt)由[独立检查文件](../output/audit/Initial.lean)生成。带参数的中间命题以文件中的 Lean 类型为准。

## Independent object

| 原稿位置 | 实现与核验 | 适用范围 |
| --- | --- | --- |
| [Weighted equation 与 Leading inverse](../input/manuscript/work/borel-structure.md#weighted-equation) | [Carleman 模块表](../draft/Carleman/README.md)，`existsUnique_perturbativeBasis` | 原始实值方程全部 a、m。以实 Laplace 算子平方表示 Carleman，零阶加权逆的范数至多 1 |
| [题面的 Independent exact object](../input/atlas/problem/0062-o4-exact-borel-reconstruction/source/entry.md#well-posedness-and-open-status-check) | [Bethe 来源与证明](../draft/Bethe/Source.md)，`existsUnique_rapidityDensity` | 全 B>0。Plancherel 与低频窗给定量收缩，不调用零频非零假设 |
| [O(4) kernel](../input/manuscript/work/analytic-bridge.md#o4-kernel) | `whGPlus_I_sq`, `whGPlus_mul_whGMinus_inv`, `residueWeight_sq` | 实轴因子、归一化及留数权重。边值恒等式不自动推出半平面支撑 |
| [Conditional analytic sector regrouping](../input/manuscript/work/sector-convergence.md#conditional-analytic-sector-regrouping) | `Sector.sum_of_transfer`, `Sector.sum_of_solution` | 条件引理。以按节点标签延时的平方和估计替代辅助变量的 Cauchy 估计，保留总阶分组、双线性收尾及完整权重 |
| [Gevrey estimate](../input/manuscript/work/borel-structure.md#gevrey-estimate) | `O4.Gevrey.Solves.coeff_bound`, `O4.Gevrey.Solves.remainder_bound` | 在已给形式递推、首项逆、实际逆与输入界下控制各阶。适用于不同的源、靶空间 |

[合并核验](check/Object.txt)给出 17 条声明的精确类型和传递公理，另有[加权半轴证明核验](../draft/Carleman/Audit.txt)。

## Operator

| 原稿位置 | 实现 | 适用范围 |
| --- | --- | --- |
| [Hankel 逆](../input/manuscript/work/analytic-bridge.md) | [Hankel.Compression](../output/O4/Hankel/Compression.lean) 的 `Extends.minus_one` | 若压缩值能解析延到稍长区间且整体范数受控，等号强迫其在新增区间为零。由实解析唯一性排除负单位特征值 |
| [全区间算子](../input/manuscript/work/analytic-bridge.md) | [Sector.Gap](../output/O4/Sector/Gap.lean) 的 `gap_of_compact_difference` | 假设收缩、与正算子的差紧以及核平凡，从 Fredholm 选择定理得到强制性 |
| [离散转移](../input/manuscript/work/sector-convergence.md) | [Sector.Dissipative](../output/O4/Sector/Dissipative.lean) 的 `transfer_pythagoras` 与 `transfer_norm_lt_one` | 对任意正下界的自伴 A 和有界 V，耗散逆存在且离散转移范数严格小于 1 |

## Coefficient

| 原稿位置 | 已独立编译模块 | 结论 |
| --- | --- | --- |
| [BBV (59)](../input/manuscript/work/borel-structure.md#weighted-equation) | [Carleman.Entry](../output/O4/Carleman/Entry.lean) | `basisEntry_succ` 和 `basisEntry_succ_complex` 把三重截断重排为配对卷积，复配对不含共轭。每一项均验证可积 |
| [Gevrey estimate](../input/manuscript/work/borel-structure.md#gevrey-estimate) | [Gamma.Remainder](../output/O4/Gamma/Remainder.lean) | `kernelCoeff_geometric` 对每一自然数给出同一常数乘 2 的相应次幂 |
| [Borel identification](../input/manuscript/work/borel-structure.md#angular-gluing-and-summability) | [Borel.Germ](../output/O4/Borel/Germ.lean) | `HasFactorialBound.germ` 从系数阶乘界得到导数芽和原题的实际 HasSum。整条射线的延拓由下文 Lateral sum 另证 |
| [Exact observable](../input/manuscript/work/exact-reconstruction.md) | [Bethe.Decay](../output/O4/Bethe/Decay.lean) | `kernel_bounds` 证明核非负且 x²K(x) ≤ 1，`integral_kernel` 给总积分 1。用于零频消去 |

## Lateral sum

| 原稿位置 | 声明 | 已证明的量词 |
| --- | --- | --- |
| [Gevrey estimate](../input/manuscript/work/borel-structure.md#gevrey-estimate) | [Carleman.basis_bound 与 basisEntry_bound_succ](../output/O4/Borel/Coefficient.lean) | 对给定核系数几何界，逐阶获得全部标签一致的正次系数阶乘界。该几何界由 `kernelCoeff_geometric` 给出 |
| [Borel identification](../input/manuscript/work/borel-structure.md#angular-gluing-and-summability) | [factorialBound_sector、sector_borel_germ](../output/O4/Borel/Coefficient.lean) | 无条件。原题每个有限扇区的全部有序分拆，原位移系数，开圆盘内真实幂级数求和及逐点复解析 |
| [Angular gluing and summability](../input/manuscript/work/borel-structure.md#angular-gluing-and-summability) | [HasUpperGevrey.isUpperSum、sector_isUpperSum](../output/O4/Borel/Upper.lean) | 条件。每条边须满足该文件第 140 行起的 `HasUpperGevrey`。结论是原始 `IsUpperSum`，包括各角一致实芽、射线切向量、截断积分和整个物理区间的解析延拓 |
| [Operator argument](../input/manuscript/work/analytic-bridge.md) | [O4.Gevrey.Solves.uniform_disc](../output/O4/Borel/Upper.lean) | 条件。在切圆上给定两重逆下界、真实方程及算子和源的 Gevrey 界时，保留形式递推的所有阶 |

[合并核验实录](check/Lateral.txt)列出 25 条声明的精确 Lean 类型和传递公理。局部半径、射线管延拓和物理区间等式是不同结论。

## Reconstruction

[Sector.Reconstruction](../output/O4/Sector/Reconstruction.lean) 把原稿 [Sector convergence](../input/manuscript/work/sector-convergence.md) 与 [Exact reconstruction](../input/manuscript/work/exact-reconstruction.md) 的离散消去接起来。`evalSector_flip` 通过反转全部有序分拆保留总阶。`physical_sum_of_solution` 在每个 B>0 使用题定的权，先证绝对收敛，后识别离散方程解。`reconstruction` 将三项轮廓修正与耗散求逆转成严格的压缩能量等式，真实谱与端点前提见下文 Uniform inverse 和 All residues。

## Angle

[Angle.two_scales](../output/O4/Borel/Angle.lean) 按 [两尺度补证](BRIDGE.md#两个尺度覆盖相切圆盘) 选择角度相关的两个第一象限复数，用两个开凸锥的并覆盖相切圆盘。 `Angle.match_on_overlap` 只需同一短正实段上的匹配。 `HasConeExpansion.upper` 的输入仍要求固定尺度上的全纯 Gevrey 估计和独立的物理区间实解析性，结论可直接接 `HasUpperGevrey.isUpperSum`。

## Projection

[Hankel.Projection](../output/O4/Hankel/Projection.lean) 处理原稿 [Exact reconstruction](../input/manuscript/work/exact-reconstruction.md) 中与独立能量的接合。 `projected_equation`、`projected_energy` 只用投影方程、等距、正交性和首项可逆性。 `Model.edge` 显式定义耗散逆和三个留数修正。 `Model.Valid.series` 从正下界与指数权的坐标条件推出总阶绝对收敛。 `Model.Valid.observed` 将独立的 Bethe 边界测量换成压缩标量。

`reconstruction_of_model` 的结论与原题逐字相同，**定理本身带前提**。在固定 H、K 和数据函数 D、边函数 F 后，需要证明每条边的 `HasUpperGevrey`、每个 B 的 `Valid`、独立密度给出的 `Matches` 及逐条边公式。[Solution](../output/Solution.lean) 逐项证明这些前提。假设清单见[项目说明](../output/README.md#conditional-reduction-of-the-full-statement)。

[归约的完整核查](check/Reduction.txt)含 `#print Hankel.Model.Valid`、`#print Hankel.Model.Matches`、`#print Hankel.Model.edge`，以及 17 个带隐式参数的精确类型和 `#print axioms`。其中 `Bethe.lp_norm_sq_eq_integral` 保留最初进行投影时的 `CompleteSpace` 实例。

## Gamma ratio

[原稿中的 Gamma 商](../input/manuscript/work/borel-structure.md#source-and-convention) 在 [Gamma.Sector](../output/O4/Gamma/Sector.lean) 中通过 Euler 有限积的上下界处理。 `gammaRatio_bound_upper` 给任何固定的闭上角扇区一致界，`complexKernelGerm_remainder_upper` 给每一条截断阶数的误差界 $C2^n|z|^n\exp(2\log(2)|z|)$，同时保留原系数。这里 $C$ 可以依赖角度余量。

[Gamma.Phase](../output/O4/Gamma/Phase.lean) 的 `gammaRatio_quadrant` 与 `norm_gammaRatio_sub_center_le` 证明[直接正界补证](BRIDGE.md#不依赖-b-的正下界)所需的虚轴象限与圆盘结论。它们只给乘子几何性质，仍须把参考乘子的压缩识别为正算子。

[Gamma.HalfPlane](../output/O4/Gamma/HalfPlane.lean) 对应 [Operator argument 的因子分解](../input/manuscript/work/analytic-bridge.md#o4-kernel)。 `whGPlus_I_mul_norm_bound` 给出正向因子的平方根奇性阶，`whReciprocal_diffContOnCl` 证明倒数的半平面解析与闭包连续，`whGPlus_inv_norm_le_upper` 和 `whGMinus_inv_norm_le_lower` 给出界 1。零频的消去见下文 Exterior。

## Rotated equation

[AnalyticLp](../output/O4/Carleman/AnalyticLp.lean) 用两次 Schwarz 引理控制一阶导数和二阶余项。 `analyticAt_lp_of_bound` 只要求每个参数值的代表元等式、几乎处处的标量全纯性和局部共同 $L^p$ 控制。它也适用于 $p=\infty$ 的乘子范数。

[Damping](../output/O4/Carleman/Damping.lean) 处理 [Leading inverse](../input/manuscript/work/borel-structure.md#leading-inverse)。把 $I+ML^2M$ 换序成 $I+LM^2L$，对 $M_z^2=e^{-zx}$ 的实部给出定量下界，取得 `rotated_inverse_bound`。该引理的 L 仍须满足对称性与收缩性，供实际 Laplace 算子实例化。

## Exterior

[Bethe.Exterior](../output/O4/Bethe/Exterior.lean) 处理[原稿外源零频](../input/manuscript/work/exact-reconstruction.md)及[独立 Bethe 量的边界约定](../draft/Bethe/Physical.md)。 `full_equation` 先把独立密度零延拓到全实轴。 `integral_exterior`、`zero_frequency` 和 `bracket_zero` 得到零频精确抵消。 `angular_equation` 保留角频率的 $2\pi$ 换元。 `regularPart_decay` 与 `projector_observable` 为给定衰减和解析前提的投影引理。相关完整类型和公理见 [Growth](check/Growth.txt)。

## Physical boundary

[Physical](../output/O4/Bethe/Physical.lean) 与 [Boundary](../output/O4/Bethe/Boundary.lean) 证明[原稿](../input/manuscript/work/exact-reconstruction.md)中物理源标号为 1 的两种投影。[详细对照](../draft/Bethe/Physical.md)给出频率、符号和归一化。所有声明均从独立 Bethe 量出发，[实录](check/Physical.txt)保留每条的实际前提。

* `tail_decay`、`tail_fractional_moment` 使外源在零频有适用的 Hölder 界。 `regularQ_decay` 结合零频抵消去掉因子的平方根奇性。
* `normalizedDensity_split` 覆盖所有实频率。 `physical_boundary_data` 给出两个右半平面 Hardy 代表和独立归一化 $E=2Y(1)$。
* `physical_cauchy` 适用于整个开右半平面。 `physical_equation` 的未去极点形式限于 $\kappa\ne 1$。 `physical_observable` 在另一投影中直接给出 $(E-1)/2$，含绝对可积性。

## Fourier projection

这一段对应[半轴方程与投影的补证](BRIDGE.md)。[Hardy.Trace](../output/O4/Hardy/Trace.lean) 取 Google DeepMind 的右半平面逆 Paley–Wiener 定理，移植细节与本地唯一性证明见[出处](UPSTREAM.md#逆-paleywiener)。

* [Hankel.Fourier](../output/O4/Hankel/Fourier.lean) 用 $\omega=2\pi\xi$。半轴等距嵌入 `N` 先作零延拓再取 Fourier 变换。 `N_of_hardy` 将右半平面函数的内值、边界迹绑定到同一向量。 `test_ext` 证明全体正指标指数函数分离向量。 `pole_mass`、`pole_eval` 固定源范数平方 $1/2$ 和参数 1 的配对。
* [Hankel.Boundary](../output/O4/Hankel/Boundary.lean) 把延迟相位和上下因子商乘反射得到 `J`，在频率零定义乘子为零。由 `J_selfAdjoint`、`X_selfAdjoint` 和 `X_contracts` 得到自伴压缩及范数至多 1。
* [Hankel.Match](../output/O4/Hankel/Match.lean) 从独立密度证明 `physical_trace` 和 `physical_projected`。此处不需要可逆性。写成逆算子形式的 `energy_compressed` 另有 `IsUnit (1 + X B)` 前提。

[Frequency](check/Frequency.txt) 保留频率算子定义和 15 条定理的 Lean 类型与公理。

## Uniform inverse

[Contour.Rotate](../output/O4/Contour/Rotate.lean)、[Hankel.Probe](../output/O4/Hankel/Probe.lean) 和 [Hankel.Rotate](../output/O4/Hankel/Rotate.lean) 对应[测试配对](BRIDGE.md#由测试函数旋转到虚轴)。 `directed_to_axis` 是无极点闭角域中的二次衰减估计。 `pairing_at_axis` 到 `pairing_on_ray` 适用于每个指数测试和物理源的混合搭配。射线的复切向量和角频率换元因子均保留。

[Carleman.ComplexLaplace](../output/O4/Carleman/ComplexLaplace.lean) 以复 Hilbert–Carleman 界构造通常的复 Laplace 算子，证明它对 Hermitian 内积和不取共轭的双线性配对均对称。 `complexOperator_embed` 和 `complexOperator_apply` 分别证明其规范化平方与实问题的对应和核公式。 `leading_complex_bound` 实例化了旋转首项逆界。

[Hankel.Gap](../output/O4/Hankel/Gap.lean) 对应[独立正下界](BRIDGE.md#不依赖-b-的正下界)。 `X₀_eq` 用不含源极点的测试把参考反射的压缩写成 $D^*D/(2\pi)$。 `X_distance` 给出差在每个向量上的界。由此 `X_gap` 对每个正 B 给出相同的 $1-1/\sqrt2$ 下界。

[Hankel.Energy](../output/O4/Hankel/Energy.lean) 对应[投影与独立能量](BRIDGE.md#投影与独立能量)。 `X_inverse_bound` 和 `X_solvable` 分别给出统一逆界与任意右端的唯一解。 `energy_exact` 对任一题定密度成立， `energy_identity` 把密度存在唯一一并证明。到这一步唯一的前提为 $B>0$。从这一能量到逐扇区 Borel 和另需射线表示、跃变和全阶展开。

[Gap](check/Gap.txt) 保留常数、阻尼 Laplace 算子、正下界、能量表达式与 21 条声明的真实类型和传递公理。

## All orders on a cone

[逐模块记录](../draft/Carleman/README.md)对应原稿 [Borel identification](../input/manuscript/work/borel-structure.md)。形式解与真实方程在此分别构造。

* [Rotation](../output/O4/Carleman/Rotation.lean) 的 `rotatedBasis_solves`、`rotatedBasis_unique` 和 `analyticAt_rotatedReadout` 适用于全部正实部复尺度。[Identification](../output/O4/Carleman/Identification.lean) 先证明正实伸缩保持半轴核以及配对的精确 Jacobian，再用解析唯一性得到 `rotatedReadout_eq_coeff`。这条等式对任意 $a,b,m$ 给出题设第 $m+1$ 阶系数。
* [Profile](../output/O4/Carleman/Profile.lean)、[ProfileLp](../output/O4/Carleman/ProfileLp.lean) 与 [Remainder](../output/O4/Carleman/Remainder.lean) 处理所有核阶、源和输出。 `HasProfile.expansion_bounds` 同时适用于 $L^2$ 及 $L^\infty$，在锥内用共同衰减界估计余项。
* [Actual](../output/O4/Carleman/Actual.lean) 和 [Equation](../output/O4/Carleman/Equation.lean) 给出真实函数与小尺度逆界。 `actualOperator_small` 从一次余项求可逆半径，半径不依赖截断阶数或源标号。
* [Gevrey](../output/O4/Carleman/Gevrey.lean) 的 `actualEntry_on_cone_regular` 给出同一角域上所有条目的全纯性和原系数的一致 Gevrey-1 展开。[Cone](../output/O4/Carleman/Cone.lean) 的 `entry_hasConeExpansion` 要求各旋转解在各自的短正实段与同一函数相等。

[Cone](check/Cone.txt) 包括主要定义和 27 条实际声明。按原题 `basisEntry` 中正次系数的编号，`rotatedReadout` 的 0 阶对应原级数的一次系数。

## Ray and mode

* [Mode](../output/O4/Sector/Mode.lean) 证明全部指数模式的 Gram 公式、留数列的绝对可和性、合成算子逐列作用和极点向量坐标。 `scalarCorrection_eq` 把标量修正写成离散向量的内积。
* [Contour](../output/O4/Sector/Contour.lean) 的 `contourEntry_eq_hankelEntry` 逐一核验物理源和内标号的四种配对。 `kernel_identity`、`source_identity`、`output_identity` 区分核、列和双线性输出行，符号见[补证](BRIDGE.md)。
* [Tilted](../output/O4/Sector/Tilted.lean) 实现倾斜 Laplace 的平方可积性和无共轭配对对称性。[Ray](../output/O4/Sector/Ray.lean) 把这些作用放回每个题定标号的 Cauchy 核。[Scale](../output/O4/Sector/Scale.lean) 在缩放假设下给出同一条目的加权方程公式，不要求指数阻尼本身有有界逆。
* [Real](../output/O4/Hankel/Real.lean) 用两侧的共轭算子实现核的实部，所得算子仍为复线性。[Ray 核验](check/Ray.txt)给出全部所用定义、27 条选择声明的类型与传递公理。

## All residues

[Wedge](../output/O4/Gamma/Wedge.lean) 的 `RayWedge.boundary_eq_sum` 在实轴截断梯形上逐一减去解析分子给出的主部。下射线减去上射线，两个竖边的方向相反。 [Jump](../output/O4/Gamma/Jump.lean) 的 `upperLowerJump` 取奇数竖截线趋于无穷、内截线趋于零的极限，把所有正偶极点和源点 1 的贡献分开。 [Hankel](../output/O4/Gamma/Hankel.lean) 的 `gammaMomentIntegral_jump` 验证加权 Gamma 商的全部条件，适用于 $A>0$ 及 $k=0,1,2$。

[Correction](../output/O4/Gamma/Correction.lean) 分别在 $A=2B+x$ 和 $A=2B$ 识别核、源项和双源标量的三条公式。$k=2$ 在 $z=1$ 有留数 $-e^{-A}$，给能量保留独立的 $-2i\nu$ 体项。$k=0,1$ 在该点没有额外留数。参见[原稿对角项](../input/manuscript/work/exact-reconstruction.md#diagonal-observable-and-bulk-residue)、[逐项核验](check/Jump.txt)。

## Exact equality

[Physical](../output/O4/Sector/Physical.lean) 的 `Represents.entry` 从三项实矩和跃变推得逐条目表示，`fixed_reconstruction` 对按题面次序的总阶级数求和。[Matching](../output/O4/Sector/Matching.lean) 的 `fixedEntry_eq_actual_initial` 对每条尺度给出自己的正实初段。[Representation](../output/O4/Hankel/Representation.lean) 的 `operator_eq`、`forcing_eq`、`direct_eq` 分别给出真实压缩的三项表示，`Hankel.represents` 对任意 $B>0$ 和任意第一象限射线同时成立。

[Solution](../output/Solution.lean) 将上面所有条件实例化，完整类型和传递公理见 [Final](check/Final.txt)。 [双语稿件索引](../output/PROOF.md)给出可直接引用的对应关系。
