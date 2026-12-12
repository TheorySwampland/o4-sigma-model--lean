# Carleman 证明记录

## 结论

[原题定义](../../input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Definition.lean)中的 `WeightedBasis` 为两重自然数索引的实半轴平方可积函数。外层索引取 BBV 的外部标号 +1 和内部标号 −2ℓ，内层是微扰次数。[Basis.lean](../../output/O4/Carleman/Basis.lean) 给出原命名空间下的定理

```lean
theorem existsUnique_perturbativeBasis : ∃! p : WeightedBasis, IsPerturbativeBasis p
```

这一结论确定了所有阶的加权方程和唯一解，不含 Borel 延拓、全扇区求和与 Bethe 能量等式。见证 `Carleman.basis` 的构造不依赖 Bethe 密度。对任意可测代表，积分算子的作用和原题一样按几乎处处等式表述。

## 原稿对应

| Lean 模块 | 可复用定理 | [原稿](../../input/manuscript/work/borel-structure.md)中的位置 |
| --- | --- | --- |
| [Schur](../../output/O4/Carleman/Schur.lean) | `memLp_transform`, `integral_transform_sq_le` | Leading inverse 所用 Laplace 变换上界 |
| [Laplace](../../output/O4/Carleman/Laplace.lean) | `laplace_symmetric`, `operator_apply`, `norm_operator`, `operator_positive` | Laplace 变换平方除以 π 得规范化 Carleman 核，正性与范数上界 1 |
| [Multiplier](../../output/O4/Carleman/Multiplier.lean) | `multiplication`, `pairing`, `vector_norm_sq`, `vector_bound`, `damp_bound` | Weighted equation 中的乘子、双线性配对及带权矩 |
| [Coefficient](../../output/O4/Carleman/Coefficient.lean) | `coefficient_apply`, `integrable_coefficient`, `source_apply`, `leading_unit`, `inverse_bound` | BBV (57) 的实系数，λ=1 的首项可逆及逆范数上界 1 |
| [Triangular](../../output/O4/Carleman/Triangular.lean) | `solve_eq`, `solve_iff` | 任意首项双射的三角方程递推 |
| [Basis](../../output/O4/Carleman/Basis.lean) | `isBasis_iff_equation`, `isBasis_iff_eq`, `basis_recurrence` | 复原 BBV (57) 每个标号、每个次数的原式 |

所有表中短名均在 `ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman` 下。求逆使用 Mathlib 的 `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`。没有假设实轴收敛或在原点额外有界。

## 复用

* 直接引用 [TauCeti 的 Gamma 混合表示](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Integral/RpowLaplace.lean#L110)中的 `integrable_rpow_mul_exp_neg_mul_smul_prod`。取 α = −1/2 并令 g(x) = f(x)² / w(x)，其中 w(x) = x⁻¹ᐟ²，原引理要求的可积性恰好是 f 的平方可积性。采用本单元随附的 Apache-2.0 版本。
* [TauCeti SchurTest](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Integral/SchurTest.lean) 的行列积分要求不加权的一致上界。半轴 Laplace 核的行积分是 1/x，该假设不成立。[PaperLib HilbertInequality](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Fourier/HilbertInequality.lean) 的加权形式针对离散计数。有限矩阵的 [Meta SchurTest](https://github.com/facebookresearch/atlas-lean/blob/21202fb81c1586be10ebe395b84d929ed3101cd8/MathlibExt/Analysis/FunctionalAnalysis/SchurTest.lean) 同样缺少连续加权积分的条件。
* [PaperLib HilbertSchmidt](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/IntegralEquation/HilbertSchmidt.lean) 要求核平方可积，首项核在原点不满足。选用半轴 Laplace 分解后，两次换序均先证明绝对可积。
* [PaperLib PaleyWiener](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean#L1403) 的 `Complex.integral_Ioi_norm_halfPlaneLaplace_sq_le` 可直接用于复数版。实数版使用更小依赖的 TauCeti 乘积引理。

## 核验

2026-12-12 UTC 03:15:53，实数版六个模块新增 772 行，经共享单线程队列逐模块成功编译。初始核查使用 [Audit.lean](Audit.lean)。正式工具链、锁定依赖、许可见本单元的 [output](../../output/) 与 [input](../../input/README.md)。

03:19:20 UTC 的[独立导入实录](Audit.txt)记录 13 条声明的 `#print axioms`。全阶存在唯一性及其余 12 条均仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

## 后续核验

2026-12-12 UTC 03:40:07，单元抽取的 [PaperLib PaleyWiener](../../output/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean) 由共享单线程队列直接编译成功。上游实频 Laplace 估计与平方可积性均保留，未修改证明。上游有三处 `Real.exp_nat_mul` 的弃用警告。具体来源沿用单元 [input](../../input/README.md) 的锁定记录。

03:45:45 UTC，[Entry](../../output/O4/Carleman/Entry.lean) 新增 138 行，实测无警告通过。`integrable_entry` 处理任意平方可积输入的 (59) 所需矩，`basisEntry_succ` 与 `basisEntry_succ_complex` 分别将原定义的正阶系数写成实、复双线性配对卷积。`outputCoefficient_bound` 保留所有核阶的有限和。该文件连同已核验的六个实模块共 910 行。这里只记录编译，未对本文件另作传递公理核查。

03:51:34 UTC，根据 Owner 降优先指令，协调端撤回 `AnalyticLp` 的待编任务，队列状态为 −15。此后没有新编译。留在本目录的复权模块全部是待核验的证明稿，独立可用的已编译模块保留在 `output/O4/Carleman/` 下。新稿只应按后述依赖顺序逐模块验收后转入输出目录。此次未核验部分不作为已证明结论使用。

## 复权模块

05:07 UTC，原列为草稿的全部 13 个复权模块均已通过单项编译，按依赖顺序列在下表。逐项时间和文件哈希见[编译表](../../work/check/Build.tsv)，其余核验见 [Growth](../../work/check/Growth.txt)、[Gap](../../work/check/Gap.txt) 和 [Cone](../../work/check/Cone.txt)。03:51 UTC 记录中的暂停状态仅为当时的调度情况。

| 顺序 | 文件 | 前置模块或接口 | 关键声明 |
| --- | --- | --- | --- |
| 1 | [AnalyticLp](../../output/O4/Carleman/AnalyticLp.lean) | Mathlib 的 Schwarz 引理、可去奇点与 $L^p$ | `schwarz_remainder`、`analyticAt_lp_of_bound` |
| 2 | [Damping](../../output/O4/Carleman/Damping.lean) | [Entry](../../output/O4/Carleman/Entry.lean) 与 [Dissipative](../../output/O4/Sector/Dissipative.lean) | `swap_inverse`、`damped_inverse_bound`、`rotated_inverse_bound` |
| 3 | [Weight](../../output/O4/Carleman/Weight.lean) | 1、2 | `norm_rotatedDamp`、`norm_rotatedVector`、`analyticAt_complexDamp` |
| 4 | [ComplexLaplace](../../output/O4/Carleman/ComplexLaplace.lean) | 2、[PaleyWiener](../../output/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean) | `complexLaplace_symmetric`、`complexOperator_apply`、`leading_complex_bound` |
| 5 | [Rotation](../../output/O4/Carleman/Rotation.lean) | 3、4、[Basis](../../output/O4/Carleman/Basis.lean)、[Gevrey.Equation](../../output/O4/Gevrey/Equation.lean)、[Gamma.Germ](../../output/O4/Gamma/Germ.lean) | `rotatedBasis_solves`、`analyticAt_rotatedReadout` |
| 6 | [Identification](../../output/O4/Carleman/Identification.lean) | 4、5 | `dilation_operator`、`pairing_dilation`、`rotatedReadout_eq_coeff` |
| 7 | [Profile](../../output/O4/Carleman/Profile.lean) | Entry、[Gamma.Sector](../../output/O4/Gamma/Sector.lean)及其 [TauCeti 前置](../../output/TauCeti/Analysis/Complex/SectorBounds.lean) | `kernel_profile`、`source_profile`、`output_profile` |
| 8 | [ProfileLp](../../output/O4/Carleman/ProfileLp.lean) | 3、7 | `Admissible`、`HasProfile.analyticAt_lp` |
| 9 | [Actual](../../output/O4/Carleman/Actual.lean) | 6、8 | `actualWeight_apply`、`analyticAt_actualEntry`、`actualEntry_eqOn` |
| 10 | [Remainder](../../output/O4/Carleman/Remainder.lean) | 8、[Gevrey.Bound](../../output/O4/Gevrey/Bound.lean) | `upperCone_window`、`HasProfile.expansion_bounds` |
| 11 | [Equation](../../output/O4/Carleman/Equation.lean) | 9、10、[Borel.Upper](../../output/O4/Borel/Upper.lean) 的 `O4.Gevrey.Estimate` 和 `Solves.uniform` | `actualOperator_estimate`、`stable_inverse`、`actualOperator_small` |
| 12 | [Gevrey](../../output/O4/Carleman/Gevrey.lean) | 11 | `actualEntry_on_cone_regular`、`actualEntry_on_cone` |
| 13 | [Cone](../../output/O4/Carleman/Cone.lean) | 12、[Borel.Angle](../../output/O4/Borel/Angle.lean) | `entry_hasConeExpansion` |

第 7 步引用的 `O4.Gamma.Sector` 已通过单模块验收。第 11、13 步使用的 `O4.Borel.Upper` 与 `O4.Borel.Angle` 已分别通过单模块验收。第 1 步也用于 [Sector.Physical](../../output/O4/Sector/Physical.lean) 的复参数 $L^\infty$ 权重。第 4、9 步分别供 [Sector.Scale](../../output/O4/Sector/Scale.lean) 与 [Sector.Matching](../../output/O4/Sector/Matching.lean) 使用。此顺序不要求 Carleman 先导入任何 Sector 的实际射线方程。

## 数学接口和原稿映射

以下推导记录[原稿的加权方程、首项求逆、Gevrey 估计与角域拼接](../../input/manuscript/work/borel-structure.md)如何衔接。符号 $z$ 表示伸缩，$u$ 表示耦合，$\rho=uz$。半轴测度为 $\mu$，$H_C=L^2(\mu;\mathbb C)$。配对写成 $[f,g]=\int fg\,d\mu$，不取共轭。只有自伴随与强制性估计使用 Hermitian 内积。

1. **半轴算子。** 令 $L$ 为 Laplace 变换除以 $\sqrt\pi$，$C=L^2$，$M_z(x)=e^{-zx/2}$。上游的平方积分不等式给出 $\|L\|\le 1$。复数配对的 Fubini 换序由实数版 `integrable_pair` 作用于绝对值保证。用实指数测试向量得 $C$ 的核 $1/(\pi(x+y))$。
2. **首项。** 设 $\Re z\ge\varepsilon>0$、$|\Im z|\le K$。在 $x\le(K+1)^{-1}$ 时余弦非负，余下半轴用模长，故 $\Re M_z^2\ge-q$，其中 $q=e^{-\varepsilon/(K+1)}<1$。于是 $I+LM_z^2L$ 的实部下界为 $(1-q)I$。交换 $X=M_zL$、$Y=LM_z$，由 $(I+XY)^{-1}=I-X(I+YX)^{-1}Y$ 得 $\|(I+M_zCM_z)^{-1}\|\le 1+(1-q)^{-1}$。该论证不需要在原点主张首项核平方可积。
3. **固定每一阶。** 取 $D_r f(x)=f(rx)$，$r>0$。$D_r$ 与 $C$ 对易，且 $r[D_r f,D_r g]=[f,g]$。源项、逐阶算子与三角解在 $z\mapsto rz$ 下均按此伸缩变换。输出外部的 Jacobian $z$ 正好消去 $r^{-1}$。对 $z$ 用解析唯一性，转角后的第 $m$ 个配对卷积乘 $z$ 即原 `basisEntry` 的第 $m+1$ 个系数。零阶常数单独保留。这样无需从原点处临界的 $O(x^{-1/2})$ 推出平方可积。
4. **参数解析性。** 在局部球上以同一 $L^p$ 函数 $g(x)$ 控制代表的范数。两次 Schwarz 引理应用于函数及其差商，得到导数上界 $2g(x)/r$ 和余项上界 $4|h|^2g(x)/r^2$。差商的可测极限给出导数代表。该方案包括 $p=\infty$，并允许每个固定参数的代表等式各有不同的零测例外集。
5. **实际数据。** 三个标量函数分别是 $a(t)=4^tR(t)$、$(\alpha-t)^{-1}$ 和 $a(t)/(\pi(\beta-t))$。输入与输出使用 $L^2$，核权重使用 $L^\infty$。`Admissible` 要求 $\Re z>0$、$\Im \rho>0$、$2\log 2\,|\rho|<\Re z/2$。$\mathrm{actualOperator}=I+M_zCW$，其中 $W$ 乘以 $M_z(x)a(\rho x)$。`actualEntry` 保留 $1/(\alpha+\beta)$，正阶项为 $\rho$ 乘输出与实际解的双线性配对。
6. **小耦合域。** $0<\eta<\Im z$ 时，$\eta|u|<\Im(uz)$ 给出 $\sin(\arg(uz))>\eta/|z|$。由正弦的两侧上界得到角裕量 $\delta=\eta/|z|$。取 $|u|<\Re z/(8\log 2\,|z|)$ 可保留权重 $e^{-\Re z\,x/4}$。三种 Taylor 余项同受 $A(2|z|)^n|u|^n x^n e^{-\Re z\,x/4}$ 控制，进而得到 $L^2$、$L^\infty$ 两种范数下的 $AB^n n! |u|^n$ 型界。取 $n=1$ 再缩小半径保证逆算子有界，三角方程的余项估计与双线性配对使所有阶均受控。
7. **拼接。** `actualEntry_on_cone_regular` 先给所有标号共用的半径，再给 `actualEntry` 的可微性和原 `formalCoeff` 的 `HasUniformGevrey1On`。第 13 步仅假设每条第一象限射线在某个正实初段上等于同一独立的实参数函数，取两个半径的最小值后给 `HasConeExpansion`。[Borel.Angle](../../output/O4/Borel/Angle.lean) 的 `HasConeExpansion.upper` 还需要该函数在完整物理区间解析。这里只将伸缩应用到初段，没有将小耦合条件扩展到整个正快度轴。

## 复用位置与后续验收

* 工具链为 [Lean 4.37.0-rc1](../../output/lean-toolchain)，[mathlib 锁](../../output/lake-manifest.json) 为 `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。[PaperLib](../../input/upstream/PaperLib/lean-toolchain) 与 [TauCeti](../../input/upstream/TauCeti/lean-toolchain) 的上游工具链另行保留，许可位于 [output/license](../../output/license/)。
* [PaleyWiener 节选](../../output/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean) 第 378、383 行分别给出 `Complex.integrableOn_norm_halfPlaneLaplace_sq_Ioi` 和 `Complex.integral_Ioi_norm_halfPlaneLaplace_sq_le`。第 4 步直接调用这两条有明确 `MemLp` 前提的定理。该节选不声称包含 Hardy 边界等距或逆变换的全部结果。
* 第 1 步用 [Mathlib Schwarz](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/Schwarz.lean) 的 `Complex.norm_dslope_le_div_of_mapsTo_ball` 与 [可去奇点定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/RemovableSingularity.lean) 的 `Complex.differentiableOn_dslope`。已有积分下求导不能直接给出 $L^\infty$ 范数下的可微性。第 7 步的有理源项分母下界使用 TauCeti 的扇区平移估计，经 `O4.Gamma.Sector` 模块内的 `sector_translate` 接入。输出系数通过 Mathlib 的 `hasSum_sum_range_mul_of_summable_norm` 合并两级数。
* 第 12 步直接使用 [PaperLib BorelDisc](../../output/PaperLib/Analysis/Asymptotics/GevreyBorel/BorelDisc.lean) 中的 `Asymptotics.HasUniformGevrey1On` 及其 `const`、`add`、`smul`、`id_smul_of_norm_le`。这里保留原定义的 $n!$ 阶余项及每个 $n$，不从单个角度推断统一半径。
* [Sector.Matching](../../output/O4/Sector/Matching.lean) 中 `fixedEntry_eq_actual_initial` 的结论为每个 $z$ 给出正实初段上的完整条目函数相等。给定标号 $a,b$，对该函数等式应用两次 `congrFun` 即可取得下述条件引理的前提。该射线表示另需真实 Hankel 数据。全区间正下界和独立能量已由 [Hankel.Energy](../../output/O4/Hankel/Energy.lean) 证明。

下式为[已验收接口](../../output/O4/Carleman/Cone.lean)的条件声明。

```lean
theorem entry_hasConeExpansion {a b : ℕ} {s : ℝ → ℂ}
    (h : ∀ z : ℂ, 0 < z.re → 0 < z.im →
      ∃ ε > (0 : ℝ), ∀ v ∈ Ioo (0 : ℝ) ε,
        s v = actualEntry z ((v : ℂ)*z) a b) :
    HasConeExpansion (basisEntry basis a b) s
```

[Lateral](../../work/check/Lateral.txt) 已核验 `Carleman.basisEntry_succ_complex`。[Cone](../../work/check/Cone.txt) 已核验 `Carleman.rotatedReadout_eq_coeff`、`Carleman.actualEntry_on_cone` 和 `Carleman.entry_hasConeExpansion` 的实际类型和 `#print axioms`。本目录 [Quadrant](Quadrant.md) 是独立的谱间隙备选推导，未用在上述证明链中。
