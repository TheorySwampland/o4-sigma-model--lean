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
