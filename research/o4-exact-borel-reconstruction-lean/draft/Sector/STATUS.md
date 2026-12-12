# Sector status

05:18 UTC 增补。Mode、Contour、Tilted、Ray、Scale、Physical、Matching 均在锁定版本编译通过，见 [Ray](../../work/check/Ray.txt) 和 [Final](../../work/check/Final.txt)。Compact 是主路径外的未验备选。以下较早记录保留当时的草稿范围。更新进度以[全图状态](../../work/STATE.md)为准。

记录时间为 2026-12-12 04:00 UTC，04:17 UTC 更新。以下各项均属于 Atlas 0062 的条件结果。题面采用 [原始定义](../../output/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Definition.lean)，工具链为 Lean 4.37.0-rc1、Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8。上游复核范围见 [UPSTREAM](../../work/UPSTREAM.md)。本支未改动原稿、题面、Lake 锁、公共编译队列或远程配置。

## Verification

| 范围 | 最近成功时间 UTC | 实测结论 |
| --- | --- | --- |
| `Path`、`Recurrence`、`Bound`、`Energy`、`Readout`、`Uniqueness`、`Series`、`Decay` | 02:59:22 到 03:13:08 | 八模块串行逐项通过。见 [Object](../../work/check/Object.txt) 第 80–133 行，`sum_of_transfer`、`sum_of_solution` 的最终类型及传递公理为 `propext`、`Classical.choice`、`Quot.sound` |
| `Dissipative`、`Gap` | 03:20:48、03:41:21 | 两模块串行逐项通过。相关定理的传递公理见 [Lateral](../../work/check/Lateral.txt) |
| `Reconstruction` | 04:17:42 | 03:47:07 首次检查退出 1，见 [原始诊断](Reconstruction-first.txt)。已改用 `lp.evalCLM` 交换有限和、第二次展开递归定义及 `Complex.conj_ofReal`。修订后与 `Mode` 组合的请求在排队中退出 143，其后主端按降优先要求单独复验，已通过 |
| [Source](Source/) | 尚待验收 | 八份草稿，其中 `Compact` 独立备选。后续编译及 [Audit](Audit.lean) 仅在恢复增量核验时执行 |

十一个通过模块共 1,510 行 Lean，其中 `Reconstruction` 434 行。另有八份草稿 2,025 行。行数含注释和导入，草稿含裁取移植，未计入备份、审核脚本或生成物。日志时间包括队列等待，未折算成账号用量。Owner 调低优先级后本支没有新增编译请求。实际验收由主端协调，未运行整题 Comparator。

## Manuscript mapping

| 原稿小节 | Lean | 精确用途 |
| --- | --- | --- |
| `sector-convergence.md` 第 202 行起 | `Sector.sum_composition`、`Sector.sum_of_transfer` | 逐个有序 composition 分解为第一个正节点及余串。总阶为 n 时节点 j+1 只会引用 n−(j+1) 阶，保留正负符号和入、出端的顺序 |
| 同节的收敛与换序 | `TransferBound.exists_margin`、`IsResponse.mass_le`、`IsResponse.summable_norm`、`IsSolution.unique` | 在半径 1 处要求严格收缩，在稍大半径要求有限界。插值得到仍收缩的半径，控制带权平方和，进而控制总阶和节点的联合绝对和。结论允许代入任意独立平方可和解 |
| `analytic-bridge.md` 第 93、146 行起 | `gap_of_compact_difference`、`dissipative_inverse`、`transfer_pythagoras`、`transfer_norm_lt_one` | 给出 Fredholm 充分条件及由自伴正隙推出严格离散收缩的 Hilbert 空间证明。严格收缩的证明独立于具体压缩的紧性 |
| `exact-reconstruction.md` 第 64、125、177 行起 | `Reconstruction` 中的 `evalSector_flip`、`eliminate`、`reconstruction` | 反转 composition 对齐矩阵方向，消去离散未知量。结论使用给定的实部算子、强迫向量和直接项。此行及后续表项处于草稿阶段 |
| `analytic-bridge.md` 第 47、195、226 行起及 `exact-reconstruction.md` 第 9 行起 | `Mode`、`Contour`、`Tilted`、`Ray`、`Physical` | 以加权指数向量实现三个修正。上侧射线 Laplace 变换给出双线性对称与核分解。由 Gamma 三个矩的跳跃公式得到全部标签的公共 Hankel 表达式，保留独立的体项 |
| `borel-structure.md` 第 35、138 行起 | `Sector.Scaled.entry`、 `fixedEntry_eq_actual_initial` | 在每个正实部正虚部方向分别选择足够短的正区间，代入题定耦合，匹配 Carleman 的实际方程。Gevrey 界及 Borel 分支在其他模块中处理 |

## Mathematical scope

The verified discrete criterion applies to arbitrary arrays and keeps the prescribed total sector order. A geometric margin for the square roots of the residue weights and a uniform entry bound imply the auxiliary weighted estimates. The norm calculation for the signed interaction uses the identity
\[
\|y\|^2=\|y+iTy\|^2+\|Ty\|^2,\qquad T=V^*(A-iVV^*)^{-1}V .
\]
The gap, three real-part moments and energy identity are proved in the [Hankel modules](../../output/O4/Hankel/). [Solution](../../output/Solution.lean) supplies the all-order estimates and the directional continuation argument. See the [sector interface](Source/README.md) for the exact junctions.
