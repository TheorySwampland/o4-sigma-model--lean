# Gamma 商与轮廓跃变的续接说明

## 当前核验

05:16 UTC，主路径的 13 个 Gamma 模块均已通过 Lean。早期清单之后的验证结果见 [Growth](../../work/check/Growth.txt) 和 [Jump](../../work/check/Jump.txt)。[Audit.lean](Audit.lean) 保留原核验计划。实际执行了输出项目下分开的检查文件。整题核验见 [Final](../../work/check/Final.txt)。

## 早期记录

截至 2026-12-12 03:57 UTC，以下六个正式模块共 700 行，已分别在单元锁定的 Lean 4.37.0-rc1 环境通过编译。时间取自本单元的队列记录，含共享锁等待，不能推算账号使用量。所有结论以原始 Definition 为入口。完整 `exact_borel_reconstruction` 的核验仍需独立完成。

| 模块 | 队列通过时间 UTC | 已取得的结论 | 公理记录 |
| --- | --- | --- | --- |
| [Germ](../../output/O4/Gamma/Germ.lean) | 03:03:09 | 对任意阶将原题的实导数与复 Taylor 系数对应，并证明单位圆内级数收敛 | [Initial](../../work/check/Initial.txt#L49) |
| [Diagonal](../../output/O4/Gamma/Diagonal.lean) | 03:04:50 | 延拓 R(z)/(1−z)，取得 R′(1)=−1 及源项的体修正 −2iν | [Initial](../../work/check/Initial.txt#L79) |
| [Pole](../../output/O4/Gamma/Pole.lean) | 03:06:58 | 正偶极点解析分子与穿孔极限均给原题的 `residue` | [Initial](../../work/check/Initial.txt#L62) |
| [Weight](../../output/O4/Gamma/Weight.lean) | 03:10:15 | 正偶留数模长不超过 1，离散单边权平方为对应留数乘指数因子 | [Object](../../work/check/Object.txt#L68) |
| [Factor](../../output/O4/Gamma/Factor.lean) | 03:11:20 | G₊(i)²=π/2，非零实频的配对与相位，逆乘积在零频确切为零 | [Object](../../work/check/Object.txt#L46) |
| [Remainder](../../output/O4/Gamma/Remainder.lean) | 03:46:34 | `kernelCoeff_geometric` 给出全部阶的同一几何界 | 见 [Lateral](../../work/check/Lateral.txt) |

表中已记录的代表性声明只列出 `propext`、`Classical.choice` 和 `Quot.sound`。这些检查不涵盖下列草稿。[Audit.lean](Audit.lean) 是计划用的类型和传递公理核查文件，尚未运行。

## 恢复顺序

主端在同一依赖缓存和共享低优先队列下逐项核验。表中各项指向核验后的源码。

| 顺序 | 模块 | 先决模块 | 内容及验收点 |
| --- | --- | --- | --- |
| 独立 | [O4.Gamma.Phase](../../output/O4/Gamma/Phase.lean) | Factor | `whH_sq_quadrant`、`gammaRatio_quadrant`、`norm_gammaRatio_sub_center_le`。首项请求在旧队列撤回。04:34:55 UTC 主端单模块复核通过，保留第 60 行的 tactic 风格提示 |
| 1 | TauCeti.Analysis.Complex.SectorBounds | Mathlib.Analysis.SpecialFunctions.Complex.Arg | [原始 SHA-256 第 19 行](long/source.sha256#L19)，04:35:48 UTC 已原样通过，SHA-256 与原始文件相同 |
| 2 | [O4.Gamma.Sector](../../output/O4/Gamma/Sector.lean) | SectorBounds、Factor、Remainder | Euler 乘积比，闭角扇区界，任意阶的全扇区 Taylor 余项。04:37:56 UTC 通过 |
| 3 | [O4.Gamma.HalfPlane](../../output/O4/Gamma/HalfPlane.lean) | Sector | 右半平面除零点的解析与非零性，零点附近的平方根阶，以及闭半平面倒数模长不超过 1 |
| 4 | [O4.Gamma.Wedge](../../output/O4/Gamma/Wedge.lean) | Diagonal、Pole | 解析分子、有限主部消去、梯形边界的对数分支与方向。此支可在第 1 步前独立开始 |
| 5 | [O4.Gamma.Jump](../../output/O4/Gamma/Jump.lean) | Wedge、Factor | 两条分离射线的无穷跃变，近端与远端封口的充分条件，以及奇数竖线估计 |
| 6 | [O4.Gamma.Hankel](../../output/O4/Gamma/Hankel.lean) | Jump、Sector、Weight | 验证 A>0、0≤k≤2 的全部射线积分和留数级数条件，给出归一化后的三种共轭差 |
| 7 | [O4.Gamma.Correction](../../output/O4/Gamma/Correction.lean) | Hankel、[O4.Sector.Mode](../../output/O4/Sector/Mode.lean) | 对接 `dampingKernel`、`sourceCorrection`、`scalarCorrection`。Mode 还需要 Reconstruction 与 Carleman.Schur |
| 8 | [Audit.lean](Audit.lean) | Phase、HalfPlane、Correction | 查类型和公理，保留真实输出。如果部分模块仍未验收，可以先检查相应已过的子集 |

Phase 160 行、Sector 391 行、HalfPlane 177 行由主端实编后移入正式项目，最后一项于 04:39:34 UTC 通过。各文件的 `public import` 保留原模块布局，后续转移以 [STATE](../../work/STATE.md) 和 [实际核验表](../../work/check/Build.tsv) 为准。仍在草稿区的源码不计入已通过行数。

## 证明与原稿的对应

[原稿的 Gamma 商及 Hankel 表示](../../input/manuscript/work/analytic-bridge.md)采用 H(z)=√2 Γ(1+z/2)/Γ((1+z)/2)，R(z)=H(−z)/H(z)。Factor 直接调用 [PaperLib 的反射配对](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SpecialFunctions/GammaReflection.lean)，保留零频逆乘积为零，未假设 Wiener–Hopf 因子在每个实频都非零。Germ 与 Remainder 使用的权为 exp(2 log(2) z)，与[原题](../../input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Definition.lean)相同。

Phase 的论证只用 Euler 有限积。设 s=z/2，w=s+n，P 为前 n 个因子 ((s+j+1/2)/(s+j+1))² 的积。新积 Q 满足 Q(w+1)=Pw+P/(4(w+1))。若 z 在第一象限，归纳保持 Re P、Im P、Re(Pw) 均非负。取极限可得 H(z)² 在同一闭象限，故 R(it) 取值于第四象限的单位圆弧。这个圆弧被以 (1−i)/2 为圆心、1/√2 为半径的圆盘覆盖。

Sector 的论证将 s=(1+z)/2 代入 D(s)=Γ(s)Γ(s+1)/Γ(s+1/2)²。每个 Euler 因子与其倒数都能由 1+C/(j+1)² 控制。配合 H(z)²=(1+z)/D(s)，对 z 和 −z 使用同一角度余量，即可控制整个闭上角扇区的 R。此处直接复用 [TauCeti 的平移下界](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Complex/SectorBounds.lean#L44)。[另一路线](long/README.md)记录了未完成适配的 GammaRatio 依赖和停用原因。两份正式上游源的许可均为 Apache-2.0。

Wedge 与 Jump 的目标轮廓有两个截断参数。近端实部趋于 0，远端实部依次取 3、5、7 等，始终避开正偶极点。用切于原点的圆盘包住每条有限轮廓，在盘内消去有限个主部并用 Mathlib 的 `DifferentiableOn.isExactOn_ball`。正方向给出下射线积分减上射线积分等于 2πi 乘留数和。[PaperLib 的 StripResidue](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/StripResidue.lean)处理带域与有限极点，缺少本题的无限正偶序列和锥形截断，故此处采用局部主部消去。

[对角 observable 和体项](../../input/manuscript/work/exact-reconstruction.md)需要两个源分母。Hankel 中权为 exp(−Az)R(z)/(1−z)^k。k=0、1 在 z=1 处的留数均为 0，k=2 的留数为 −exp(−A)。正偶极点处的权为 exp(−2A(j+1))/(1−2(j+1))^k。A=2B+x 时，对应的正偶留数和分别为 `dampingKernel B x` 与 `sourceCorrection B x`。A=2B 且 k=2 时，全留数和为 `scalarCorrection B − nu B`。这给出带符号的源修正。与独立 Bethe 对象的等式见 [Hankel.Energy](../../output/O4/Hankel/Energy.lean) 和 [Solution](../../output/Solution.lean)。
