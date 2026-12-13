# 上游核对

2026-12-12 UTC 查阅 research-task 的 `task/research-swarm/lean/review/{solved-core,statement,upstream}.md` 及 `task/research-swarm/lean/screen/{core,upstream}.md`，对照本机源码索引、上游默认分支、原稿和本题类型。未在核对范围内找到整题外部证明。这不排除异名或未公开工作。

* [BBV v2](https://arxiv.org/html/2501.16435v2) 式 57、59 给系数，式 88 后将物理重构列为假设。此前的 [O(4) 解析复苏](https://arxiv.org/abs/2111.15390) 讨论大阶与近邻奇点。[Ricci 第 9 节](https://arxiv.org/abs/2611.17352) 的可解模型与这里的 Bethe 方程不同。
* [OpenAI](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68) 的格点 O(4) 质量渐近与全正密度 Bethe 能量分属不同问题。未在 [Anthropic](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 或 [DeepMind](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 题录中找到对应完整解。三仓及 Comparator 的 HEAD 已用 `git ls-remote` 核对。Atlas 上游为 `a722fedb`，screen/core 的逐题比较记 #62 相对原快照未变。
* [WienerHopf.lean 第 462 行](https://github.com/google-deepmind/formal-papers-2021/blob/44d59df0aa601f2129f6a1eab8d44caedfddbccc/arxiv/2106.05326/Papers/arxiv_2106_05326/WienerHopf.lean#L462) 要求每个实频率的两因子均非零，原物理符号在零频消失。第 530、546 行仍需加性分解及子空间条件。已核源码，不能直接套用。
* [Nevanlinna–Sokal](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Asymptotics/GevreyBorel/AnalyticBorelTransform.lean#L1090) 需要相切开圆盘上的全阶一致 Gevrey-1 界和全纯性。结论给出移位系数、整条射线管内的延拓和指数界、小一半圆盘上的定向 Laplace 公式。应使用含切向量的 `laplaceTransformDir`，另证截断积分极限。同角初始区间可变，不同角须给同一实轴函数。
* [Paley–Wiener 逆定理](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean#L861) 候选用于 Hardy 支撑。须核对半平面、傅里叶符号和归一化。原稿旋转后只给出的原点阶界不足以推出平方可积，可另用跨射线核的 Schur 界或全纯缩放。

## Lean 来源

* Mathlib 为题面锁定的 `31ce06ea`。GDM [PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 与 [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) 原工具链均为 4.36.0，采用原依赖锁的固定提交，在本题版本逐模块编译。[许可](../output/license/)和[上游原始配置](../input/upstream/)一并保存。原始 SHA-256 清单按导入拓扑顺序列出选取的上游文件，包含待核文件。实际实测范围以状态和核验记录为准。
* 实轴因子直接使用 [GammaReflection](../output/PaperLib/Analysis/SpecialFunctions/GammaReflection.lean) 的两条纯虚移位 Gamma 乘积恒等式。实半轴估计引用 [RpowLaplace](../output/TauCeti/MeasureTheory/Integral/RpowLaplace.lean)。Fourier 桥的逐项裁取与原始 SHA-256 见 [Bethe 来源](../draft/Bethe/Source.md)。本单元证明具体频率压缩、加权方程、离散总阶收敛与算子余项。
* [StripResidue](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/StripResidue.lean) 的全带位移要求带内总共只有有限个极点。对数变量的无穷长带含所有正偶极点，不能直接调用。以同一 TauCeti 锁递归解析其导入得到 226 个非 Mathlib 文件、56,269 行，未编译该闭包。

## 实际选取

[主清单](../input/upstream/original.sha256) 22 项均已在锁定版本生成 olean。除以下两项外与原始 SHA-256 一致。

* [DirectionalBorel](../output/PaperLib/Analysis/Asymptotics/GevreyBorel/DirectionalBorel.lean) 保留原文件定向积分部分第 152 至 396 行及必要的上下文。移除没有调用的幂级数代数依赖。
* [BorelDisc](../output/PaperLib/Analysis/Asymptotics/GevreyBorel/BorelDisc.lean) 两处为新版 `ContinuousLinearMap.smulRightL` 显式给出额外的标量参数。[AnalyticBorelTransform](../output/PaperLib/Analysis/Asymptotics/GevreyBorel/AnalyticBorelTransform.lean) 原文未变。
* [PaleyWiener](../output/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean) 单独摘取实半轴到右半平面的 Laplace 积分、微分和 Hilbert–Carleman 平方界。原文及分段行号由[校验值](../input/upstream/halfplane.sha256)和[提取脚本](../draft/halfplane.py)固定。该文件未包括逆 Paley–Wiener，不能把支撑结论归给这段代码。
* [Gamma 候选清单](../input/upstream/gamma.sha256) 反映候选导入闭包。[缩减清单](../input/upstream/gamma-selection.sha256)只选用 GammaReflection 及 SectorBounds。其余 GammaRatio 导入不构成项目依赖。实轴相位可用 Euler 有限乘积的代数递推另证。

在研究单元目录运行 `uv run --no-project draft/upstream.py` 可从原提交提取主清单，附加 `gamma` 提取缩减清单。运行 `uv run --no-project draft/halfplane.py` 提取半平面片段。上述脚本供出处复核，正常恢复直接使用项目内源码。

## 声明复核

04:24 UTC 本机 Comparator 的 HEAD 进到 `41b69a05b610ec9399c26c761bac8edb16fb6721`。相对 `72201c4` 仅更新其它题目的验收状态及汇总文件。用 `git show` 与 `cmp` 分别核对了两个提交的 #62 Definition 和 Challenge，均与输入归档逐字节相同。输出项目的 Definition 与锁定原件一致。工具链、依赖锁和 #62 题目目录没有变化，验收版本仍固定为 Owner 指定的 `72201c4`。

## 逆 Paley–Wiener

[Hardy.Trace](../output/O4/Hardy/Trace.lean) 在上述基础上补齐 [GDM 原文件](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean#L861) 中右半平面 Hardy 表示的逆方向，04:52 UTC 在题定工具链编译通过。原件的 SHA-256 仍为[同一项](../input/upstream/halfplane.sha256)。[提取程序](../draft/Hardy/port.py)记录具体选段和改名。该部分使用 Apache-2.0 许可。

直接移植了垂直线的 $L^2$ 恒等式、虚轴 Fourier 迹、逆变换在负半轴几乎处处为零的论证和 `paleyWiener_converse`。该定理要求 `IsInHalfPlaneHardy`，结论同时给出同一代表的内点值、范数、边界几乎处处等式和唯一性。原文对正实 Laplace 值的唯一性论证换成[本地证明](../draft/Hardy/Uniqueness.lean)。先用解析唯一性把正实零值推广到整右半平面，取实部为 1 的截面，由 [Bethe.Plancherel](../output/O4/Bethe/Plancherel.lean) 和 Fourier 等距同构得到零延拓后乘 $e^{-t}$ 的函数为零，再去掉正权。这样可直接复用已编译的 Fourier 桥，无须额外的矩问题库。

05:15 UTC 再次核对本机 Comparator 最新提交 `7ef5dba19eafb45ca622c236980032d7e76ab6a7`。#62 的题目目录、Lean 声明目录、工具链与依赖锁相对 `72201c4` 均无变化。Challenge Git blob 为 `90e7410ea1f7e270d48cdaa3b45ebd745bfe20f9`，Definition 为 `176ff571513a2f1662bc79244f0937285e0d57b1`。验证仍针对指定提交。

## 交付核对

分别核对归档题面依赖锁、交付项目依赖锁和 9 个实际共享缓存的 Git HEAD，结果一致。[固定版本与许可表](check/Dependency.tsv)另记 Lean、PaperLib 和 TauCeti 版本。两份真实导出的头信息一致，见[工具链记录](check/Toolchain.json)。[原件索引](../input/upstream/README.md)可复核所有改写或裁取片段。核对 25 项原始 SHA-256 后，交付版有 22 份逐字节一致，另外三份为上述 BorelDisc、DirectionalBorel 和 PaleyWiener。
