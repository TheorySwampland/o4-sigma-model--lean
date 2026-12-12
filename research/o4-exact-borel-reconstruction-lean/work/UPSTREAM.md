# 上游核对

2026-12-12 UTC 查阅 research-discussion 的 `zoo/lean/review/{solved-core,statement,upstream}.md` 及 `zoo/lean/screen/{core,upstream}.md`，对照本机源码索引、上游默认分支、原稿和本题类型。未在核对范围内找到整题外部证明。这不排除异名或未公开工作。

* [BBV v2](https://arxiv.org/html/2501.16435v2) 式 57、59 给系数，式 88 后将物理重构列为假设。此前的 [O(4) 解析复苏](https://arxiv.org/abs/2111.15390) 讨论大阶与近邻奇点。[Ricci 第 9 节](https://arxiv.org/abs/2611.17352) 的可解模型与这里的 Bethe 方程不同。
* [OpenAI](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68) 的格点 O(4) 质量渐近与全正密度 Bethe 能量分属不同问题。未在 [Anthropic](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) 或 [DeepMind](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 题录中找到对应完整解。三仓及 Comparator 的 HEAD 已用 `git ls-remote` 核对。Atlas 上游为 `a722fedb`，screen/core 的逐题比较记 #62 相对原快照未变。
* [WienerHopf.lean 第 462 行](https://github.com/google-deepmind/formal-papers-2021/blob/44d59df0aa601f2129f6a1eab8d44caedfddbccc/arxiv/2106.05326/Papers/arxiv_2106_05326/WienerHopf.lean#L462) 要求每个实频率的两因子均非零，原物理符号在零频消失。第 530、546 行仍需加性分解及子空间条件。已核源码，不能直接套用。
* [Nevanlinna–Sokal](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Asymptotics/GevreyBorel/AnalyticBorelTransform.lean#L1090) 需要相切开圆盘上的全阶一致 Gevrey-1 界和全纯性。结论给出移位系数、整条射线管内的延拓和指数界、小一半圆盘上的定向 Laplace 公式。应使用含切向量的 `laplaceTransformDir`，另证截断积分极限。同角初始区间可变，不同角须给同一实轴函数。
* [Paley–Wiener 逆定理](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean#L861) 候选用于 Hardy 支撑。须核对半平面、傅里叶符号和归一化。原稿旋转后只给出的原点阶界不足以推出平方可积，可另用跨射线核的 Schur 界或全纯缩放。

## Lean 来源

* Mathlib 为题面锁定的 `31ce06ea`。GDM [PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 与 [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) 原工具链均为 4.36.0，采用原依赖锁的固定提交，在本题版本逐模块编译。[许可](../output/license/)和[上游原始配置](../input/upstream/)一并保存。原始 SHA-256 清单按导入拓扑顺序列出选取的上游文件，包含待核文件。实际实测范围以状态和核验记录为准。
* 实轴因子直接使用 [GammaReflection](../output/PaperLib/Analysis/SpecialFunctions/GammaReflection.lean) 的两条纯虚移位 Gamma 乘积恒等式。实半轴估计引用 [RpowLaplace](../output/TauCeti/MeasureTheory/Integral/RpowLaplace.lean)。Fourier 桥的逐项裁取与原始 SHA-256 见 [Bethe 来源](../draft/Bethe/Source.md)。本单元证明具体频率压缩、加权方程、离散总阶收敛与算子余项。
* [StripResidue](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/StripResidue.lean) 的全带位移要求带内总共只有有限个极点。对数变量的无穷长带含所有正偶极点，不能直接调用。以同一 TauCeti 锁递归解析其导入得到 226 个非 Mathlib 文件、56,269 行，未编译该闭包。
