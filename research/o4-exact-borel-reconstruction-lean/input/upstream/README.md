# 上游输入

[PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 和 [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) 的原始版本均为 Lean 4.36.0。每个子目录中保留原版本的工具链、Lake 配置和依赖锁。移植项目使用 Atlas 指定的 Lean 4.37.0-rc1。

* [主清单](original.sha256)、[Gamma 选用清单](gamma-selection.sha256)、[半平面清单](halfplane.sha256) 共记录 25 份选用的原始文件。路径相对于各自上游仓库。提交版 [PaperLib](../../output/PaperLib/) 和 [TauCeti](../../output/TauCeti/) 中，22 份原样保留。
* [原始片段清单](fragment.sha256) 的路径相对于本研究单元。三份改写文件 BorelDisc、DirectionalBorel、PaleyWiener 以 `.lean.orig` 后缀保存未修改原件。另外四份 Fourier 源文件用于 [Bethe.Plancherel](../../output/O4/Bethe/Plancherel.lean)。原件均在构建路径以外，不参与 Lean 导入。
* [Gamma 候选清单](gamma.sha256) 记录查重时的可选依赖闭包，只有 [实际选取](gamma-selection.sha256) 的两份进入工程。[上游评估](../../work/UPSTREAM.md) 区分直接复用、最小适配和不可套用的前提。
* [依赖与许可](../../output/license/README.md) 对应正式项目。[构建清单](../../work/check/Build.tsv) 记录在锁定环境通过编译的实际源码散列。
