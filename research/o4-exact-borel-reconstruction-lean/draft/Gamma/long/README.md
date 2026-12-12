# 备选上游路线

这里的两个草稿以 [PaperLib 的 GammaRatio](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SpecialFunctions/GammaRatio.lean#L501) 为前提，未列入正式工程。上游 `Complex.exists_norm_Gamma_add_div_Gamma_add_le` 给任意固定 `0 < δ < π` 与两复平移在 `|arg s| ≤ π − δ` 且 `‖s‖ ≥ R` 的幂界。用 `±z/2` 可使两个幂次相消。[GammaRatioAsymp](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SpecialFunctions/GammaRatioAsymp.lean) 主要给沿整数方向的估计，[GammaQuotient](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SpecialFunctions/GammaQuotient.lean) 处理实轴上的商。

GammaRatio 与 GammaReflection 的 [31 个文件原始 SHA-256](source.sha256) 对应 DeepMind `6fbdced1be1cb1154052f19f5ca64052e32dc819` 和 TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`。两者原锁为 Lean 4.36.0，均为 Apache-2.0。GammaRatio 的全局 log Γ 分支牵涉拓扑、连续对数和特殊函数模块。共享队列的等待时间延长后，主线改用 Mathlib 的 `Complex.GammaSeq_tendsto_Gamma` 与 TauCeti 的 [平移下界](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Complex/SectorBounds.lean#L44)。[GammaReflection](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SpecialFunctions/GammaReflection.lean#L69) 的两条垂线配对公式由主线 `Factor.lean` 直接调用。

未编译到 GammaRatio 本身，不能据此推断它已适配锁定环境或依赖哪些传递公理。已有的兼容性编译没有修改上游源码，遇到的警告主要为已弃用的别名。继续此备选路线时需还原原始闭包并检查实际声明和公理。

在 2026-12-12 03:40:36 UTC 之前，单元队列已按清单顺序编过第 1 到 13 行。其中第 4、5 行与公共清单重合，复用已有产物。第 2 行的 `Complex.exp_nat_mul` 与第 7、8、9 行的 `continuous_subtype_val` 等旧名触发弃用警告。第 13 行 `TauCeti/Algebra/Order/Ring/Abs.lean` 通过后停止拓展此路线，保留第 1、19 行正式使用。其余源由单元维护端转入缓存。复查兼容性时可依清单复原各文件，按原顺序逐个调用单元队列。
