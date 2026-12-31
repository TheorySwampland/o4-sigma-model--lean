# Lean 形式化

**整题已完成，Comparator 判定为 `accepted`。** [主定理](output/Solution.lean#L112) · [最终类型和传递公理](work/check/Final.txt) · [原始判定](work/check/Comparator.json) · [导出散列](work/check/Export.json)

[复现说明](output/README.md) · [双语证明索引](output/PROOF.md) · [原稿映射](work/MAP.md) · [证明补充](work/BRIDGE.md) · [查重与移植](work/UPSTREAM.md) · [状态](work/STATE.md)

按协调端指令使用固定版本的独立导出和 Lean 默认内核对照。macOS 上未启用沙箱，未运行整套重放。分批增量验收记录见[编译表](work/check/Build.tsv)。

## 任务

### 形式化目标

证明 Atlas #62 的 [完整声明](input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Challenge.lean) `ResearchAtlas.Atlas0062O4ExactBorelReconstruction.exact_borel_reconstruction`，以 [research-atlas-comparator@72201c4](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction) 的[定义](input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Definition.lean)与[题面](input/atlas/problem/0062-o4-exact-borel-reconstruction/source/entry.md)为准。

完整保留 BBV 逐阶加权方程、按有序分拆定义的各扇区、所有充分小正角的同一上侧和及全物理区间的解析延拓。对每个正实数 B 证明逐扇区绝对收敛及包含独立体项的复等式。Bethe 密度由独立的有限区间方程确定。禁止导入含占位证明的 Challenge、添加公理或修改原题。条件结果和整题分开。

### 已有材料

[输入](input/README.md)含[原稿](input/manuscript/output/result.md)和四份推导。接续时完整阅读本入口和[状态](work/STATE.md)。[上游核对](work/UPSTREAM.md)记录检索范围、声明前提与许可。

### 资源和权限

* Owner 允许只在本单元写入。可读原稿、题面、查重记录、参考源码和共享缓存。仅在本仓分批提交本单元，不推送、不发布、不改变远程或同步配置。
* 允许联网查找公开论文、代码与工具文档。允许 GPT-6.3-Astra 子代理。不开新 hc。仅在里程碑、实质阻塞和完成时用 `hc send t13y` 简报。
* M2 八核、24 GB 共享，Ising 优先。主端与子代理共用一条编译队列，以 `LEAN_NUM_THREADS=1` 复用 Lake overrides 和模块增量。大型全编先协调。Owner 要求在 codex1 周额度低于 1% 时停下，共享额度变动不能作单元用量。

## 证明推进

围绕目标定理补齐关键缺口，优先复用适用的证明和库。开始大型实现前，先查找已有的形式化结果，核对实际声明、假设、版本、许可和传递公理。日常采用增量构建、复用编译结果。

计算或文献结果未证明时仅可用作明确标注的条件引理前提。将未完成的 Lean 草稿、辅助程序和必要数据保存在持久的 `draft/` 中。在 [状态](work/STATE.md) 中记录当前进展、剩余条件、材料用途及自然批次的增量和核验情况。

## 交付

正式项目放在 [output/](output/)，交付前确认构建通过。随附必要源码、修改过的第三方代码、工具链和依赖版本、许可、恢复说明及引理到原稿的映射。参考原文与采用版本保存在 [input/](input/)。

保留最终定理完整 Lean 类型，包括隐式参数、类型类、前提和 `#print axioms` 结果。说明自定义概念，核对原声明。整题具备时按锁定版用 Comparator 对照输入中的原题。

## 散列清单

`work/check/Source.sha256` 记录现有文件。与 `b8ea4c2` 的交付相比，`draft/queue.py` 一行随全机锁的撤销更新，`input/` 中更新了链接与仓库地址的副本已重算，已移除的论文副本不再列出；重验那次交付时从该提交导出。

## 旧路径

记录中的全机锁（`ising.lock`、`analysis.lock`、`proof.lock`）是 2026-12-12 的临时安排，已撤销，编译与核验不再加全机锁。
