# 接续核验

完整证明及其全部依赖已通过 Lean 并移至 [output](../output/)。本目录保留研发脚本、历史记录和不参与主定理的可选草稿。[状态记录](../work/STATE.md)给出按时间区分的实测结果。题面是 [Comparator 的原始声明](../input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Challenge.lean)，项目只导入无占位证明的 Definition。

## 导航

* [Solution](../output/Solution.lean) 连接固定物理射线、短正实段、一般角域、逐扇区求和与独立 Bethe 密度。目标声明文本与原题逐字核对。实际类型与公理记录见 [Final](../work/check/Final.txt)。
* [Carleman](Carleman/README.md) 处理加权形式解、全阶系数、复缩放、解析性和 Gevrey 估计。[Borel](../output/O4/Borel/Angle.lean) 只用两条第一象限射线覆盖任一上侧相切圆盘。两域交集由短正实段唯一确定。
* [Gamma](Gamma/STATUS.md) 处理上角扇区一致估计、虚轴相位、锥形轮廓与三个跃变。备选的 GammaRatio 移植不在主路径。
* [Bethe](Bethe/Physical.md) 从独立密度导出外部方程，处理零频与半平面条件。[Hardy](../output/O4/Hardy/Trace.lean) 用经选取的 GDM Paley–Wiener 逆定理和本项目的 Fourier 识别把两个解析函数变为真实半轴向量。
* [Hankel](Hankel/README.md) 用指数测试函数把实频反射压缩为核的实部，并由虚轴相位证明定量正界。[补证](../work/BRIDGE.md)给出这部分所用等式与规范。
* [Sector](Sector/STATUS.md) 给出耗散消去、按总阶的绝对收敛和实部核到原轮廓条目的转换。备选的紧性论证与 Bethe 端额外采样模块均不作为本次主路径依赖。

## 源码与核验

在本单元目录运行以下只读命令。它递归解析本项目导入，检查是否混入 Challenge 和是否缺少本地源码，并把最终定理的声明文本与题面相比较。

```sh
uv run --no-project draft/tree.py
```

输出先列尚在草稿区的模块并按导入顺序排序。最后两行文件数只统计 Solution 的传递依赖，独立阶段成果可能不在该依赖图中。程序不调用 Lean。核验必须使用实际 Lean，并检查传递公理。

本机单个待核验模块可由 `queue.py stage` 处理。脚本把当次源文件放在忽略的临时源码树，保持逻辑模块名，复用现有依赖。每次至多运行一项 Lean 命令，并经协调端指定的共享低优先队列。成功后可用 `tree.py promote` 将该文件移动到正式项目，程序先核对上次通过的字节哈希和直接依赖的位置。每次移动后同步更新文字说明、源文件链接和核验记录。未恢复批量编译时不遍历执行整图。下面是已编译的 AnalyticLp 的历史单项用法，续接时换为依赖已就绪的待验收模块。

```sh
uv run --no-project draft/queue.py stage O4.Carleman.AnalyticLp
uv run --no-project draft/tree.py promote O4.Carleman.AnalyticLp
```

独立环境按 [output 的恢复说明](../output/README.md)准备锁定工具链和依赖。上面的命令记录历史增量验收方法，已移入正式项目的文件无需重做移动。单元内已保留顶层 Solution 目标、[最终核验文件](../output/audit/Final.lean) 和锁定版 [Comparator 结果](../work/check/Comparator.json)。本机分离导出的方法见 [compare.py](compare.py)，源文件独立于本机缓存与外部仓库的路径。

## 离线核对

在单元目录执行 `uv run --no-project draft/verify.py` 可核对交付散列、直接与传递源码、原始题面和验收报告。脚本不运行编译器或 Comparator。它只检查本次保存的材料。实际重建使用正式项目说明中的 Lake 命令。
