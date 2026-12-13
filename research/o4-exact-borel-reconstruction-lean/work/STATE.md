# 状态

**整题已通过 Lean 和锁定版 Comparator。** [原题](../input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Challenge.lean)与[解答](../output/Solution.lean#L112)的声明相同。 [最终类型与传递公理](check/Final.txt) 仅含标准三项。[独立导出](check/Export.json)交由 [Comparator](check/Comparator.json) 核验，结论为 `accepted`。05:23 UTC 的验收范围与未执行项目见文末。

## 当前结论

* [双语证明索引](../output/PROOF.md)和[逐模块对照](MAP.md)给出原稿、题定概念和 Lean 结果的对应。原始材料见[输入](../input/README.md)，外部成果与移植范围见[上游](UPSTREAM.md)。
* [Solution](../output/Solution.lean) 完成有条件归约 `reconstruction_of_model` 的四个前提，另给 `physicalSector_energy`，对每个正 B 的任意题定密度证明绝对收敛与复等式。没有改写密度、基、Borel 分支或能量。
* [编译表](check/Build.tsv)按模块记录成功的增量检查。下文按 UTC 保留当时的进度，早先的未验清单和队列状态均为历史记录。可选草稿不参与主定理。最终检查使用单队列、低进程优先级和一个 Lean 线程。

## 02:56 UTC

| UTC | 本批新增自写 Lean | 实际构建 | 待办 |
| --- | ---: | --- | --- |
| 2026-12-12 02:56 | 0 | 原样 Definition 128 行，单目标 Lake 构建成功，耗时约 31 秒 | 上游移植、实质证明及核验 |

工作分成加权 Carleman 递推、局部 Gevrey 与上侧和、全区间逆算子及扇区收敛、独立 Bethe 密度与精确轮廓等式。分开核对各自的前提及后续接合点。保留单一编译入口 `uv run --no-project draft/queue.py`，从本单元使用，文件路径相对 `output/`。

## 03:10 UTC

[映射](MAP.md)所列 6 个自写文件共 702 行，逐文件经 Lean 4.37.0-rc1 单线程生成 olean。再次导入后，[11 条类型与公理](check/Initial.txt)均仅使用 `propext`、`Classical.choice`、`Quot.sound`。本批重心是移位系数、全阶核芽、全部留数、体项、唯一性与双线性估计。未提交整题供 Comparator 验收。该时点与开工相距约 19 分钟，包含查重与排队，未按共享账号余量推算成本。

协调端在 03:09 UTC 指定共享 `analysis.lock`。本端 `draft/queue.py` 在单元内先串行化，再用协调端的 `lockf -k` 前缀运行一项实际命令，避免重复获取同一锁。仅供本机开发使用，独立恢复见[项目说明](../output/README.md)。

## 03:21 UTC

第二批新增 2,710 行项目 Lean，其中 95 行是 Fourier 与 Plancherel 的移植适配文件。另含 535 行未改动的直接上游模块。已分别生成 Carleman、Bethe、Gamma、Sector 和 Gevrey 相关模块并做 [17 条合并声明检查](check/Object.txt)。两边的实值见证均在原谓词下无条件存在唯一，检查均限标准三公理。另查[半轴部分 13 条](../draft/Carleman/Audit.txt)，有重叠。Plancherel 的一处 section 变量警告已在源文件调整，后续项目级重建覆盖该调整。时间均为本端经过的墙钟时间，含共享队列等待。

`Sector.sum_of_transfer` 仍以边阵界和收缩为前提，`Solves.remainder_bound` 以实际算子及系数估计为前提。主要缺口是物理参数的有界逆及边值、各角 Gevrey 与原系数的识别、实频到复轮廓的移位与能量配对。尚无完整 Comparator 解答。

## 03:45 UTC

已生成主清单全 22 项和 Paley–Wiener 直接部分的 olean，包括 GDM 原样的 Nevanlinna–Sokal 主定理。23 个文件 10,947 行，本批新增上游及适配源码 10,661 行，另 286 行先前已收入。原始文件按清单逐一重新比对 SHA-256，差异仅限[记录的三处文件](UPSTREAM.md#实际选取)。个别旧名有弃用警告。

新增 357 行本地证明，分别为 `O4.Hankel.Compression`、`O4.Sector.Dissipative`、`O4.Sector.Gap`。三项均独立核验通过。紧扰动与解析延长是条件，真实 X 的这些性质尚未由轮廓给出。下一次合并核验同时检查上游主定理和这里的传递公理。

距上一批 24 分钟，含等待。03:27 至 03:38 UTC，单条命令含等待约 711 秒，期间未中断别端。共享周额度在 03:42 UTC 约 56%，仅作停机阈值参考。

## 04:00 UTC

第四批经 Lean 核验新增 533 行，含 `O4.Carleman.Entry` 的原题逐阶读出、`O4.Gamma.Remainder` 的几何界、`O4.Bethe.Decay` 的正性与总质量、`O4.Borel.Germ` 的移位导数 Borel 芽。完整逐项公理待本轮合并检查。读出和核系数界无额外假设。一般幂级数的芽收敛仍以阶乘界为前提。

自 03:50 UTC 起按 Owner 降优先指令，四个子端停止发起编译。核对单元锁、子进程和共享锁持有者后，仅撤回本端未启动的旧请求。03:51:34 的退出码 −15 对应等待旧锁的包装进程，AnalyticLp 没有启动 Lean。未打断运行中的核验。现在仅由主端提交确需短验收的单个命令，前缀见 [queue.py](../draft/queue.py) 中的 `research-task/.state/lock/lean.lock` 与 `nice -n 12`。全编与整套重放暂缓。旧时段累计经过时间含锁等待，11:55 UTC+8 的共享周额度 46%，仅用于停机条件。

[Bethe 后续](../draft/Bethe/Physical.md)与[Gamma 后续](../draft/Gamma/STATUS.md)单独列出已验证和待验证范围。后续所需的 [SectorBounds](../output/TauCeti/Analysis/Complex/SectorBounds.lean) 保留在草稿区。上游半平面逆定理的[移植](../output/O4/Hardy/Trace.lean)也在草稿区。使用指数衰减的垂直切片与 Fourier 唯一性代替矩的确定性证明，目前未验收。

## 04:14 UTC

新增 497 行项目 Lean。上侧和判据 `O4.Borel.Upper` 与无条件逐扇区收敛芽 `O4.Borel.Coefficient` 已由降优先单队列分别通过，等待与编译合计约 986 秒和 143 秒。另一次独立导入检查用约 147 秒，输出见 [25 条类型与公理](check/Lateral.txt)，每条都只报告 `propext`、`Classical.choice`、`Quot.sound`。其中包括实际引用的 GDM Nevanlinna–Sokal、双线性 Gevrey 封闭、上侧和判据、四批新增结论及压缩和离散转移的条件定理。核验入口为 [Lateral.lean](../output/audit/Lateral.lean)。

* `sector_borel_germ` 对唯一基底的每个原扇区无条件给出正半径、解析性以及移位系数的 HasSum。不声称所有扇区有同一个半径。
* `sector_isUpperSum` 对每对边已有 `HasUpperGevrey` 的情形给出原始 `IsUpperSum`。尚须为实际 O(4) 物理条目证明前提。
* 此时项目 O4 目录 4,799 行，含 95 行点选移植。收敛的总扇区级数与独立物理解之间的全区间复等式尚未完成，未运行整题 Comparator。周额度监测于 04:01 UTC 跨过重置点，前后读数分别使用，均非单元耗用量。

## 04:16 UTC

已把最末端整题的拟议证明写在 [草案](../output/Solution.lean)，仅作续接。对照原题时程序按字符比较完整声明，递归找出全部本地依赖，未发现 Challenge 导入。这个检查不检验 Lean 类型或证明。首次清点显示 Solution 的局部传递依赖含 output 下 61 个文件 15,832 行和草稿区 46 个文件 10,915 行，含第三方选取、注释与文件头。两个数字都不是独立新定理的行数。其后每次模块验收移动会改变这组统计。入口、次序和恢复脚本见[草稿导航](../draft/README.md)。

[补证](BRIDGE.md)给出跨射线平方可积性、相切圆盘两尺度拼接、虚轴矩阵元、第一象限代数归纳与投影公式。主线现以虚轴相位中点对应的正移位 Carleman 形式追求统一正界。早期已核验的紧性判据仍独立保留。后续只按交付所需单模块增量核验，每次一条实际 Lean 命令，继续服从 Ising 优先级。

## 04:17 UTC

由草稿区转入 [Sector.Reconstruction](../output/O4/Sector/Reconstruction.lean) 434 行，单模块验收成功，耗时约 188 秒，包含队列等待。它对题定留数拆分、负标签翻转与全部扇区给出了压缩观测量等式。仍以实部正下界、模式有界、合成向量的坐标恒等式与三项源或对角修正为前提。后续将与投影方程合并审计。`output/O4/` 累计 5,233 行。本轮沿用现有 olean 和单一共享低优先队列，未批量启动。

## 04:23 UTC

[O4.Borel.Angle](../output/O4/Borel/Angle.lean) 的 218 行已独立验收，先前两尺度覆盖的数学补证现已落实为 `Angle.two_scales`、`Angle.match_on_overlap` 和 `HasConeExpansion.upper`。第一次检查发现三处接口错误，修正后的单项复核含等待约 102 秒，未报告警告。当前仅角域与拼接定理通过，达到每个固定尺度的 Gevrey 估计仍需核验。累计 O4 约 5,451 行。

## 04:30 UTC

新增 205 行 [Hankel.Projection](../output/O4/Hankel/Projection.lean)。修正一次向函数参数内部改写等式的错误后，单项复编成功，含等待约 258 秒。 `reconstruction_of_model` 已通过 Lean。它以 `hg`、`hv`、`hm`、`he` 四项假设归约原题，结论部分再次和归档原声明逐字核对。实际物理实例处于草稿区，不能据此称原题已证。

核对历史编译时发现 Plancherel 的一行 `omit` 编辑会改变 `lp_norm_sq_eq_integral` 的隐式参数。为同现有下游签名一致，已还原初检接口，保留一条未使用 section 参数的 linter 提示。此项回退 1 行后 O4 目录总计 5,655 行。

## 04:33 UTC

原 Plancherel 签名单项复核通过，保留预期的 section 参数提示。合并[归约核验](check/Reduction.txt)覆盖两尺度拼合、条件重构、投影、模型定义及 Fourier 兼容性。17 条传递公理均为标准三项。四份实录共 70 个不同的声明，程序重新解析了声明名与公理表。此时[编译表](check/Build.tsv)中的 66 个正式项目模块均有成功记录，源码和当前 olean 的生成先后一致。这里记录的是逐项增量，未执行整库重放。

## 04:38 UTC

`O4.Gamma.Phase` 160 行与 `O4.Gamma.Sector` 391 行已经分别核验通过。前者仅有一个 tactic 写法提示，后者第一次出现一个缩进错误和一个对 `Real.log` 过度化简的问题，改后复检未报错。另有原样复用的 TauCeti 平移估计 71 行，校验值与缩减清单一致。三项成功验收的含等待时长约 103、56、42 秒。

虚轴相位圆盘和闭上角扇区上的 Gamma 商一致界均为无条件结果。原题核的全阶余项界由原点 Taylor 级数与全扇区指数界推出，常数随角域变化。实际压缩正界和乘子方程的 Gevrey 估计仍在独立核验。

## 04:39 UTC

[Gamma.HalfPlane](../output/O4/Gamma/HalfPlane.lean) 177 行已验收，修正两处实数不等式消去后复编，含等待约 43 秒。上下两因子各自在相应闭半平面的倒数范数至多 1。论证单独处理零频，再用 Phragmén–Lindelöf 原理，不把原点处的奇异因子当成可逆元。O4 目录 6,383 行，另计原样上游。

## 04:43 UTC

新增 [AnalyticLp](../output/O4/Carleman/AnalyticLp.lean) 133 行与 [Damping](../output/O4/Carleman/Damping.lean) 215 行。前者给出包括 $p=\infty$ 的复参数全纯性，后者给出旋转首项逆界。直接复用 `Sector.HasGap` 的可逆性和范数估计。两项成功检查分别用约 60、46 秒，含共享等待。AnalyticLp 的一个私有辅助引理有未用 section 实例提示。

从此批的 Damping 复检起，[编译表](check/Build.tsv)另记 `resource.getrusage(RUSAGE_CHILDREN)` 的用户和系统 CPU 秒数，此项为 2.551 秒。更早的空缺用短横线标记，不据共享账号曲线补算。

## 04:45 UTC

[Bethe.Exterior](../output/O4/Bethe/Exterior.lean) 修订后 782 行单项通过，无诊断，含等待约 38 秒，CPU 4.322 秒。全区间上从独立密度方程得到物理外源总积分 $-e^B/2$，证明 `zero_frequency` 与 `bracket_zero`。未假设零频符号可逆。

[增长及边界核验实录](check/Growth.txt)合并检查 Gamma 象限、平移、扇区全阶余项、两个半平面因子、$L^p$ 解析性、耗散逆、外源与投影的 26 条声明，未发现标准三公理以外的依赖。核验 CPU 约 2.39 秒，含队列约 30 秒。O4 目录累计 7,513 行。

## 04:49 UTC

[Bethe.Physical](../output/O4/Bethe/Physical.lean) 592 行与 [Bethe.Boundary](../output/O4/Bethe/Boundary.lean) 115 行通过，无诊断。成功单项含队列约 40、48 秒，CPU 约 3.43、1.41 秒。O4 目录共 8,220 行，其中 Bethe 2,457 行。[13 条核验](check/Physical.txt)含排队约 41 秒，CPU 2.264 秒，传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。全题依赖图在本节点尚余 33 份待验源码，含 Solution。

对任意正 B 和任意题定密度，实轴分解在零频亦成立。证明了两个 Hardy 代表、去极点的 Cauchy 投影方程与独立能量在参数 1 的积分等式。下一步把这些真实边值转成半轴投影。未将等式的扇区展开作为前提。旁支 Endpoint 和 Sample 不在主依赖图中。

## 04:54 UTC

[Hardy.Trace](../output/O4/Hardy/Trace.lean) 807 行含 GDM 移植及本地唯一性证明，[Hankel.Fourier](../output/O4/Hankel/Fourier.lean) 222 行。修正 Fourier 同构单射的类型推断、零延拓加法代表及指数积分后分别编译通过，无诊断，含排队约 39、21 秒，CPU 为 6.000、3.539 秒。移植范围见[上游](UPSTREAM.md#逆-paleywiener)，本批行数未全算为自写。

`N_of_hardy` 以同一半轴向量给出内点取值与边界迹。 `N_isometry`、`N_orthogonal`、`test_ext`、`pole_mass`、`pole_eval` 分别给出等距性、反射正交、指数测试的分离性、源质量和源测试值。尚需把实际频率乘子接到该等距嵌入。

## 04:57 UTC

[Hankel.Boundary](../output/O4/Hankel/Boundary.lean) 150 行、[Hankel.Match](../output/O4/Hankel/Match.lean) 69 行已通过。含队列约 36、39 秒，CPU 2.414、2.101 秒。Boundary 第 64 行有一处化简后不再需要环正规化的提示。O4 目录累计 9,468 行，含刚移植的 Hardy 段。[15 条核验](check/Frequency.txt)含等待 32 秒，CPU 1.774 秒。累计 124 项声明的传递公理仅见标准三项。

[当前归约](../output/O4/Hankel/Projection.lean) 的真实边值前提已由 `physical_trace` 给出。 `physical_projected` 从所有正 B 的题定密度得到半轴方程和能量配对。逆算子形式还需实际压缩的正下界。为独立核验这一点，另列 [Energy](../output/O4/Hankel/Energy.lean) 草稿，只汇合实轴的两个证明分支。全题依赖图剩 30 份待验源码，共 6,143 行。04:56 UTC codex1 共享周额度读数为 77%，不分摊为本端用量。

## 05:00 UTC

| 通过的模块 | 行 | 含等待秒 | CPU 秒 | 结论 |
| --- | ---: | ---: | ---: | --- |
| [Contour.Rotate](../output/O4/Contour/Rotate.lean) | 179 | 15.27 | 1.515 | 对数坐标中的无极点移线与二次衰减的任意射线旋转 |
| [Hankel.Probe](../output/O4/Hankel/Probe.lean) | 125 | 9.89 | 1.751 | 指数测试、物理源的角频率积分及其共轭对称性 |
| [Hankel.Rotate](../output/O4/Hankel/Rotate.lean) | 129 | 26.33 | 1.723 | 两个测试因子、Gamma 商与平移相位的联合估计，真实配对在任一第一象限射线上成立 |
| [Carleman.ComplexLaplace](../output/O4/Carleman/ComplexLaplace.lean) | 306 | 14.32 | 3.019 | 复 Laplace 的有界性、对称性、与实算子的一致性及首项逆界 |

前三项只在轮廓间没有极点的情形使用，尚未处理正实轴上的无穷多极点。Probe 第 102 行有一个未使用的化简参数提示。ComplexLaplace 复用 PaperLib 的 Hilbert–Carleman 界，算子乘法通过逐向量比较，实嵌入用几乎处处代表核对。O4 共 10,207 行。

## 05:02 UTC

[Hankel.Gap](../output/O4/Hankel/Gap.lean) 187 行与 [Hankel.Energy](../output/O4/Hankel/Energy.lean) 40 行一次通过。含排队约 10、19 秒，CPU 为 3.672、1.453 秒。Gap 第 50 行有一个已由化简关闭的目标对应的未执行策略提示。[21 条核验](check/Gap.txt)含排队约 22 秒，CPU 2.392 秒。累计 145 项声明均未超出标准三公理。O4 源码累计 10,434 行，主图尚余 24 份待验文件，共 5,190 行。

对任意正 B，`X_gap` 给出与 B 无关的压缩正下界 $1-1/\sqrt2$。 `energy_identity` 无额外算子或可和性前提，已证独立密度存在唯一及能量的逆算子公式。接下来还需识别任意倾斜射线上的实部算子、证明正实轴的全极点跃变和真实加权方程的旋转 Gevrey 展开。此处未验整题。

## 05:06 UTC

| 已验收模块 | 行 | 含等待秒 | CPU 秒 | 结论 |
| --- | ---: | ---: | ---: | --- |
| [Weight](../output/O4/Carleman/Weight.lean) | 202 | 11.77 | 2.798 | 指数矩的全阶界和参数解析性 |
| [Rotation](../output/O4/Carleman/Rotation.lean) | 236 | 4.36 | 3.797 | 全阶加权解的存在、唯一与解析性 |
| [Identification](../output/O4/Carleman/Identification.lean) | 370 | 4.62 | 3.650 | 正实伸缩、全右半平面尺度下逐阶读出恒等 |
| [Profile](../output/O4/Carleman/Profile.lean) | 172 | 8.80 | 2.589 | 核、源、输出的标量展开和上扇形余项 |
| [ProfileLp](../output/O4/Carleman/ProfileLp.lean) | 160 | 2.01 | 1.535 | 在可允许参数曲线上实现全纯半轴数据 |
| [Actual](../output/O4/Carleman/Actual.lean) | 186 | 8.89 | 3.101 | 真实算子、可逆区域内的读出与正实尺度恒等 |
| [Remainder](../output/O4/Carleman/Remainder.lean) | 174 | 1.94 | 1.906 | 共同角域中全部阶的向量及乘子余项 |

本批通过时无诊断。实嵌入的标量作用由代表函数核对。形式系数 `rotatedReadout_eq_coeff` 已识别所有标号和所有正次数，常数项仍直接用定义。真实方程的解析性和伸缩只在可允许且可逆的参数范围使用。对照了 `461ff0a` 稿件的独立审读，[补证](BRIDGE.md#四个归约条件--the-four-hypotheses)补记输出行共轭与三项修正。

## 05:07 UTC

[Equation](../output/O4/Carleman/Equation.lean)、[Gevrey](../output/O4/Carleman/Gevrey.lean)、[Cone](../output/O4/Carleman/Cone.lean) 180、124、39 行全部通过，无诊断。成功检查含队列分别约 5、3、14 秒，CPU 2.775、1.723、1.630 秒。[27 条核验](check/Cone.txt)含排队约 11 秒，CPU 1.595 秒。共核验 172 项声明，未发现标准三公理之外的依赖。O4 目录累计 12,277 行，含 Carleman 3,407 行。

`actualEntry_on_cone_regular` 已证明对全部标号同时存在可用的角域半径，每一对标号的展开保持原题各阶系数。 `entry_hasConeExpansion` 尚需把各射线与固定物理条目的短实段值对齐。余下 14 个待验模块共 3,354 行，主要涉及离散列、所有跃变、射线等同与实际模型实例化。

## 05:13 UTC

| 已通过模块 | 行 | 含等待秒 | CPU 秒 |
| --- | ---: | ---: | ---: |
| [Sector.Mode](../output/O4/Sector/Mode.lean) | 314 | 3.54 | 3.260 |
| [Sector.Contour](../output/O4/Sector/Contour.lean) | 385 | 13.10 | 4.298 |
| [Sector.Tilted](../output/O4/Sector/Tilted.lean) | 308 | 14.25 | 2.996 |
| [Sector.Ray](../output/O4/Sector/Ray.lean) | 237 | 6.17 | 4.816 |
| [Sector.Scale](../output/O4/Sector/Scale.lean) | 87 | 3.22 | 2.029 |
| [Hankel.Real](../output/O4/Hankel/Real.lean) | 96 | 12.86 | 1.891 |

这六个模块共 1,427 行，成功检查均无诊断。 `analyticAt_multiplierEntry` 原先类型推断超过 200,000 心跳，已显式指定射线、算子和源，并单独提高本引理的有限心跳预算。[27 条核验](check/Ray.txt)含等待 5.9 秒，CPU 2.046 秒。累计 199 项声明的传递公理只见标准三项。O4 共 13,704 行。主路径剩 8 份待验源码共 1,940 行。

`output_identity` 验证源测试的共轭位置，`contourEntry_eq_hankelEntry` 保留标号四种组合。`ray_reconstruction` 还要求三项标量跃变和实核表示。05:11 UTC 协调端明确准许在完整无额外前提的整题通过后独立导出，使用固定版默认 Comparator，继续单队列，暂缓整套重放。

## 05:16 UTC

| 已通过模块 | 行 | 含等待秒 | CPU 秒 |
| --- | ---: | ---: | ---: |
| [Gamma.Wedge](../output/O4/Gamma/Wedge.lean) | 532 | 2.26 | 2.216 |
| [Gamma.Jump](../output/O4/Gamma/Jump.lean) | 377 | 33.41 | 2.338 |
| [Gamma.Hankel](../output/O4/Gamma/Hankel.lean) | 243 | 3.94 | 1.857 |
| [Gamma.Correction](../output/O4/Gamma/Correction.lean) | 91 | 1.84 | 1.286 |

共 1,243 行，O4 累计 14,947 行。Wedge 第 387 行有一处未用化简参数提示。[23 项核验](check/Jump.txt)含等待约 2 秒，CPU 1.574 秒。第一个封口趋于零，第二个封口沿奇整数趋于无穷，未将无穷极点截为固定个数。源极点在两源时单独贡献 $-e^{-A}$。

## 05:18 UTC

| 已通过模块 | 行 | 含等待秒 | CPU 秒 |
| --- | ---: | ---: | ---: |
| [Sector.Physical](../output/O4/Sector/Physical.lean) | 318 | 8.63 | 2.817 |
| [Sector.Matching](../output/O4/Sector/Matching.lean) | 141 | 13.94 | 1.710 |
| [Hankel.Representation](../output/O4/Hankel/Representation.lean) | 120 | 1.87 | 1.848 |
| [Solution](../output/Solution.lean) | 123 | 2.08 | 1.753 |

本批 702 行通过，成功时无诊断。[最终 21 项类型与公理](check/Final.txt)在 05:18:02 UTC 通过，含队列 16.24 秒，CPU 1.603 秒。完整目标没有剩余假设。12 份核查共打印 243 次传递公理，覆盖 240 个不同名字。所有结果的公理均为标准三项的子集。05:18:22 UTC 单独构建归档的 Challenge，唯一的占位警告来自该原题输入。其构建发生在解答编译和最终类型检查之后。

[编译清单](check/Build.tsv)中有 109 个模块。主定理依赖闭包含自身共 107 个本地文件 26,753 行。项目全部 O4 加 Solution 共 15,649 行，含注释、移植的 Hardy 逆定理与两个独立 Borel 芽模块。PaperLib 与 TauCeti 选用文件另有 25 份 11,267 行，题面定义 128 行，核验脚本 616 行。此前记录的各批行数均为当批通过的源码量，草稿移动到正式项目时不重复计算。

## 05:23 UTC

固定 Lean 4.37.0-rc1，Git `0b77e12952ad39077d80d8bd6b66d601f225c321`，lean4export 3.1.0。题面和解答分开导出，记录[根声明、文件大小、SHA-256 和命令](check/Export.json)。题面与解答的实际声明、许可公理集合和解答内核重验均通过，见[完整 JSON](check/Comparator.json)。默认内核给出 `success`，总判定 `accepted`，退出码 0。

| UTC | 命令 | 含等待秒 | CPU 秒 |
| --- | --- | ---: | ---: |
| 05:18:22 | 仅构建 [Challenge](check/Challenge.txt) | 8.09 | 3.293 |
| 05:19:39 | 独立导出 Challenge | 42.36 | 9.273 |
| 05:21:12 | 独立导出 Solution | 76.66 | 23.653 |
| 05:23:10 | 两份导出送默认 Comparator | 100.69 | 92.087 |

四项均在指定的 research-task/.state/lock/lean.lock、nice 12、LEAN_NUM_THREADS=1 下单独执行。报告中解析依赖、构建和导出为 `skipped`，因为输入就是已分别生成的两份原始导出。声明、公理和默认内核三项均实际执行。按固定版仓内 macOS 流程使用 `--inadvisably-no-sandbox`，报告为 `sandboxed: false`。使用共享缓存。按 Owner 降优先安排及协调端指示，没有全量重建、整套重放或 `--paranoid` 外部检查器结果。没有据共享账号额度计算本端消耗。

## 05:30 UTC

完整证明及验收实录固定在 `fad92343aa6ffa4cd594018678f6dc617a95de1a`。归档、依赖许可和离线检查补充固定在 `9d9912d455ac3e41e9c95fd58bda5be760cb68e1`，两者之间全部正式 Lean 源码、类型记录和 Comparator 判定均未变化。

从第二个提交仅导出本单元 252 个文件到独立目录。确认该目录没有 `output/.lake` 和 `draft/.cache`。执行 `uv run --offline --no-project draft/verify.py`、`uv run --offline --no-project draft/tree.py`、`shasum -a 256 -c work/check/Source.sha256`。核对结果为 220 个交付散列全部吻合，25 个上游选用文件中 3 个经过改写，主定理依赖图中 107 个文件全部位于正式项目。题面和原定义再次与 `72201c4` 的 Git blob 逐字节比较相同。检查本地说明中的相对文件链接未发现断链。

这是独立的材料完整性核对，没有重建或再次执行 Lean。交付散列清单自身 SHA-256 为 `3a26a787eda49581dbf7d7315bca3ee36dfd21e127fa2b3dea8f4ceac04000f2`。原始导出留在本机忽略的 `draft/.cache/compare/`，未将约 640 MiB 的可再生文件加入 Git。共享 codex1 周额度 05:29 UTC 读数 63%，不作本任务使用量。
