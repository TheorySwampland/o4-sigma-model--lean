# 原稿与 Lean

| 原稿位置 | 声明 | 核验范围 |
| --- | --- | --- |
| [Borel identification，Source and convention](../input/manuscript/work/borel-structure.md#source-and-convention) | `kernelCoeff_eq_complex`, `hasSum_complexKernelGerm` | 全部自然数阶，开单位圆盘上的实际幂级数 |
| [Operator argument，O(4) kernel](../input/manuscript/work/analytic-bridge.md#o4-kernel) | `gammaRatio_pole`, `tendsto_gammaRatio_residue` | 每个正整数 ℓ 的极点 2ℓ，原题双阶乘归一化 |
| [Exact reconstruction，Diagonal observable and bulk residue](../input/manuscript/work/exact-reconstruction.md#diagonal-observable-and-bulk-residue) | `hasDerivAt_gammaRatio_one`, `diagonal_bulk` | R(1)=0、R′(1)=−1 与固定体项。原稿中两项正则值允许任意有限复数，尚须从 Bethe 方程推出对角公式 |
| [Borel identification，Angular gluing](../input/manuscript/work/borel-structure.md#angular-gluing-and-summability) | `IsBorelBranch.eq_on_ray`, `IsUpperSum.eq_on_physical`, `tendsto_ray_integral` | 唯一性与可积假设下的极限。每个方向只在自己的初始区间上计算 |
| [Borel identification，Gevrey estimate](../input/manuscript/work/borel-structure.md#gevrey-estimate) | `O4.Gevrey.remainder_conv`, `O4.Gevrey.bound_conv` | 复 Banach 空间双线性配对，按三角截断逐项控制，系数界与两因子余项界为前提 |

[首批完整类型与公理](check/Initial.txt)由[独立检查文件](../output/audit/Initial.lean)生成。带参数的中间命题以文件中的 Lean 类型为准。
