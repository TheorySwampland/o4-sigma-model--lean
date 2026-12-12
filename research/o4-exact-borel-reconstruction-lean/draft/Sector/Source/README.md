# Sector interface

See the [sector record](../STATUS.md) and [per-module checks](../../../work/check/Build.tsv). The entries below link to output once verified. Compact is an optional alternative.

## Restoration

Use the pinned toolchain and the original module names. The [ray audit](../../../work/check/Ray.txt) records the types and axioms through the scaled entry identity.

| Order | Draft | Additional dependency | Result to check |
| --- | --- | --- | --- |
| 1 | [Mode](../../../output/O4/Sector/Mode.lean) | `O4.Carleman.Schur` | `synthesis_unit`, `synthesis_ae`, `dampingKernel_apply`, `scalarCorrection_eq` |
| 2 | [Contour](../../../output/O4/Sector/Contour.lean) | `O4.Sector.Gap` | `swapped_push`, `contourEntry_eq_hankelEntry`, `contourEntry_analyticAt`, `boundary_reconstruction` |
| 3 | [Tilted](../../../output/O4/Sector/Tilted.lean) | `O4.Carleman.Multiplier`, `O4.Bethe.Plancherel`, `PaperLib.Analysis.Complex.HardySpace.PaleyWiener` | `norm_tiltedLaplace`, `tiltedLaplace_pairing`, `weightedLaplace_kernel`, `tiltedLaplace_cauchy` |
| 4 | [Ray](../../../output/O4/Sector/Ray.lean) | `O4.Sector.Tilted` | `rayOperator_unit`, `analyticAt_rayEntry`, `ray_reconstruction` |
| 5 | [Physical](../../../output/O4/Sector/Physical.lean) | `O4.Gamma.Correction`, `O4.Borel.Uniqueness`, `O4.Carleman.AnalyticLp` | `Represents.entry`, `analyticAt_fixedEntry`, `fixed_reconstruction` |
| 6 | [Scale](../../../output/O4/Sector/Scale.lean) | `O4.Sector.Ray`, `O4.Carleman.ComplexLaplace` | `Scaled.operator`, `Scaled.unit_iff`, `Scaled.entry` |
| 7 | [Matching](../../../output/O4/Sector/Matching.lean) | `O4.Sector.Physical`, `O4.Sector.Scale`, `O4.Carleman.Actual` | `actualOperator_unit_of_represents`, `fixedEntry_eq_actual_initial` |
| Optional | [Compact](Compact.lean) | `O4.Sector.Mode`, `O4.Bethe.Plancherel` | `compact_of_kernel` gives a sufficient condition for a Hilbert–Schmidt estimate |

[Gamma.Correction](../../../output/O4/Gamma/Correction.lean) uses the concrete modes. The scale argument uses `Carleman.Admissible`, `actualSource_apply`, `actualOutput_apply` and `actualWeight_apply` from [Actual](../../../output/O4/Carleman/Actual.lean). [Ray](../../../work/check/Ray.txt) and [Final](../../../work/check/Final.txt) record the executed checks. The separate [Audit](../Audit.lean) preserves the original plan.

## Physical interface

以下名称位于 `ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector`。以下主路径声明均已由 Lean 核验。

* `Continuum` 为正半轴 Lebesgue 测度上的复二次可积空间，`Channel` 为复平方可和序列。坐标 j 对应题面标签 j+1。射线参数 ρ 满足实部、虚部均为正，长度无归一化要求。
* `HasHankelKernel X k` 表示对每个输入 x，几乎处处有 \((Xx)(t)=\int_0^\infty k(t+s)x(s)\,ds\)。`physicalWeight ρ B s` 是 \((ρ/π)e^{-2Bρs}R(ρs)\)。`realMoment ρ B k t` 是 \(\operatorname{Re}\,\mathrm{gammaMomentIntegral}(2B+t,k,ρ)\) 嵌入复数。
* `Represents ρ B X W J` 的字段分别是 `kernel : HasHankelKernel X (realMoment ρ B 0)`、`forcing : ⇑W =ᵐ[Carleman.μ] realMoment ρ B 1` 及 `direct : J = realMoment ρ B 2 0`。[Hankel.represents](../../../output/O4/Hankel/Representation.lean#L105) 对每条上侧内射线使用相同的实频压缩对象 X、W、J。
* 在 `0 < B`、`HasGap (1+X) δ` 和这些表示式下，`Represents.entry` 证明 `physicalEntry hr hi B = commonEntry B X W J`。该等式先于扇区求和，覆盖任意标签对。公共项使用 \(D=1+X-iVV^*\)、\(g=W-iVd\)、\(f(x)=\langle W,x\rangle-i\langle d,V^*x\rangle\)、\(C=J-i\langle d,d\rangle+iν\)。`fixedEntry B` 使用 ρ=1+i。
* 给定 `IsSelfAdjoint X`，`fixed_reconstruction` 在每个 B>0 给出题面次序的绝对收敛与 \(1+2J-2\langle W,(1+X)^{-1}W\rangle=-2iν+\sum_nν^{2n}\,\mathrm{evalSector}(\mathrm{fixedEntry}\ B,n)\)。该标量与独立 Bethe 解的关系见 [Hankel.Energy](../../../output/O4/Hankel/Energy.lean)。
* `analyticAt_fixedEntry` 对物理 v 开区间使用 \(B=v^{-1}/2-\log 2\)。`fixedEntry_eq_actual_initial` 对每个第一象限 z 选择一个初段，在整个初段逐项给出 \(\mathrm{fixedEntry}\ B=\mathrm{Carleman.actualEntry}\ z\ (vz)\)。若已有 Gevrey 侧的短区间等式，取两个初段长度的最小值即能接上 `HasUpperGevrey` 的末项。全阶余项见 [Carleman.Gevrey](../../../output/O4/Carleman/Gevrey.lean)，上侧和的条件归约见 [Borel.Upper](../../../output/O4/Borel/Upper.lean)。

## Reuse

* The [PaperLib unilateral transform](../../../output/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean) supplies `Complex.halfPlaneLaplace` and its congruence, addition, and scalar identities. The tilted norm bound also uses the real Schur estimate in [Carleman.Schur](../../../output/O4/Carleman/Schur.lean) and the existing complex norm identity in [Bethe.Plancherel](../../../output/O4/Bethe/Plancherel.lean). The real-ray restriction theorem alone does not cover an arbitrary complex direction.
* [Ray](../../../output/O4/Sector/Ray.lean) adapts the private vertical-line estimate in [PaperLib HalfPlane](../../../output/PaperLib/Analysis/Complex/HardySpace/HalfPlane.lean) lines 517–529 to horizontal lines. The comparison is a direct integral of the squared Cauchy kernel. This avoids a Hardy-boundary assumption at a pole.
* [Compact](Compact.lean) retains the copyright header and adapts the normed-space portion of [TauCeti Columns](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/InnerProductSpace/HilbertSchmidt/Columns.lean#L61), lines 61–194. The [archived original](../Upstream/Columns.lean.orig) has SHA-256 `0eed1c3646ca62021582adc4aaa6a566bb5c29ce5c1f8fef8d1d766a7db58bb1`. Its abstract Hilbert–Schmidt energy API is omitted. The finite-column estimate adapts [PaperLib HilbertSchmidtNorm](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/IntegralEquation/HilbertSchmidtNorm.lean#L95), lines 95–136. The [archived original](../Upstream/HilbertSchmidtNorm.lean.orig) has SHA-256 `c74203cb7b34808d9c1fb8b907a72d7cb58df3aad27834e5de02c922ce4d60b7`. The alternative `HilleTamarkinCompact` dependency chain adds twelve files and 4,660 source lines for an approach that also constructs the integral operator. The optional finite-column estimate starts with an existing bounded operator.
* Both projects use Lean 4.36.0 upstream. [TauCeti](../../../output/license/TauCeti.txt) and [PaperLib](../../../output/license/PaperLib.txt) are Apache-2.0. The checked-in [toolchain and manifest](../../../input/upstream/) document the source versions. The optional compactness argument has not been checked.
