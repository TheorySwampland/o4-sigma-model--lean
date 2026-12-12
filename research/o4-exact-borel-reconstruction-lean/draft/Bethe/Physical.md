# Physical boundary equation / 物理边值方程

The ten modules through [Exterior](../../output/O4/Bethe/Exterior.lean), [Physical](../../output/O4/Bethe/Physical.lean) and [Boundary](../../output/O4/Bethe/Boundary.lean) have passed separate Lean checks. See the [build record](../../work/check/Build.tsv) and [type and axiom checks](../../work/check/Physical.txt). Files still under [Source](Source/) await verification.

单项通过的模块见[核验记录](../../work/STATE.md)。实频分解从独立的有限区间密度出发。仍在 Source 目录的细化与采样公式属于待核验草稿。

## Scope / 范围

The density is the independently constructed solution of the Atlas equation, at a fixed real $B>0$. The source label is fixed at $\alpha=1$. The changes of coordinates below are identities for this solution. Existence of a Borel sum and equality between a Borel sum and the energy play no role in the boundary argument.

这里固定实数 $B>0$ 和物理源标号 $\alpha=1$，从 [Atlas 原始定义](../../output/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Definition.lean) 的独立密度出发。密度存在唯一性见 [Source](Source.md)。边值方程的推导不使用 Borel 可和性或重建等式。将该方程与逐扇区的 Borel 和联系起来的证明见 [Solution](../../output/Solution.lean)。

## Convention / 约定

For an angular frequency $\omega$ we use $\widetilde f(\omega)=\int_{\mathbb R}e^{i\omega x}f(x)\,dx$. This is Mathlib's inverse Fourier transform at $\omega/(2\pi)$. Set $s=-i\omega$ and $g(s)=G_+(is)$. In [BBV §3](../../input/manuscript/input/arxiv-2501.16435v2/source/paper_compact_plain2.tex#L574) the modified source is $e^x\mathbf 1_{x\le B}/2$ plus its reflection. The right exterior term is
$$
R(x)=\mathbf 1_{x>B}\left[-(K*\chi)(x)-e^{-x}/2\right].
$$
The full-line equation implies $\int R=-e^B/2$. Thus the bracket vanishes before multiplication by the singular factor $G_+$. The proof divides by the symbol only off frequency zero.

采用正号角频率变换。外源 $R$ 由原方程决定，和手稿中的 Gamma 商是不同对象。全直线方程决定外源零频值，先消去方括号的常数项，再处理 $G_+$ 的平方根奇点。对消失的乘子只在非零频率作除法。

Let $F(s)=2e^{-B}\int_0^\infty R(B+t)e^{-st}\,dt$. Then
$$
Q(s)=\frac{g(s)}{g(1)}\left[F(s)+\frac{1}{1-s}\right],
\qquad
Y(s)=\frac{2e^{-B}}{g(s)g(1)}\int_{-B}^B e^{-s(x+B)}\chi(x)\,dx .
$$
Here $X(\omega)=Q(-i\omega)$ and $U(s)=1/(1-s)-Q(s)$ away from $s=1$. The value at $1$ is defined by continuing the regular part with the divided difference of $g$. These are the signs and normalizations used in `physical_boundary_data`.

两项边值 $U$ 和 $Y$ 均属于右半平面 $H^2$。$s=1$ 处用差商的对角值给出正则部分，避免把全定义域除法在极点上的值误当作物理值。$g(1)^2=\pi/2$ 与密度的偶性给出 $2Y(1)=\mathrm{energy}(B,\chi)$。

## Map / 引理映射

| Source | Lean declaration | Mathematical step / 数学步骤 |
| --- | --- | --- |
| [Symmetry](../../output/O4/Bethe/Symmetry.lean) | `even_profile`, `energy_exp_moment` | Evenness from uniqueness and the energy moment / 由唯一性推出偶性并化简能量矩 |
| [Decay](../../output/O4/Bethe/Decay.lean) | `kernel_cosine_representation`, `kernel_bounds`, `integrable_kernel`, `integral_kernel` | Positive half-line cosine formula, $0\le x^2K(x)\le1$, mass one / 余弦积分、正性、二次衰减与总质量 |
| [Exterior](../../output/O4/Bethe/Exterior.lean) | `convolution_deriv_regularity`, `full_equation`, `integral_exterior`, `bracket_zero`, `angular_equation` | The independent exterior source and whole-line equation / 外源及零频抵消 |
| [Hardy criterion](../../output/O4/Bethe/Exterior.lean) | `RightHalfPlaneDecay.hardy`, `regularPart_decay`, `projector_equation`, `projector_observable` | Generic conditional lemmas for a simple pole and two projections / 单极点与两种投影的条件引理 |
| [Transform](../../output/O4/Bethe/Physical.lean) | `tail_decay`, `interiorMoment_decay`, `exteriorMoment_decay`, `exteriorMoment_holder` | One integration by parts and every fractional moment of order $0\le p<1$ / 分部积分与分数阶矩 |
| [Physical](../../output/O4/Bethe/Physical.lean) | `normalizedDensity_one`, `normalizedDensity_split`, `regularQ_boundary` | The real-axis equation and the energy normalization / 实轴分解与能量归一化 |
| [Boundary](../../output/O4/Bethe/Boundary.lean) | `physical_boundary_data`, `physical_cauchy`, `physical_equation`, `physical_observable` | Both Hardy inputs, [BBV Eq. intX](../../input/manuscript/input/arxiv-2501.16435v2/source/paper_compact_plain2.tex#L632), and the opposite projection / 两个 Hardy 边值、物理积分方程与反向投影 |
| [Endpoint estimate](Source/Endpoint.lean) | `physicalQ_near`, `physicalQ_far` | Uniform closed-half-plane versions of the [manuscript bounds](../../input/manuscript/work/exact-reconstruction.md#L119) / 手稿中原点与无穷远估计的闭半平面版本 |
| [Sample](Source/Sample.lean) | `weightedSample_mem`, `weightedSample_eq_vector` | The weighted even-node vector and its conditional adjoint representation / 偶数节点的加权向量，及假定已有半直线表示时的伴随公式 |

With $V(\omega)=e^{2iB\omega}G_-(\omega)X(\omega)/G_+(\omega)$, the equation is $Y(-i\omega)=X(-\omega)+V(\omega)$. For $\Re\kappa>0$ and $\kappa\ne1$ the two projections read
$$
Q(\kappa)+\int_\mathbb R\frac{V(\omega)}{\kappa-i\omega}\frac{d\omega}{2\pi}=\frac{1}{1-\kappa},
\qquad
\int_\mathbb R\frac{V(\omega)}{1+i\omega}\frac{d\omega}{2\pi}=\frac{\mathrm{energy}(B,\chi)-1}{2}.
$$
The target integral statements include absolute integrability. The regularized first equation extends to $\kappa=1$.

两式均有绝对可积性证明。第一式去掉源极点后在 $\kappa=1$ 仍成立。无须沿源标号作解析延拓或预设重建公式。

## Dependency / 复用

* [TauCeti RpowLaplace](../../output/TauCeti/MeasureTheory/Integral/RpowLaplace.lean#L74) provides positive-frequency moment integrability. [TauCeti LaplaceTransform](../../output/TauCeti/Analysis/Complex/LaplaceTransform.lean#L64) supplies the differentiability theorems for finite and half-infinite Laplace integrals. The application also establishes ordinary integrability of the actual inputs.
* [PaperLib HalfPlane](../../output/PaperLib/Analysis/Complex/HardySpace/HalfPlane.lean#L428) supplies the Hardy criterion and [Cauchy's reproducing identity](../../output/PaperLib/Analysis/Complex/HardySpace/HalfPlane.lean#L1030). For the complementary projection we multiply by $(\kappa-s)/(\kappa+s)$ and evaluate this identity at $s=\kappa$.
* The local Gamma proof supplies the factorization and the direct and reciprocal estimates. The [upstream source record](Source.md) explains why the older global nonvanishing assumption would fail at the origin. See [license](../../output/license/) for the retained Apache-2.0 texts.

## Validation / 核验记录

Times are UTC on 2026-12-12. The table records successful individual Lean jobs only. The logged elapsed time begins after the local queue lock and can include waiting on the cross-project lock. It does not measure CPU use or account usage. These tests used the shared serial queue before the priority change. The density declaration was also checked by [Object.lean](../../output/audit/Object.lean#L25). Its reported dependencies were `propext`, `Classical.choice` and `Quot.sound`. The original Plancherel test preceded a linter-only removal of an unused section assumption.

| Module | Added lines | Successful job | Elapsed seconds |
| --- | ---: | --- | ---: |
| Plancherel | 95 | 03:01:32 | 8.92 |
| Kernel | 144 | 03:05:07 | 5.69 |
| Convolution | 135 | 03:08:04 | 9.00 |
| Gap | 119 | 03:09:45 | 7.00 |
| Density | 123 | 03:15:31 | 52.35 |
| Symmetry | 108 | 03:19:12 | 34.59 |
| Decay | 245 | 03:45:07 | 47.82 |

## Recovery / 恢复顺序

On 2026-12-12 at 03:50:43 UTC an initial test of `Exterior.lean`, returned exit code 1. The queue reported 111.39 seconds including shared lock wait. The task priority changed immediately afterwards. After the queue change, the revised Exterior passed on 2026-12-12 at 04:44:04 UTC. The single check used 4.322 CPU seconds and 37.87 seconds including the shared wait. The initial seven files, with the original Plancherel interface, contain 968 lines.

主端恢复核验时按以下顺序将单份源文件从 [Source](Source/) 放回 `output/O4/Bethe/` 同名路径。各文件保留原模块名。当前优先级下只由主端协调短验收，不在本目录自行启动编译。

1. [Exterior.lean](../../output/O4/Bethe/Exterior.lean) 依赖已经通过的 Bethe 模块和 [PaperLib HalfPlane](../../output/PaperLib/Analysis/Complex/HardySpace/HalfPlane.lean)。主端已按下表修正并验收，包括 `integral_exterior`、`angular_equation`、`regularPart_decay` 及两项投影。
2. [Physical.lean](../../output/O4/Bethe/Physical.lean) 还依赖 [TauCeti LaplaceTransform](../../output/TauCeti/Analysis/Complex/LaplaceTransform.lean) 和 [Gamma Factor](../../output/O4/Gamma/Factor.lean)。核验 `normalizedDensity_split`、`normalizedDensity_one`。原点对数界另见 Endpoint。此步无需等待 Gamma 的半平面估计。
3. [Boundary.lean](../../output/O4/Bethe/Boundary.lean) 依赖已通过的 [TauCeti SectorBounds](../../output/TauCeti/Analysis/Complex/SectorBounds.lean)、[Gamma Sector](../../output/O4/Gamma/Sector.lean) 和 [Gamma HalfPlane](../../output/O4/Gamma/HalfPlane.lean)。已按草稿核对 `whReciprocal_diffContOnCl`、`continuousAt_whReciprocal`、`analyticAt_whGPlus_I_mul`、`whGPlus_I_mul_inv_norm_le` 和 `whGPlus_I_mul_norm_bound`。主端接口是 [physical_boundary_data](../../output/O4/Bethe/Boundary.lean#L80)，其中 $U=-\mathrm{regularQ}$，$Y=\mathrm{normalizedDensity}$。
4. [Sample.lean](Source/Sample.lean) 是独立的采样补充，依赖 [Sector Mode](../../output/O4/Sector/Mode.lean) 和 [PaperLib PaleyWiener](../../output/PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean)。已核对 `rate`、`synthesis_adjoint`、`residueWeight_summable`、`poleVector_apply` 以及 `halfPlaneLaplace_def`。该文件不在实轴边值方程的依赖链中。

### First diagnostic / 首次实测错误

The line numbers refer to the 775-line version tested before the priority change. The edits are present in [Exterior.lean](../../output/O4/Bethe/Exterior.lean) and passed the second check. The original machine-local transcript remains in `draft/Bethe/.cache/Exterior.log`.

| Tested line | Actual Lean diagnostic | Applied repair |
| --- | --- | --- |
| 228 | Rewriting `𝓕⁻ (filtered χ)` failed in `Integrable (𝓕 (filtered χ)) volume` | Use the inverse integral at the reflected frequency and `Integrable.comp_neg`. |
| 408 | `dsimp` made no progress in `angular_equation`. | Remove the redundant simplification and rewrite the angular identity directly. |
| 507, 508, 565, 706 | Membership in the PaperLib half-planes and inequalities on the real part failed to unify. The imported set definitions are not exposed. | Convert through `mem_openRightHalfPlane_iff` and `mem_closedRightHalfPlane_iff`. Use the public set equalities for the function domains. |
| 512 | Unknown identifier `inv_mul_eq_iff₀` | The locked Mathlib name is `inv_mul_eq_iff_eq_mul₀`. |
| 717 | Unexpected `(`, expected `]`, in the multiline `linarith` call. | Name the real-power bound first and then use `linarith`. |

The same test reported remaining goals in `cauchy` and `regularPart_decay` following those errors. Several redundant tactic sequences were removed. The revised module passed without further diagnostics. The completed density theorem and the kernel estimates do not depend on these drafts.

## Scope of the main route

The sharper logarithmic estimate and its two endpoint consequences are preserved in [Endpoint](Source/Endpoint.lean). They are a separate, unverified refinement of the fractional estimate needed by [Boundary](../../output/O4/Bethe/Boundary.lean). [Sample](Source/Sample.lean) uses Endpoint. The projection proof uses Boundary directly and does not require either optional module.
