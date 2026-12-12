# Atlas 62 · O(4) Borel reconstruction in Lean

**Accepted by the default Comparator.** [`exact_borel_reconstruction`](Solution.lean#L112) proves the complete [Atlas statement at `72201c4`](../input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Challenge.lean). [The checked type](../work/check/Final.txt#L287) has no additional hypotheses. Its transitive axiom list is `propext`, `Classical.choice` and `Quot.sound`.

**整题已通过。** 解答证明全部微扰阶、各扇区的同一上侧和、全物理区间实解析延拓、每个 $B>0$ 的逐扇区绝对收敛及与独立 Bethe 能量的复等式。单独的体项为 $-2i e^{-2B}$。 [双语证明索引](PROOF.md) · [原稿对应](../work/MAP.md) · [核验范围](../work/STATE.md#0523-utc)

## Verification

| Check | Evidence |
| --- | --- |
| Pinned problem | [Definition](ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Definition.lean) is byte-identical to the archived definition. [Challenge](../input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Challenge.lean) is a separate comparison input. |
| Lean | [Build inventory](../work/check/Build.tsv) includes the individually compiled transitive source tree. [Final audit](audit/Final.lean) imports only Solution. |
| Export | [Root constants, byte counts and SHA-256](../work/check/Export.json) identify the two separate lean4export 3.1.0 outputs. |
| Comparator | [Unedited JSON](../work/check/Comparator.json) reports `success` for statement comparison, axiom validation and the Lean default kernel. The overall judgement is `accepted`. |

The local run used Lean 4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and the pinned [comparison configuration](comparator.json). The solution and final axiom audit ran before the separate [challenge build](../work/check/Challenge.txt). The sole placeholder warning in that build belongs to the archived problem. The proof imports the unmodified Definition. No proof module imports Challenge.

本机复用了同版 Mathlib 缓存和逐模块构建产物。最终比较读取两份独立导出，报告中的构建、导出和依赖解析步骤因此显示 `skipped`。按共享机器的调度约定，本次只运行默认内核。macOS 上遵循题面仓的 [Verification 流程](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/workflow/formalization.md#verification)，对已审阅的本地源码关闭沙箱。未做干净全量重建或 `--paranoid` 重放。该报告核验形式陈述与证明，物理题意和稿件的对应另见 [PROOF.md](PROOF.md)。

## Recovery

Retain the directory layout of this unit. The solution needs the source under `output/`, including its own copy of Definition. Comparison also needs the sibling `input/atlas/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Challenge.lean`. No prebuilt unit, private reference repository or unpublished package is needed to compile the proof from these files. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin all package versions. The unused constructive QFT dependency of the larger Atlas workspace is omitted. The original workspace configuration is preserved in [input](../input/atlas/lean/).

On an independent machine with elan installed, start in `output/`. The cache command retrieves Mathlib binaries. It can be omitted when those dependencies are already built at the locked versions. Local Lake overrides point to the shared cache on the research machine and are excluded from the portable project.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Solution
lake env lean audit/Final.lean
```

A normal direct comparison on a trusted project, with Linux sandbox support and dependencies accessible to the sandbox, uses the following command in `output/`. Use an isolated fresh copy for a clean replay. On this shared machine the owner's queue and verification schedule take precedence.

```sh
lake comparator --json
```

For the inspected local project on macOS the command accepts `--inadvisably-no-sandbox`. This disables sandboxing. The actual resource-limited run used [the split procedure](../draft/compare.py). It invoked `lake env leanexport` separately on Challenge and Solution, using the exact export roots of the pinned Lake comparator. It then supplied the unmodified exports with `--challenge-from-export` and `--solution-from-export`. The export files are regenerable local cache data. Their recorded hashes refer to this run.

## Reuse

To use a single result run `lake build` with the indicated module. To run a type and axiom check, first build all imports listed at the top of the corresponding audit file, then run `lake env lean audit/NAME.lean`. To run all of them on an independent machine build `O4` in addition to `Solution`. [The Borel germ](O4/Borel/Germ.lean) and [the separate all-sector coefficient bound](O4/Borel/Coefficient.lean) are useful stand-alone modules outside the main theorem's dependency closure.

| Module | Reusable result | Type and axiom record |
| --- | --- | --- |
| [`O4.Carleman.Basis`](O4/Carleman/Basis.lean) | Unique real weighted formal basis, all orders | [Object](../work/check/Object.txt) |
| [`O4.Bethe.Density`](O4/Bethe/Density.lean) | Unique independent finite-interval solution for every positive rapidity | [Object](../work/check/Object.txt) |
| [`O4.Gamma.HalfPlane`](O4/Gamma/HalfPlane.lean) | Bounds for the reciprocal factors, including zero | [Growth](../work/check/Growth.txt) |
| [`O4.Bethe.Boundary`](O4/Bethe/Boundary.lean) | Physical Hardy representatives and the two Cauchy projections | [Physical](../work/check/Physical.txt) |
| [`O4.Hankel.Match`](O4/Hankel/Match.lean) | Actual half-line projection of the density | [Frequency](../work/check/Frequency.txt) |
| [`O4.Hankel.Energy`](O4/Hankel/Energy.lean) | Uniform positive lower bound and exact real-axis energy | [Gap](../work/check/Gap.txt) |
| [`O4.Carleman.Cone`](O4/Carleman/Cone.lean) | All rotated coefficients and uniform Gevrey control | [Cone](../work/check/Cone.txt) |
| [`O4.Gamma.Correction`](O4/Gamma/Correction.lean) | Infinite residue sum and three distinct source corrections | [Jump](../work/check/Jump.txt) |
| [`O4.Sector.Scale`](O4/Sector/Scale.lean) | Cauchy and weighted realizations of the same ray entries | [Ray](../work/check/Ray.txt) |
| [`O4.Borel.Upper`](O4/Borel/Upper.lean) | Derivation of the original `IsUpperSum` from an analytic criterion | [Lateral](../work/check/Lateral.txt) |
| [`O4.Sector.Reconstruction`](O4/Sector/Reconstruction.lean) | Absolute sector regrouping and compressed energy from operator hypotheses | [Reduction](../work/check/Reduction.txt) |
| [`Solution`](Solution.lean) | Unconditional Atlas theorem and explicit physical witnesses | [Final](../work/check/Final.txt) |

## Conditional reduction of the full statement

[`reconstruction_of_model`](O4/Hankel/Projection.lean#L180) has four extra premises. The final proof supplies them as `physicalEdge_upper`, `physicalModel_valid`, `physicalModel_matches` and `physicalModel_edge`. [The proof guide](PROOF.md) maps each of them to the manuscript and explains the orientation of the reflection, the source residue and the complex-linear output row.

## Source and license

The proof reuses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8), selected files from [Google DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). The selected upstream Lean files are included. See [the license directory](license/), [the upstream selection and changes](../work/UPSTREAM.md), [the original dependency pins](../input/upstream/) and the source notices in [Plancherel](O4/Bethe/Plancherel.lean) and [Trace](O4/Hardy/Trace.lean). The Atlas inputs and research manuscript remain private materials. No redistribution license is asserted for them.

## Offline inspection

From the root of the research unit, `uv run --no-project draft/verify.py` verifies the [saved checksums](../work/check/Source.sha256), source inventory, original statement, package revisions, licenses, recorded axiom lists and the default Comparator report. The script can run without Lean or a local build cache. A fresh kernel check still uses Lean and the comparison procedure above.
