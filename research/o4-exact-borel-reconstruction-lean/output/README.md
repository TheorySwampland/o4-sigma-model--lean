# O(4) Borel reconstruction in Lean

This package targets `ResearchAtlas.Atlas0062O4ExactBorelReconstruction.exact_borel_reconstruction` at [Atlas Comparator 72201c4](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0062O4ExactBorelReconstruction). The proof is incomplete. The source tree contains an unmodified copy of [Definition.lean](ResearchAtlas/Atlas0062O4ExactBorelReconstruction/Definition.lean). The challenge file belongs only to the archived input.

## Recovery

Use the included `lean-toolchain` with elan and run Lake in this directory. The project pins Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The dependency lock keeps Mathlib and its transitive dependencies at their original revisions. The unrelated constructive QFT package is unused by the definition and is omitted. Lake restores the dependencies from the lock. On a new system with no shared cache, retrieve Mathlib's binary cache first.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build O4.Gamma.Diagonal O4.Gamma.Pole O4.Borel.Laplace O4.Gevrey.Bound
lake env lean audit/Initial.lean
```

The local development machine has the same Mathlib checkout and its dependencies mounted through `.lake/package-overrides.json`. The overrides and generated artifacts are optional and excluded from version control. No component needs an olean from the statement repository. Rebuilding in another directory uses the checked-in Lean source. The statement and manuscript are private research inputs with no general redistribution license asserted here.

## Reading guide

| Module | 结论 | Meaning |
| --- | --- | --- |
| [Gamma.Germ](O4/Gamma/Germ.lean) | 复 Gamma 商的实轴限制及单位圆盘内的全阶核系数 | Every Taylor coefficient comes from the fixed real germ |
| [Gamma.Pole](O4/Gamma/Pole.lean) | 正偶极点的解析分子与题定留数 | Laurent principal part at every positive even pole |
| [Gamma.Diagonal](O4/Gamma/Diagonal.lean) | 对角导数及有限正则值前的零因子 | Bulk correction after the coincident-label formula is established |
| [Borel.Uniqueness](O4/Borel/Uniqueness.lean) | 给定上侧和见证后，整个物理区间的唯一性 | Analytic continuation fixes each lateral sum if it exists |
| [Borel.Laplace](O4/Borel/Laplace.lean) | 射线切向量、短区间与截断积分极限 | The arclength integral converges under the stated integrability assumption |
| [Gevrey.Bound](O4/Gevrey/Bound.lean) | 有界双线性运算的定量 Gevrey-1 余项 | Factorial control is preserved by bilinear pairing |

The statements in [audit/Initial.lean](audit/Initial.lean) expose the precise hypotheses. A real-valued sum or the residue computation alone cannot identify the independent energy.
