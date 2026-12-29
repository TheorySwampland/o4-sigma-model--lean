# Migration

On 2026-12-19 the research repositories moved from the GitHub organization `ACACIA0047` to [TheorySwampland](https://github.com/TheorySwampland). Names and commits are unchanged.

Files pinned by recorded hashes, patches and raw records in this repository keep the old addresses. For a repository that TheorySwampland now holds, read `https://github.com/ACACIA0047/<name>` in them as `https://github.com/TheorySwampland/<name>`.

## Link

Files whose SHA-256 or Git blob hash is recorded elsewhere keep their original bytes, so some of their relative links no longer open:

* Copies under `input/` keep the links of their originals. Read such a link from the folder of the original, which the `README.md` or the manifest of that input names.

## Removed paper copies

On 2026-12-18 copies of papers under `research/o4-exact-borel-reconstruction-lean/input/` were replaced with source notes. The checksum list [`work/check/Source.sha256`](research/o4-exact-borel-reconstruction-lean/work/check/Source.sha256) is unchanged and still records them, so 18 of its entries do not match the current files. They match commit [`c78b08891809`](https://github.com/TheorySwampland/o4-sigma-model--lean/tree/c78b0889180964b3f634469ad1804117acfe641a/research/o4-exact-borel-reconstruction-lean/input).

## Constructive QFT

On 2026-12-29 the private repository `ACACIA0047/constructive-qft-comparator` became `ACACIA0047/constructive-qft--comparator`. In the research workspace, read `Lean/constructive-qft-comparator` as `constructive-qft--comparator` at the workspace root.

The archived Atlas input keeps the original `lakefile.toml` and `lake-manifest.json` under `input/atlas/lean/`. Use the new address with the exact revision and subdirectory recorded there. The Lake package name remains `constructive_qft_comparator`.
