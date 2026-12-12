# Sector convergence

`Path` through `Decay` give an abstract criterion for summability in sector order. `Dissipative` proves a strict norm bound on the discrete transfer given a self-adjoint operator with a positive real-part gap. `Gap` proves one sufficient Fredholm criterion. These ten files passed single-module Lean checks on the pinned toolchain. The original problem has further analytic hypotheses to discharge.

[Reconstruction](Reconstruction.lean) joins the estimates in the discrete Hilbert space. Its revised source passed a separate Lean check at 04:17:42 UTC. It proves both absolute convergence in total order and the exact complex identity for a compressed observable given the listed real-gap, residue-weight and endpoint identities. The [sector record](../../../draft/Sector/STATUS.md) lists the remaining concrete specializations.
