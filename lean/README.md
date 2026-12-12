# Trails, candidate degrees and discrete limits

[TrailMain.lean](TrailMain.lean) imports the complete development in the namespace TrailRank.

- [TrailWalk.lean](TrailWalk.lean) and [TrailBudget.lean](TrailBudget.lean) count incidences in finite undirected trails, prove parity and relate excess visits to edges plus one minus vertices. [TrailRank.lean](TrailRank.lean) proves equality_of_bounds under cofinality of open trails. The finite spanning-tree argument and the derivation of cofinality from a tour are in the paper.
- [TrailMain.lean](TrailMain.lean) proves certification. Its hypotheses include an increasing exhaustive sequence of finite trail witnesses, the orientation imbalance at each proposed start, an odd candidate and an upper bound for the candidate sum. It bounds the two change counts separately and proves eventual correctness. The existence of the computable orientation up to reversal and the certificate search are used in the paper.
- [TrailRealize.lean](TrailRealize.lean) proves observed_bound, observed_cost and realize for the two-edge links. Realization assumes an initial path for each possible start and a supply of fresh vertices. [TrailCaps.lean](TrailCaps.lean) checks the four-letter patterns and two obstructions by finite reasoning.
- [TrailLimit.lean](TrailLimit.lean) expresses the observations available to a single call on monotone, eventually stationary streams. Only agreement of initial items occurs in continuity, and the eventual state is a semantic field. The model allows partial reports on incorrect advice. [TrailForest.lean](TrailForest.lean) proves criterion using unique source histories. [TrailOrder.lean](TrailOrder.lean) proves hierarchy for layered states. The translations to ordinary streams, finite tables and represented-space degrees are in the paper.

The formalization does not include a computability library for the infinite graph representations or formal copies of the cited external theorems.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 90 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

