# Co-Hopfian abelian groups are complete coanalytic

[CoHopMain.lean](CoHopMain.lean) proves `CoHopf.question_1_8`. Its statement exposes the quantifiers over functions on the naturals and uses mathlib's `MeasureTheory.AnalyticSet` and `Continuous`. It asserts both analyticity of the complement and hardness under continuous reduction from every subset of Baire space with analytic complement. The reduction always outputs abelian group laws.

## Structure of the formalization

* [CoHopTables](CoHopTables.lean) defines the space of binary tables. Commutativity, associativity, a left identity, and right inverses give exactly the abelian group laws. The tests quantify over all total functions on the domain. The transport argument checks both directions between this definition and bundled additive maps. Nothing requires a homomorphism to be continuous on the completion.
* [CoHopUpper](CoHopUpper.lean) realizes the complement as the projection of a Borel set of pairs. This includes tables that violate the group axioms. [CoHopProjection](CoHopProjection.lean) proves the reduction from analytic membership to the existence of an infinite branch, including its continuity after passage to the group law.
* [CoHopTree](CoHopTree.lean) proves that one surviving variable forces an infinite branch. The proof starts at any depth. The marker is distinct from all node variables.
* [CoHopBlocks](CoHopBlocks.lean) defines the group as an additive subgroup of a dependent product of prime fields. [CoHopFinite](CoHopFinite.lean) evaluates a finite list of tests simultaneously over the rationals and then reduces. [CoHopAllPrimes](CoHopAllPrimes.lean) chooses longer lists as the primes grow and uses every prime exactly once.
* [CoHopCoord](CoHopCoord.lean) proves that every additive map between these groups acts diagonally by proving that the kernel at coordinate p is p times the source group. [CoHopRead](CoHopRead.lean) and [CoHopLift](CoHopLift.lean) read off the polynomial multipliers and realize them. [CoHopCriterion](CoHopCriterion.lean) proves the exact self-embedding criterion.
* [CoHopNames](CoHopNames.lean) checks countability, unique names and a common enumeration. [CoHopWindow](CoHopWindow.lean) proves finite dependence even for a whole vector with infinitely many nonzero coordinates. [CoHopTables](CoHopTables.lean) uses the label of a sum to get uniform finite dependence of each table entry.
* [CoHopRigidity](CoHopRigidity.lean) verifies reducedness, Hopficity, the torsion-image assertion across distinct trees and equality of the first two kernels. [CoHopRegular](CoHopRegular.lean) checks the four further algebraic equivalences for the same family, with unit-regularity expressed by a bijective additive map in the equation fgf = f.

## Scope

The verified construction uses one cyclic group of order p at each prime. It allows the empty tree in addition to rooted trees. It uses classical choices of enumerations and witnesses. The general classification for prescribed completions, elementarity, the topology on automorphisms, the Borel class of copies, computability and degree spectra, and the additional descriptive bounds in the final section are arguments in the paper. The finite Python examples are separate from the Lean proof.

## Reproduction

With Lean 4.19.0 installed via elan and Python 3.10 or later, run the following in this directory.

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The Lake file pins mathlib to the release commit. The last step rebuilds all 16 modules in a fresh object directory with warnings treated as errors. The [audit](verification.txt) lists SHA-256 digests and the axiom dependencies of 120 declarations. The allowed foundations are propositional extensionality, classical choice and quotient soundness.
