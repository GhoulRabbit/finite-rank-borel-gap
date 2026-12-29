# Section 4 of The first Borel jump for countable models of finite rank

[Paper, version 2.0](../paper.pdf) · [Verification record](verification-4.37.1.json) · [Verification program](verify-4.37.1.py)

These files isolate the two Borel reductions of Section 4 and the classification of families obtained by varying the number of allowed dimensions. The input space consists of sequences of binary reals, with equivalence given by equality of ranges. All spaces of countable arrays use product measurable structures. The files prove measurability of the reductions as well as both implications for equivalence.

## Recovering the indices

1. [PetalSeed](PetalSeed.lean) derives the configuration (8)–(9) in `Rows.Supports.seed_of_failure`. The inputs include a nonalgebraic forking extension for each point of rank greater than one, nonalgebraicity of distinct rank-one points over one another and the effect of adjoining a single point to an independent family. The proof extracts an inclusion-minimal dependent subset in the rank-one case.
2. [RowGeometry](RowGeometry.lean) lists the finite laws used once the independent copies have been constructed. A point is indexed by a row, a block and a position in a nonempty finite set. Independence is hereditary and independent families can be joined when they are independent of one another. The hypotheses include transitivity past the root, independence between rows, independence of blocks over the root, invariance for equal numbers of whole blocks in one row, the single-block conditions and a weight bound for arbitrary disjoint subfamilies. The least threshold for dependence is derived and lies between 2 and the weight bound plus 1.
3. [Circuits](Circuits.lean) proves `Rows.Geometry.circuit_iff`, `threshold_unique`, `ind_iff` and `common_circuit`. Every circuit consists of exactly the threshold number of complete blocks in one row. Two points have a common circuit precisely when their rows agree.
4. [BlockSymmetry](BlockSymmetry.lean) recovers blocks by inclusion of the families of circuits through each point. `Rows.Geometry.symmetries` proves both directions of the permutation criterion following Lemma 4.1. It concerns the structure of finite independence. It makes no demand on possible automorphisms of models within one block.

## Comparing colorings and dimensions

5. [Multiplicity](Multiplicity.lean) proves that two lists can be matched by a permutation just when all multiplicities agree. Repetition on countably many copies converts equality of ranges to this matching relation.
6. [BorelCodes](BorelCodes.lean) makes multiplicities Borel, represents each profile together with occurrence thresholds by binary reals and proves `Rows.listTypes_jump`. The code retains repetitions. No Borel choice of a matching permutation is required.
7. [Colors](Colors.lean) classifies arbitrary colorings by the multiplicities of row profiles and proves the upper bounds for finite and countable color sets.
8. [SeparatedPairs](SeparatedPairs.lean) treats the infinite list of classes at each marked point in Section 4.1. The continuous encoding accommodates arbitrary initial dimensions. The orbit relation on lists of sets of labels is itself bireducible with the first jump, by `Rows.point_lower` and `Rows.point_upper`.
9. [ColorLower](ColorLower.lean) and [BlockPalette](BlockPalette.lean) prove Proposition 4.2, including both directions for colorings constant on blocks. The finite lower bound uses two distinct colors and counts whole blocks. The infinite lower bound uses disjoint pairs of colors. The theorems are `Rows.Geometry.finite_exact`, `countably_infinite_exact`, `uniform_finite` and `uniform_infinite`. The one-color case is covered by `one_color` and `uniform_one`.
10. [Visible](Visible.lean) states the input for passing to an arbitrary measured space of outputs with a relation. A `View` supplies the points carrying finite labels, their sets of labels and their finite independence. Related outputs admit a bijection preserving these data. A `Marking` indexes visible points injectively and covers every occurrence of a label. Surjectivity and the induced permutation are proved. `Rows.point_reduction` and `Rows.block_reduction` use a measurable filling with the stated labels and a lift of row permutations. The block case also uses the specified finite independence. No output is supplied with intrinsic row names.
11. [Families](Families.lean) proves Corollary 4.3 under the filling hypotheses. In addition to row permutations, `Rows.Filling` allows independent block permutations in each row, all fixing individual position indices. The proof subtracts the initial dimension separately at each position. `relation_iff` identifies the pullback relation on arrays exactly, and `one_color`, `finite_palette` and `infinite_palette` give its complexity. The image in a space of models need not be assumed Borel.
12. [Examples](Examples.lean) constructs witnesses for the abstract independence hypotheses for every positive block size and every threshold at least two. It also instantiates the filling and the single-point interface in spaces of colorings or label sets. These examples concern the abstract structures.

## Model-theoretic arguments in the paper

The model-theoretic inputs are proved or cited in the paper. They include the rank and weight facts, the existence of the Morley sequences and independent rows, extension over prime models, the dimension calculation, the Borel filling and its lifting property, and intrinsic visibility of the marked supports. Lean does not develop forking, ENI types, or the arguments yielding least supports and the smooth upper bound for all models. Theorems 1.1 and 1.2 as statements about complete theories are outside this formalization.

The [finite test program](../verify.py) uses the Python standard library and runs separately from the repository root.

## Lean 4.37.1

13 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following 3 declarations now depend on `Classical.choice`.

* `Rows.Supports.high_seed`
* `Rows.even_spaced`
* `Rows.unmap`

123 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/finite-rank-borel-gap/tree/d988b4e4c416ae6454fc0bca7ba12dc04aa1c3ad).
