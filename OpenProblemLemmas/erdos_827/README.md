# Erdos 827 (Martinez-Roldan-Pensado, n_5 <= 37): four partial steps P1 to P4

## What it says in plain words

P1 (erdos827_P1_three_equal_radius_triangles): if three triangles abc, abd, abe share the edge ab (a != b) and have the same circumradius r, then one of the three 4-sets {a, b, c, d}, {a, b, c, e}, {a, b, d, e} is concyclic (four of the five vertices lie on one circle of radius r). P2 (erdos827_P2_double_count, erdos827_P2_common_pairs_card): the double-count identity: the sum over 2-subsets B of X of the number of ordered pairs of distinct equal-radius triangles of X containing B equals the sum over ordered pairs of distinct equal-radius triangles of X of the number of 2-subsets common to the two triangles, which is 1 when the triangles share exactly two points and 0 otherwise. P3 (erdos827_P3_partial, P3_combined_bound, P3_H3_dense_triangles, H5Block.exists_rainbow_four): from the hypotheses H1 and H2 the combined bound 18648 + 798 * #(extreme points) <= excess holds; H3 (a point with two distinct radii, 13 pairs at each) gives 13 equal-radius triangles through that point for each of the two radii; and the H5 block gives that any pair lies in a 4-subset with distinct circumradii. P4 (erdos827_P4_last_step_from_H5): for X : Finset R^2 with X.card = 37 and InGeneralPosition X, from H1 to H5 together with htwo (H3Block X -> exists Y subset X, Y.card = 5, HasDistinctCircumradii Y) follows exists Y subset X, Y.card = 5, HasDistinctCircumradii Y. The file also gives the platform statement (PlatformStatement, up to the H3Block abbreviation and the locally copied Erdos827 definitions) and proves platform_of_two_dense_radius_step: PlatformStatement follows from the single named step TwoDenseRadiusStep alone (H1, H2, H4, H5 are then not needed).

## Status

Not submitted to Left to Solve. Partial result: four steps of the proof of n_5 <= 37 (Erdos 827). P1 and P2 are unconditional. CONDITIONAL: erdos827_P3_partial assumes H1, H2, H3, H4, X.card = 37 and InGeneralPosition X (H4, X.card = 37 and InGeneralPosition X are not used in the proof); P3_combined_bound assumes H1 (the double-count inequality) and H2 (the hull inequality); P3_H3_dense_triangles assumes the H3 count (a point with two distinct dense radii, 13 pairs each); H5Block.exists_rainbow_four assumes the H5 block (H5Block X); P4 (erdos827_P4_last_step_from_H5) assumes H1 to H5 and the hypothesis htwo (H3Block X -> exists Y subset X, Y.card = 5, HasDistinctCircumradii Y). The five hypotheses are artifacts of the automated split, not lines of the paper. A step is not a proof of the problem.

## What stays open

The named remaining step TwoDenseRadiusStep (sufficient for the last step: PlatformStatement follows from it alone); the uniform 199 count and the nine disjoint extensions in the H5 block for an arbitrary pair a != b; and the assembly (P5) of the five hypotheses from the paper's argument.

## Model

DeepSeek V4.1 Flash.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `P1_equal_radius_concyclic.lean`: 2 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `P2_double_count.lean`: 4 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `P3_from_H1_H4_to_H5.lean`: 4 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `P4_last_step_from_H5.lean`: 151 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Left to Solve Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R3.H2.R1.H2 (hypotheses from the automated split; reduction credits @cubeysoft and @samuelmichelich); L. Martinez and E. Roldan-Pensado, Points defining triangles with distinct circumradii, Acta Math. Hungar. 145 (2015) 136-141, arXiv:1402.6276 (Theorem 1.2 part 2, n_5 <= 37; Section 3 states the equal-circumradius fact behind P1 and the double count behind P2). Earlier work: P1 and P2 formalize known statements of the paper; P3 is new (routine, conditional on H1 to H4); P4 is a new partial conditional reduction whose helper lemmas reuse proofs by @Genbox (PR #1550), @ivillar, @bnb9001, Marcus Buffett, @lettucrisp, @cubeysoft and @samuelmichelich. The published proof of n_5 <= 37 has a reported gap in its counting step (formal-conjectures issue #8736), where the step is repaired to n_5 <= 63; chambersmason/erdos827-n5-le-64 proves n_5 <= 64 in Lean; the formal-conjectures file ErdosProblems/827.lean states n_five_le with sorry.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/erdos_827/P1_equal_radius_concyclic.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
