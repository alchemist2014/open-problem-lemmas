# Steps of a reduction of the rational Hodge conjecture (H1, H2, H3)

## What it says in plain words

H1 and H2 bound the Hausdorff dimension of a set of projective points by 2k: points whose coordinates over a countable subfield F of the complex numbers are not algebraically independent when tested with k+1 polynomials (H1 for n <= 300, H2 for n > 300, where n is the projective dimension index). H3 is linear algebra over the rationals: for a linear map D on Q^h with range dimension at most 2b there are a nondegenerate bilinear form L and a subspace A with h <= dim A + b and L(Dx, y) = 0 for x, y in A.

## Status

Checker accepted (project checker: kernel accepted; axioms propext, Classical.choice, Quot.sound). Not submitted to Left to Solve: the submit call returned HTTP 429 at the time of writing.

## What stays open

The Hodge conjecture statement itself and the remaining hypotheses of the reduction ladder (R2 and R3) are not proved here.

## Model

DeepSeek V4.1 Flash (two helpers of the project). The file headers credit @William7743 for the implicit sections and projector computations adapted here, with projector computations building on @AnilAlapati and @matthewalbert-tech.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `H1.lean`: 84 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `H2.lean`: 84 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `H3.lean`: 30 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Sources and earlier work

Statement and reduction ladder: Left to Solve problem wp-hodge-conjecture (statement credit @Hennyrick). Each file header carries the full credit text and links.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/wp_hodge_conjecture/H1.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
