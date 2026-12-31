# Steps of a reduction of the rational Hodge conjecture (H1, H2, H3)

## What it says in plain words

H1 and H2 bound the Hausdorff dimension of a set of projective points by 2k: points whose coordinates over a countable subfield F of the complex numbers are not algebraically independent when tested with k+1 polynomials (H1 for n <= 300, H2 for n > 300, where n is the projective dimension index). H3 is linear algebra over the rationals: for a linear map D on Q^h with range dimension at most 2b there are a nondegenerate bilinear form L and a subspace A with h <= dim A + b and L(Dx, y) = 0 for x, y in A.

## Status

The Lean kernel accepts all three proofs, with axioms propext, Classical.choice and Quot.sound only. First made public on December 30, 2026 (08:54 UTC) in version 1.0.0 of this library, https://doi.org/10.5281/zenodo.25785518; the files here are the same. Submitted to Left to Solve on December 30, 2026 (H1 and H2); the site's lint rejected both files because the parent step wp-hodge-conjecture.R2.H1.R1.H2.R1.H2 is already proved on main, so a step proof under it adds nothing. CONDITIONAL: the ladder `main` theorems in H3.lean (R3.main, R3_H2_R1.main, R3_H2_R1_H3_R2.main, R3_H2_R1_H3_R2_H2_R1.main) assume the ladder hypotheses H1 to H4 (finite Betti rank and finite rational period rank; relative estimate; comparison for a missing class; transfer and ambient realization), which are not proved here; the final OMA.solution theorems of H1, H2 and H3 are unconditional.

## What stays open

The Hodge conjecture statement itself and the remaining hypotheses of the reduction ladder (R2 and R3) are not proved here.

## Model

DeepSeek V4.1 Flash. The file headers credit @William7743 for the implicit sections and projector computations adapted here, with projector computations building on @AnilAlapati and @matthewalbert-tech.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `H1.lean`: 84 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `H2.lean`: 84 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `H3.lean`: 30 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Statement and reduction ladder: Left to Solve problem wp-hodge-conjecture (statement credit @Hennyrick). Each file opens with the problem statement and the earlier reduction steps from Left to Solve, written by their contributors and included so the file stands alone; the new proof of this step comes last. The credit note for the adapted parts of H1 and H2 is in those two files. Earlier proofs: @William7743 proved the dimH bound for all n (proofs/wp-hodge-conjecture.R2.H1.R1.H2.R1.H2.lean, merged in PR #327251), so H1 and H2 are independent re-proofs of the split statement; H3 was proved earlier by @patrickkelava1994-bot and merged from @kimihiro64 (2026-12-30).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/wp_hodge_conjecture/H1.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
