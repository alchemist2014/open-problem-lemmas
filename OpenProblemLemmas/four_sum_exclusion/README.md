# A sharp one-deletion criterion for generalized Sidon sets: affine and primitive reductions

## What it says in plain words

Affine normalization and primitivity lemmas for the one-deletion criterion of generalized Sidon sets.

## Status

Not submitted to Left to Solve. Lean part of the paper.

## What stays open

The remaining ranges; the paper states them.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `Exception.lean`: 2 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Four-sum-exclusion paper; Left to Solve problem proposal PR 274248.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/four_sum_exclusion/Exception.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
