# Counting one-deletion obstructions for generalized Sidon sets (v4 Lean parts)

## What it says in plain words

Lean parts of the deletion-counts paper: the missing-anchor bound: absent points counted with label pairs are at most |A| - 4k, where k = (A \ fiber A s).card is the number of marks without a partner, the no-common-partner and arithmetic-row restrictions, and the six-mark closure.

## Status

Not submitted to Left to Solve. Lean parts of the paper (v4).

## What stays open

Existence with three other excessive sums for k >= 9; the paper states the remaining case.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `Odd.lean`: 19 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `DeletionCounts.lean`: 12 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `NoCommon.lean`: 1 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `ArithmeticRows.lean`: 5 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `SingleOmission.lean`: 4 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Closure.lean`: 12 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

The deletion-counts paper (v4); version 3: Zenodo 10.5281/zenodo.25135083; parent theorem Zenodo 10.5281/zenodo.25132459.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/deletion_counts/Odd.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
