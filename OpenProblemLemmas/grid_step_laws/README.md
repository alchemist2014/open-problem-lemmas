# Grid step densities for sums of dilates of one probability law (v3 Lean parts)

## What it says in plain words

Lean parts of the grid-step-laws paper: the finite recurrence for universal periods, the Cantor digit bound, and the six-cell computation.

## Status

Not submitted to Left to Solve. Lean parts of the paper (v3).

## What stays open

Whether a bounded number of at least six blocks works for these magnitudes with unrestricted endpoints.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `DigitBound.lean`: 8 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Orbit.lean`: 5 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `SixCells.lean`: 9 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Grid-step-laws paper v3 (Zenodo 10.5281/zenodo.25140726); version 1: 10.5281/zenodo.25140471; Left to Solve PR 278243.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/grid_step_laws/DigitBound.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
