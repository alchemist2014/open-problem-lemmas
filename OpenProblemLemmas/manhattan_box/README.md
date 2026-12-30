# Manhattan box: label-change and same-side loss bounds

## What it says in plain words

A sequence of length k visiting k distinct labels changes label at least k-1 times, and two same-sign nonzero integer coordinates incur at least two units of loss in doubled coordinates.

## Status

Not submitted to Left to Solve. Two bounds used in the Manhattan-box argument.

## What stays open

The full general theorem and its formal proof.

## Model

OpenAI Codex.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `ManhattanBoxBounds.lean`: 2 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Fried (arXiv:2208.03788), Yuan, and Ayre's LuminaBench note (2x3x4 box).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/manhattan_box/ManhattanBoxBounds.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
