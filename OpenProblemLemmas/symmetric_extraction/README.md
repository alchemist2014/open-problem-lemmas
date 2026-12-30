# A sharp difference threshold for generalized Sidon subsets of symmetric sets

## What it says in plain words

For a finite symmetric integer set F (F = s - F), the file proves the fiber bounds, the reduction, and the sharp difference threshold theorem for generalized Sidon subsets of F.

## Status

Not submitted to Left to Solve. Lean theorem of the preprint.

## What stays open

The sharpness cases stated in the preprint.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `SymmetricExtraction.lean`: 34 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Symmetric-extraction preprint (left-to-solve-research release symmetric-extraction-v1).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/symmetric_extraction/SymmetricExtraction.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
