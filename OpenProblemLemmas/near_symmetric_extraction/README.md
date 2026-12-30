# Optimal generalized Sidon subsets of nearly symmetric integer sets

## What it says in plain words

Counting and structural lemmas for subsets of a finite integer set with a sum s, k unpaired marks and bounded difference multiplicity, leading to the paper's extraction bound.

## Status

Not submitted to Left to Solve. Lean part of the preprint.

## What stays open

The full general bound; see the preprint.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `NearSymmetry.lean`: 10 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Near-symmetric extraction preprint (left-to-solve-research release near-symmetric-extraction-v1).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/near_symmetric_extraction/NearSymmetry.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
