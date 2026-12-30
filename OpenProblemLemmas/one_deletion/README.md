# When one deletion fails for generalized Sidon sets

## What it says in plain words

For a sum s with g+1 unordered representations (diagonals counted once), k marks without a partner and every positive difference occurring at most b = 2g+1-k times, the file proves the structure and counting lemmas that lead to the paper's criterion for how many marks must be deleted.

## Status

Not submitted to Left to Solve. Lean parts of the paper: cap_two (b = 2) and the listed lemmas; the full upper bound, counts, rational classification, infinite construction and span estimates use written arguments.

## What stays open

The paper's open cases.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `OneDeletion.lean`: 29 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

One-deletion paper.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/one_deletion/OneDeletion.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
