# When nearly maximal weighted sumsets fill arithmetic progressions (v2 Lean parts)

## What it says in plain words

Lean parts of the weighted-blocks paper: the prefix recurrence and the splice argument (mass and divisibility contradiction for duplicating a unit entry in a profile that is a sum of translates).

## Status

Not submitted to Left to Solve. Lean parts of the paper (v2).

## What stays open

Sufficiency of the ratio condition for arbitrary higher-rank multiplicative groups.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `Prefix.lean`: 5 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Splice.lean`: 8 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Weighted-blocks paper v2 (Zenodo 10.5281/zenodo.25138700); version 1: 10.5281/zenodo.25138700 family.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/weighted_blocks/Prefix.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
