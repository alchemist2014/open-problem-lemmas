# An upper bound for the density of quasi-Sidon sets: deficit transfer

## What it says in plain words

A kernel row of mass at most one converts excess above a baseline into a uniform bound; the file proves the finite smoothing inequality, the ordered and diagonal excess identities, and the convolution bound from an unordered deficit.

## Status

Not submitted to Left to Solve. Lean part of the paper; also in left-to-solve-research additive/quasi-sidon-density.

## What stays open

The sharp constant and the general quasi-Sidon bound.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `QuasiSidonDeficitTransfer.lean`: 5 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Quasi-Sidon density paper.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/quasi_sidon_density/QuasiSidonDeficitTransfer.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
