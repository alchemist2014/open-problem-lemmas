# Sidon transversals of reflection pairs with a square-root gain outside the fiber

## What it says in plain words

For a finite integer set A in which each positive difference occurs at most twice, the file proves the half-fiber inequality, the Sidon half extraction at difference cap three, the failure at cap four, and the exterior gain bound with its survival and square-root estimates.

## Status

Not submitted to Left to Solve. Lean lemmas of the preprint.

## What stays open

The full extraction statement outside the formal lemmas.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `ExteriorGain.lean`: 16 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Sources and earlier work

Reflection-gain preprint (left-to-solve-research release reflection-gain-v1).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/reflection_gain/ExteriorGain.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
