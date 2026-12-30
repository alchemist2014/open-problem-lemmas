# Sidon transversals of reflection pairs with a square-root gain outside the fiber

## What it says in plain words

For a finite integer set A: the half-fiber inequality (half_card), the Sidon half extraction at difference cap three (sidon_half_at_three), the failure at cap four (half_can_fail_at_four), and two scalar inequalities, survival (k*p^2 = 1/36 with p <= 1/84) and square_root (k >= 196).

## Status

Not submitted to Left to Solve. Lean lemmas of the preprint.

## What stays open

The exterior gain bound on a set (a Sidon set with at least sqrt(k)/14 exterior points) is derived in the written paper; only the scalar estimates are in Lean.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `ExteriorGain.lean`: 16 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Reflection-gain preprint (left-to-solve-research release reflection-gain-v1).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/reflection_gain/ExteriorGain.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
