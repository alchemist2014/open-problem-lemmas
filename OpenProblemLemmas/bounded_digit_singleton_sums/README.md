# Unique pair sums in bounded sumsets of smooth numbers: four-slot rigidity

## What it says in plain words

Four-slot parity rigidity: the four-slot condition on a two-variable parity table forces zero diagonal and symmetry (fourSlotRigidity); the series and offset versions give the corresponding coefficient and matching facts.

## Status

Not submitted to Left to Solve. Lean part of the paper.

## What stays open

The general case; see the paper.

## Model

OpenAI Codex.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `FourSlots.lean`: 3 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Bounded-digit singleton sums paper v2.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/bounded_digit_singleton_sums/FourSlots.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
