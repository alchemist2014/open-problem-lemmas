# Unique pair sums in bounded sumsets of smooth numbers: four-slot rigidity

## What it says in plain words

Four-slot parity rigidity: a symmetric two-variable parity table with the four-slot condition has rigid series and offset expansions, the Lean part of the bounded-digit singleton sums paper.

## Status

Not submitted to Left to Solve. Lean part of the paper.

## What stays open

The general case; see the paper.

## Model

OpenAI Codex.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `FourSlots.lean`: 3 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Sources and earlier work

Bounded-digit singleton sums paper v2.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/bounded_digit_singleton_sums/FourSlots.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
