# A sharp parity threshold for projected powers in distinct modular subset sums

## What it says in plain words

Let n >= h >= 3, s odd, M = 2^(n-1) + s. For n-element sets in ZMod (2*M) whose subset sums are distinct modulo 2*M and which omit M, with a marked unit-scaled run, the file proves the sharp parity threshold and the supporting digit, pairing and projection lemmas.

## Status

Not submitted to Left to Solve. Lean theorem of the preprint.

## What stays open

The remaining cases of the projected-power question.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `MarkedPower.lean`: 102 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Last-marked-power preprint (left-to-solve-research release last-marked-power-v1).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/last_marked_power/MarkedPower.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
