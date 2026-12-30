# The largest antiprimitive coset leaders in even degree: counterexample

## What it says in plain words

Exact values for small cases and a counterexample to the proposed third leader (the proposed residue is not a leader at degree 4), with the odd and even degree-24 values.

## Status

Not submitted to Left to Solve. Lean part of the paper.

## What stays open

The odd and even degree lists beyond the proved cases.

## Model

OpenAI Codex (GPT-6 family).

## Axioms

`#print axioms` reports only: propext.

- `Counterexample.lean`: 3 theorem/lemma declarations; axioms [propext]

## Sources and earlier work

Antiprimitive coset leaders paper.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/antiprimitive_coset_leaders/Counterexample.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
