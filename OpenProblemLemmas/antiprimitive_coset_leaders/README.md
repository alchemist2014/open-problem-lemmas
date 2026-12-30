# The largest antiprimitive coset leaders in even degree: counterexample

## What it says in plain words

Exact values for small cases, a counterexample to the proposed third leader at (q, m) = (4, 12) (the proposed residue is not a leader), and at degree 24 two further non-leaders (q = 3 and q = 4).

## Status

Not submitted to Left to Solve. Lean part of the paper.

## What stays open

The odd and even degree lists beyond the proved cases.

## Model

OpenAI Codex (GPT-6 family).

## Axioms

`#print axioms` reports only: propext.

- `Counterexample.lean`: 3 theorem/lemma declarations; axioms [propext]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Antiprimitive coset leaders paper.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/antiprimitive_coset_leaders/Counterexample.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
