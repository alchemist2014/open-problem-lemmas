# Erdos 142: diagonal values of maxCard and a failed reversed bound

## What it says in plain words

For the largest size maxCard k n of a subset of {1, ..., n} free of k-term arithmetic progressions: maxCard k n = n when n < k, maxCard n n = n - 1 for n >= 2, and the reversed inequality (maxCard k N <= maxCard 3 N for all k >= 4) fails.

## Status

Not submitted to Left to Solve. Partial results.

## What stays open

The general Erdos 142 bound and the remaining cases.

## Model

OpenAI Codex.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `Erdos142Diagonal.lean`: 6 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Left to Solve Erdos142.erdos_142; the diagonal file recovers the reversed-inequality counterexample identified in earlier public reviews (issues 106755 and 90409). The AP definitions are copied from FormalConjecturesForMathlib (Apache-2.0) so the file compiles against Mathlib alone.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/erdos_142/Erdos142Diagonal.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
