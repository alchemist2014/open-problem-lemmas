# Gao and Huang coefficients: nonnegativity of ordinary coefficients

## What it says in plain words

For the polynomials (h+1)(x+h) products studied by Gao and Huang, the ordinary coefficients of the normalized walk polynomial satisfy 0 <= (-1)^((m-k)/2+j) * coeff_j for all m, k, j, and the walk support and reflection identities hold.

## Status

Not submitted to Left to Solve. Partial result and refinement of a known walk enumeration.

## What stays open

Priority of the coefficient-sign statement is unconfirmed; the fixed-k generating function was derived earlier.

## Model

OpenAI Codex (Kimi K3.1 Pro supplied the earlier local derivation of the fixed-k generating function).

## Axioms

`#print axioms` reports only: propext; Quot.sound; Classical.choice.

- `GaoHuang.lean`: 10 theorem/lemma declarations; axioms [propext, Quot.sound, Classical.choice]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Gao and Huang's walk enumeration; the powers of tangent and secant and their permutation interpretations are established objects.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/gao_huang/GaoHuang.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
