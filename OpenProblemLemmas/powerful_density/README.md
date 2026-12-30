# PowerfulNumbersDensity: 3-4-1 identities for the zero-free region

## What it says in plain words

Z1 (three_four_one_strong, three_four_one): 3 + 4 cos theta + cos 2theta = 2 (1 + cos theta)^2 >= 0 for every real theta. Z3 (zeta_key_inequality): for sigma > 1 and real t, 3 log |zeta(sigma)| + 4 log |zeta(sigma + i t)| + log |zeta(sigma + 2 i t)| >= 0.

## Status

Not submitted to Left to Solve. Partial lemmas of the PowerfulNumbersDensity error-term target (classical zero-free region).

## What stays open

Z2 (Euler product log form), Z4 (zero-free region), Z5 (final H1) and the remaining steps.

## Model

DeepSeek V4.1 Flash.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `Z1_three_four_one.lean`: 2 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z3_key_inequality.lean`: 1 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Left to Solve PowerfulNumbersDensity.error_term_improvement; Hadamard 1896 and de la Vallee Poussin 1896.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/powerful_density/Z1_three_four_one.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
