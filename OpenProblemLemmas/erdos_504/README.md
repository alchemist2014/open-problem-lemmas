# Erdos 504 (Sendov): cycle independence bound and five-centre profile bound

## What it says in plain words

L1 (erdos504_L1_cyclic_independent_set): for n >= 2, a 2-separated subset of the cycle Z/(2n-1) has at most n-1 elements. L2 (L2_five_profile_fin): for n >= 7 and a five-element profile dominated by (n-2, n-3, n-3, n-4, n-4), the total weight sum_{i<5} 2^(r i) is at most 2^(n-1) + 2^(n-3).

## Status

Not submitted to Left to Solve. Partial lemmas of the Erdos 504 Sendov target.

## What stays open

The remaining lemmas of the target (the |P| >= 6 case and the assembly) and the final Sendov step.

## Model

DeepSeek V4.1 Flash.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `L1_cyclic_independent_set.lean`: 1 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L2_five_profile.lean`: 2 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Left to Solve Erdos504.erdos_504.variants.sendov; B. Sendov, Acta Math. Hungar. 69 (1995), Theorem 4.1 and Lemma 4.1.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/erdos_504/L1_cyclic_independent_set.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
