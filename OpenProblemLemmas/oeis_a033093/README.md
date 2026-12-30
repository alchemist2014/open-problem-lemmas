# OEIS A033093: finite classification of the value-one case

## What it says in plain words

Let a(n) be the total number of zero digits of n written in bases 2, ..., n+1. If every k in [5, K] coprime to 6 satisfies a(2^k - 1) >= 2, then for 1 <= n < 2^(K+1) - 1 one has a(n) = 1 exactly for n = 2, 3, 7. The companion computation checks the hypothesis for K = 10^22.

## Status

Not submitted to Left to Solve. Partial result: CONDITIONAL. The theorems finite_classification, classification_from_coprime_check, classification_from_mersenne and classification_from_ternary_check assume the hypothesis `check : ∀ k : ℕ, 5 ≤ k → k ≤ K → Nat.Coprime k 6 → 2 ≤ a (2 ^ k - 1)`, a finite check that is not proved in the Lean file (a companion computation covers K = 10^22).

## What stays open

The growth question a(n) -> infinity and the classification above 2^(10^22+1) - 1.

## Model

OpenAI Codex.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `A033093.lean`: 10 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

OEIS A033093; Left to Solve oeis-a033093. Earlier work: Robert Saye (arXiv:2202.13256) verified the ternary-zero conjecture through exponent 2*3^45; @AndrewG179's PR 120427 gives the all-integer classification.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/oeis_a033093/A033093.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
