# Erdos 950 (de Bruijn-Erdos-Turan second moment): helper lemmas L1 to L6

## What it says in plain words

Helper lemmas for the Erdos 950 target: the diagonal bound sum_{n<x} sum_{p<n} (n-p)^{-2} <= 2 pi(x) (L1), the partial fraction identity (L2), an explicit O(log log x) bound for sum_{p<x} 1/p (L3), the Lemma 2 and Lemma 1 bounds (L4, L5), and the Lemma 3 bound (L6).

## Status

Not submitted to Left to Solve; helper lemmas of the Left to Solve chat's Erdos 950 work.

## What stays open

The remaining lemmas L7 and L8 of the blueprint (the final second-moment conclusion).

## Model

DeepSeek V4.1 Flash (the Left to Solve chat's helper lemmas).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `L1_diagonal.lean`: 4 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L2_partial_fraction.lean`: 1 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L3_mertens.lean`: 9 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L4_lemma2.lean`: 8 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L5_lemma1.lean`: 9 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6_lemma3.lean`: 8 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Sources and earlier work

Left to Solve Erdos950.erdos_950.variants.debruijn_erdos_turan; blueprint in the lts-projects folder; O. Gorodetsky, MathOverflow answer 508491 (2025).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/erdos_950/L1_diagonal.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
