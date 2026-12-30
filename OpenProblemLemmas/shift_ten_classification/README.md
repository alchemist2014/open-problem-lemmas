# Distinct subset sums modulo 2^n + 10 (shift ten)

## What it says in plain words

Lean files for the shift-ten case of the even-shift question: the sharp spacing threshold 2r for slack five, parity pairing for odd M (every subset-sum fiber modulo M has even size iff a coin equals M), and narrow rigidity.

## Status

Not submitted to Left to Solve. Lean parts of the shift-ten preprint.

## What stays open

Remaining cases of the even-shift question; the paper states them.

## Model

OpenAI Codex.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `RankParity.lean`: 8 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `EvenSubsetStarts.lean`: 23 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Deletion.lean`: 13 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `GapEquality.lean`: 7 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `ShiftTenSharp.lean`: 47 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `PairedProjection.lean`: 7 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `NarrowRigidity.lean`: 26 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

The shift-ten preprint; Cambie, Gao, Kim and Liu, arXiv:2308.03748, Section 7.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/shift_ten_classification/RankParity.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
