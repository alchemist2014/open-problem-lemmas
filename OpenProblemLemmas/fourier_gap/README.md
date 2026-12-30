# Fourier gap: Lean parts of the paper

## What it says in plain words

The Lean files of the Fourier-gap paper: the dilate, parabola, repair, sieve, window and gap lemmas used in the paper's argument on shortfalls of pair sumsets and arithmetic-progression unions. CONDITIONAL in Repair.lean: the theorems unroll_sidon, row, rounded, cut_and_repair, arbitrary_targets and initial_run assume `seed : Perfect A v` (a cyclic planar difference set); existence is known when v = q^2 + q + 1 with q a prime power (Singer 1938) and open in general, so these four theorems are conditional on that hypothesis.

## Status

Not submitted to Left to Solve. Lean parts of the paper (Zenodo version 2: 10.5281/zenodo.25169535). Repair.lean: the six theorems unroll_sidon, row, rounded, cut_and_repair, arbitrary_targets and initial_run are CONDITIONAL on the hypothesis seed : Perfect A v (cyclic planar difference set; known for prime powers, open in general).

## What stays open

Optimality of the improved estimate; the paper states what remains open.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `Dilate.lean`: 5 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Parabola.lean`: 6 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Repair.lean`: 12 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Sieve.lean`: 4 theorem/lemma declarations; axioms [propext, Quot.sound, Classical.choice]
- `Window.lean`: 9 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Gap.lean`: 8 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Paper version 2 (Zenodo 10.5281/zenodo.25169535); version 1 (10.5281/zenodo.25169535 family); prior quantitative estimate 10.5281/zenodo.25168371. The paper README lists Cinna Davis's answer and Sarkozy-Sos Problem 6.1(a).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/fourier_gap/Dilate.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
