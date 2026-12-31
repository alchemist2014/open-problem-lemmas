# Almost distinct modular subset sums: carry lemmas

## What it says in plain words

Carry lemmas for the modular subset-sum paper: fiber loss identities, the finite map loss bound, the carry telescoping identity and the cleared carry estimate.

## Status

Not submitted to Left to Solve. Four subsidiary lemmas; the full theorems have written proofs.

## What stays open

The sharp asymptotic and the remaining modular question; see the paper.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `CarryLemmas.lean`: 4 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Almost-distinct-modular paper (paper.tex, AI-use statement there). The paper is continued by the combined article [Radius and enumeration of modular subset-sum sets near powers of two, arXiv:2612.47194](https://arxiv.org/abs/2612.47194) [math.CO] (Zenodo 10.5281/zenodo.25733837).

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/almost_distinct_modular/CarryLemmas.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
