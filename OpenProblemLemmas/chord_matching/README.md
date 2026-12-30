# Chord matching: graph excess and random permutation sampling

## What it says in plain words

Graph lemmas: the change of edge excess under graph inclusion, how many new edges a connected induced set needs to pass the excess threshold, and that the minimum number of edge deletions making a connected graph acyclic is |E| - |V| + 1. Sampling lemmas: exact and power-bound counts for the probability that a random permutation maps k fixed vertices into a set T.

## Status

Not submitted to Left to Solve. Supplementary lemmas.

## What stays open

The existence of the graphs in the fixed-proportion extension, including the probabilistic construction and induction, remains written mathematics.

## Model

OpenAI Codex.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `ChordMatchingExcess.lean`: 5 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `ChordMatchingSampling.lean`: 3 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Left to Solve chord-matching problem; Phal and Gemini are credited for the earlier disproof and construction.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/chord_matching/ChordMatchingExcess.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
