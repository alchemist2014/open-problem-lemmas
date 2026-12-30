# Bounded unions of progressions and prime dilates (v8 Lean parts)

## What it says in plain words

The Lean parts of the paper: bounded unions of arithmetic progressions cannot approximate nearly maximal sums of prime dilates. They cover order inversion, periodicity, the mass argument, step ratios, packing, profile, ray, slack and transition bounds.

## Status

Not submitted to Left to Solve. Lean parts of the paper (v8).

## What stays open

Ten undecided pairs among 2 <= P < Q <= 256; the paper lists them.

## Model

OpenAI Codex (GPT-6).

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `Atom.lean`: 7 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Boundary.lean`: 4 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Capture.lean`: 5 theorem/lemma declarations; axioms [propext, Quot.sound, Classical.choice]
- `Column.lean`: 4 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Corners.lean`: 3 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Inverse.lean`: 4 theorem/lemma declarations; axioms [propext, Quot.sound, Classical.choice]
- `MassLimit.lean`: 5 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Orders.lean`: 3 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Packing.lean`: 8 theorem/lemma declarations; axioms [propext, Quot.sound, Classical.choice]
- `Profile.lean`: 7 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Ray.lean`: 9 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Slack.lean`: 7 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Transition.lean`: 7 theorem/lemma declarations; axioms [propext, Quot.sound, Classical.choice]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

The paper (v8); Left to Solve problem proposal PR 278243.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/prime_rectangle_blocks/Atom.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
