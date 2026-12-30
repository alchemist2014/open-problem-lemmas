# OEIS A113010: fixed points of length raised to digit sum

## What it says in plain words

For a number with fewer than 10 decimal digits, a(n) = n only for n = 1 and n = 32. In general a fixed point other than 1 and 32 exists exactly when some length d >= 10 gives d^c a number with d digits and digit sum c, where c = floor(log_d(10^d - 1)).

## Status

Not submitted to Left to Solve. Partial result: lengths below 10 are settled; the question is reduced to a finite check for each length d >= 10.

## What stays open

Whether some length d >= 10 has a fixed point (no witness was found up to d = 28326).

## Model

OpenAI Codex.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `A113010.lean`: 5 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

OEIS A113010; Left to Solve OeisA113010.conjecture. Earlier work: Chai Wah Wu (10^1000, 2019); @rleshner (10^5 digits) and @jknollm (two million digits) on the Left to Solve desk.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/oeis_a113010/A113010.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
