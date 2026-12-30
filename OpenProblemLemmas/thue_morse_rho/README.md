# Thue-Morse reduced abelian complexity: sign, closed form, recursion, unboundedness

## What it says in plain words

For the reduced abelian complexity rho of the Thue-Morse word: rho(4n+2) - rho(4n) = (hi n mod 2) - (lo n mod 2) for an explicit recursion (lo, hi); rho has a closed form and a recursion at 4n; and rho is unbounded.

## Status

Not submitted to Left to Solve. Proves in Lean the sign question left open by Campbell-Currie-Rampersad (arXiv:2509.16034); the sibling repository thue-morse-reduced-abelian-sign notes earlier Ideosphere work with the same statements, so the Lean development is the addition.

## What stays open

The 2-regularity argument and the discussion of earlier work are written mathematics.

## Model

Claude Opus 5.5 (claude-opus-5-5), directed by alchemist2014.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `ThueMorseRho.lean`: 46 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Campbell, Currie, Rampersad, arXiv:2509.16034, equation (11). Earlier Ideosphere work is noted in the sibling repository thue-morse-reduced-abelian-sign.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/thue_morse_rho/ThueMorseRho.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
