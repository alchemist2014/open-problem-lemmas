# Erdos 950 (de Bruijn-Erdos-Turan second moment): bounds L1 to L6

## What it says in plain words

Exact statements of the six files: L1 (erdos950_L1_diagonal): for every x, sum_{n<x} sum_{p<n, p prime} 1/(n-p)^2 <= 2 * pi(x) (the O(pi(x)) form; the step to o(x) uses the prime number theorem outside Lean). L2 (partial_fraction): 1/((n-p)(n-q)) = (1/(q-p))*(1/(n-q) - 1/(n-p)) for p < q < n. L3 (mertens_sum_le): there is C > 0 with sum_{p<x} 1/p <= C * log log x for all x >= 16 (an explicit O(log log x) bound, the form the target needs). L4 (erdos950_L4_bound): there is C > 0 with sum_{p<q<x} 1/(q-p) <= C * x for all x >= 16 (only the O(x) upper bound). L5: L5_upper_linear gives sum_{q<x, q prime} q/((x-q+1) log q) <= C * x for x >= 16 (the O(x) upper bound), and L5_lemma1_of_shortInterval proves the o(x) form conditional on ShortIntervalPrimeBound (the Brun-Titchmarsh short-interval prime bound, stated in the file). L6 (L6_upper, L6_isBigO): sum_{p<q<x} log(q-p)/(q-p) <= C0 * x * (1 + log x) for x >= 16, hence O(x log x) (only the upper bound).

## Status

Not submitted to Left to Solve. Partial results: L1, L2 and L3 give the bounds the target needs; L4, L5 and L6 are weaker than their target forms (see What stays open).

## What stays open

L4 as o(x) (needs the Brun-Titchmarsh interval bound / Selberg sieve; the file names the missing lemma). L5 as an unconditional o(x) (proved conditional on ShortIntervalPrimeBound, which is not proved here). L6 as the asymptotic x/2 (needs the prime number theorem theta(x) ~ x applied by partial summation; the file proves only O(x log x)). The final lemmas L7 and L8 (the second-moment conclusion).

## Model

DeepSeek V4.1 Flash.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound.

- `L1_diagonal.lean`: 4 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L2_partial_fraction.lean`: 1 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L3_mertens.lean`: 9 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L4_lemma2.lean`: 8 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L5_lemma1.lean`: 18 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6_lemma3.lean`: 8 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Left to Solve Erdos950.erdos_950.variants.debruijn_erdos_turan; O. Gorodetsky, MathOverflow answer 508491 (2025); de Bruijn-Erdos-Turan.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/erdos_950/L1_diagonal.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
