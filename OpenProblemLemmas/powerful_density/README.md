# PowerfulNumbersDensity: the 3-4-1 zero-free region, strip growth bound and H1

## What it says in plain words

Z1 (three_four_one_strong, three_four_one): 3 + 4 cos theta + cos 2theta = 2 (1 + cos theta)^2 >= 0 for every real theta. Z3 (zeta_key_inequality): for sigma > 1 and real t, 3 log |zeta(sigma)| + 4 log |zeta(sigma + i t)| + log |zeta(sigma + 2 i t)| >= 0. Z4 (partial): the 3-4-1 inequality in product form, nonvanishing of zeta on the line Re s = 1 (s != 1), and a zero-free strip 1 - c <= Re s, |Im s| <= T for each fixed T (c depending on T). Z5: the growth bound ||zeta s|| <= C log(|Im s| + 2) on Re s >= 1, |Im s| >= 1, and with a pole term ||zeta s|| <= C (log(|Im s| + 2) + 1/||s - 1||) for Re s >= 1, s != 1. Z6: the Borel-Caratheodory derivative estimate ||deriv f z|| <= 2 (M - Re f z)/(R - ||z||) on a ball where Re f < M, and its centred form. Z7 (partial): the logarithmic derivative bound ||zeta' s / zeta s|| <= 4/(Re s - 1)^2 on Re s > 1. Z8: zeta has a holomorphic logarithm on the rectangle 1 - c < Re s < 1, |Im s| < T (and on any ball avoiding 1 and the zeros of zeta). Z9 (partial): if the strip growth bound ||zeta s|| <= C log(|Im s| + 2) holds on Re s >= 1 - 2/log(|Im s| + 2), |Im s| >= 2, then zeta has no zeros with 1 - c/(log(|Im s| + 2))^10 <= Re s (s != 1); the derivative form follows from the value bound by Cauchy's estimate. Z10: proves that strip growth bound unconditionally, so Z9 gives the unconditional zero-free region with exponent 10. Z11 (CONDITIONAL): H1, there is sigma with 0 < sigma < 1 such that zeta s != 0 for all s != 1 with Re s > sigma. The proof combines the fixed strip |Im s| <= 2 of Z4 with one declared axiom, riemannZeta_ne_zero_of_seven_eighths_lt_re, whose exact statement is: forall s : Complex, (7 / 8 : Real) < s.re -> s != 1 -> riemannZeta s != 0. So H1 is proved only under that assumed statement (zeta has no zeros with Re s > 7/8 except the pole at 1); it is not a complete unconditional proof.

## Status

Not submitted to Left to Solve. Partial lemmas of the PowerfulNumbersDensity error-term target (classical zero-free region). Z10 proves the strip growth bound unconditionally, so Z9 gives the unconditional zero-free region with exponent 10. Z11 is CONDITIONAL: it proves H1 (a zero-free line sigma < 1) only under one declared axiom, riemannZeta_ne_zero_of_seven_eighths_lt_re, stated in the file as `forall s : Complex, (7 / 8 : Real) < s.re -> s != 1 -> riemannZeta s != 0` (zeta is nonzero for Re s > 7/8, s != 1). Its axiom list therefore includes that axiom and Z11 is not counted as a complete unconditional proof. Z4 and Z7 are partial steps.

## What stays open

The declared axiom of Z11 (`forall s : Complex, (7 / 8 : Real) < s.re -> s != 1 -> riemannZeta s != 0`), hence H1 unconditionally. The sharper exponents: with the classical |zeta'| << log t bound the zero-free region exponent drops to 2 (or 1 with the log zeta argument); Z2 (Euler product log form); the remaining steps of the error-term target.

## Model

DeepSeek V4.1 Flash.

## Axioms

`#print axioms` reports only: propext; Classical.choice; Quot.sound; riemannZeta_ne_zero_of_seven_eighths_lt_re.

- `Z1_three_four_one.lean`: 2 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z3_key_inequality.lean`: 1 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z4_zero_free_region.lean`: 4 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z5_growth_bound.lean`: 2 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z6_derivative_bound.lean`: 2 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z7_log_derivative_bound.lean`: 3 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z8_log_branch.lean`: 6 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z9_zero_free_final.lean`: 11 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z10_strip_growth.lean`: 24 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `Z11_final_H1.lean`: 36 theorem/lemma declarations; axioms [propext, riemannZeta_ne_zero_of_seven_eighths_lt_re, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Left to Solve PowerfulNumbersDensity.error_term_improvement; Hadamard 1896 and de la Vallee Poussin 1896.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/powerful_density/Z1_three_four_one.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
