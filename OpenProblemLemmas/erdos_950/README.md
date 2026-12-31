# Erdos 950 (de Bruijn-Erdos-Turan second moment): L1 to L6 with unconditional o(x) bounds for L4 and L5 and a Lean proof of the prime number theorem

## What it says in plain words

L1 (erdos950_L1_diagonal): for every x, sum_{n<x} sum_{p<n, p prime} 1/(n-p)^2 <= 2 * pi(x). L2 (partial_fraction): 1/((n-p)(n-q)) = (1/(q-p))*(1/(n-q) - 1/(n-p)) for p < q < n. L3 (mertens_sum_le): there is C > 0 with sum_{p<x} 1/p <= C * log log x for all x >= 16. L4 (erdos950_L4_bound): there is C > 0 with sum_{p<q<x} 1/(q-p) <= C * x for all x >= 16. L4b (erdos950_L4_ox, erdos950_L4_ox_sum): the unconditional o(x) form, for every eps > 0 and all large x, sum_{p<q<x} 1/(q-p) <= eps * x, proved from an elementary Brun-Titchmarsh interval bound (Mathlib's Nat.primeCounting_add_le) and a lower Mertens bound, with the explicit rate C * x / (log log x)^0.6. L5: L5_upper_linear gives sum_{q<x, q prime} q/((x-q+1) log q) <= C * x for x >= 16; L5_lemma1_of_shortInterval proves o(x) conditional on ShortIntervalPrimeBound; L5b (L5b_lemma1_ox) proves the unconditional o(x) form of Lemma 1 (the file bundles L4b with the new argument). L6 (L6_upper, L6_isBigO): sum_{p<q<x} log(q-p)/(q-p) <= C0 * x * (1 + log x) for x >= 16. L6pnt_theta: a self-contained Mathlib-only proof of the prime number theorem in theta form (chebyshev_asymptotic: theta ~ id; theta_div_tendsto: theta x / x -> 1; also WeakPNT, WeakPNT' and WeakPNT'' for psi; 172 lemmas and theorems). L6c: the double integral I left after the two log-replacement steps satisfies |I x - x/2| <= 4000 + 200 x / log x for x >= 33, so I x / x -> 1/2, and the L6 asymptotic L6Sum x / x -> 1/2 follows conditional on PNTReplacement (L6Sum x - I x = o(x)). L6d: PNTReplacement follows from InnerReplacement together with theta ~ id (proved in L6pnt_theta), and from InnerReplacement together with ThetaRate (ThetaRate implies theta ~ id). L6e: the unconditional zero-free region 1 - c/(log(|Im s| + 2))^10 <= Re s implies zeta s != 0 (from Z9 and Z10 of powerful_density), and the theta rate |theta x - x| <= C x exp(-c (log x)^a) with a = 1/11 (and 1/20) follows conditional on ExplicitFormulaBound (the truncated explicit formula for psi); the exact exponent 1/10 follows if the zero-free region has exponent 9. L6f: |InnerSum q - J q| <= C (log q)^2 for q >= 32 unconditionally; the uniform O(1) bound InnerReplacement is not proved. L6g: the zeros of zeta with 0 < Re < 1 and |Im| <= T form a finite set, the dyadic bound N(T) = O(T log T) implies sum_{|gamma| <= T} 1/|rho| << (log T)^2 in full, and ExplicitFormulaBound follows from ZeroCountBound and PerronTruncationBound. L6h: the short-interval prime error against the Riemann sum and against the integral is at most 2t (not the target 1 + log t bound ShortIntervalPrimeError). L6j (residue_at_simple_zero, residue_at_one, rect_one_div, integral_kernelIntegrand_eq, boundary_kernel_eq): at a simple zero rho of zeta (rho != 0, 1) the integrand -(zeta'/zeta)(s) x^s / s has residue -x^rho/rho, and at s = 1 it has residue x; the boundary integral of 1/s around the rectangle [a, b] x [-T, T] (a < 0 < b, 0 < T) is 2 pi i, and so is the boundary integral of the kernel integrand y^s/s (kernelG y s = (y^s - 1)/s has boundary integral 0); kernelIntegrand y s = kernelG y s + 1/s for s != 0.

## Status

Not submitted to Left to Solve. L4 and L5 now have unconditional o(x) proofs (L4b, L5b), and L6pnt_theta is a complete proof of the prime number theorem theta ~ id. Partial results: L1, L2 and L3 give the bounds the target needs; L6 (the original file) proves only O(x log x); L6c, L6d, L6e, L6f, L6g and L6h are partial and each names the analytic input it still assumes (PNTReplacement, InnerReplacement, ShortIntervalPrimeError, ExplicitFormulaBound, ZeroCountBound, PerronTruncationBound). CONDITIONAL: L6_asymptotic_of_PNTReplacement and L6_epsilon_form (L6c) assume PNTReplacement, and PNTReplacement_of_inner and PNTReplacement_of_inner_of_ThetaRate (L6d) assume InnerReplacement; both hypotheses are open (not proved here and not named literature theorems). L6j is partial: it proves the two residues, the 1/s rectangle integral and the boundary integral of the kernel integrand; the truncated Perron kernel estimates perron_kernel_gt and perron_kernel_lt named in its docstring are not yet in Lean.

## What stays open

L6 as the asymptotic x/2 unconditionally: the named missing inputs are InnerReplacement (L6f, O(1) inner prime-to-integral replacement), ShortIntervalPrimeError (L6h, O(1 + log t) short-interval prime error), ZeroCountBound and PerronTruncationBound (L6g, zero count and truncated explicit formula), and ExplicitFormulaBound (used in L6e for the theta rate with exponent 1/11; exponent 1/10 needs a zero-free region with exponent 9). The final lemmas L7 and L8 (the second-moment conclusion).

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
- `L4b_lemma2_ox.lean`: 26 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L5b_lemma1_ox.lean`: 48 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6pnt_theta.lean`: 172 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6c_lemma3_asymptotic.lean`: 33 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6d_pnt_replacement.lean`: 46 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6e_theta_rate.lean`: 50 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6f_inner_replacement.lean`: 13 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6g_explicit_formula.lean`: 11 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6h_short_interval.lean`: 12 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]
- `L6j_perron.lean`: 18 theorem/lemma declarations; axioms [propext, Classical.choice, Quot.sound]

## Authorship

Research directed by Jamar Johnson (ORCID 0009-0006-2122-6991). The Lean files were written by the model named under Model.

## Sources and earlier work

Left to Solve Erdos950.erdos_950.variants.debruijn_erdos_turan; O. Gorodetsky, MathOverflow answer 508499 on question 508491 (2025); de Bruijn-Erdos-Turan. L6j: the two residue statements are classical (Davenport, Multiplicative Number Theory, Ch. 17; Montgomery-Vaughan, Multiplicative Number Theory I, Ch. 12, Theorem 12.5) and use Mathlib's riemannZeta_residue_one and AnalyticAt.tendsto_mul_logDeriv_simple_zero; the truncated Perron kernel bound named in its docstring is already formalized in jrgochan/prime (The Cathedral, proofs/Cathedral/Perron/KernelBound.lean) and in the Left to Solve oeis-a051233 proof.

## How to check it

From the repository root (Lean toolchain and Mathlib as in `lean-toolchain` and `lakefile.toml`):

```
lake env lean OpenProblemLemmas/erdos_950/L1_diagonal.lean
```

For the axiom report of a theorem, append `#print axioms <name>` to a copy of the file and run the same command.
