# Open problem lemmas

This repository collects checked Lean 4 lemmas from the project's work on open problems, each with a README stating what it says in plain words, its status, what stays open, the model that wrote it, the axioms, and the sources.

A partial result is called partial. Files that are not in this repository are listed with their reason in the project's candidate inventory.

## Lemmas

| folder | files | what is proved | status |
|---|---|---|---|
| [erdos_950](OpenProblemLemmas/erdos_950) | 6 | Erdos 950 (de Bruijn-Erdos-Turan second moment): helper lemmas L1 to L6 | Not submitted to Left to Solve; helper lemmas of the Left to Solve chat's Erdos 950 work |
| [wp_hodge_conjecture](OpenProblemLemmas/wp_hodge_conjecture) | 3 | Steps of a reduction of the rational Hodge conjecture (H1, H2, H3) | Checker accepted (project checker: kernel accepted; axioms propext, Classical |
| [oeis_a033093](OpenProblemLemmas/oeis_a033093) | 1 | OEIS A033093: finite classification of the value-one case | Not submitted to Left to Solve |
| [oeis_a113010](OpenProblemLemmas/oeis_a113010) | 1 | OEIS A113010: fixed points of length raised to digit sum | Not submitted to Left to Solve |
| [gao_huang](OpenProblemLemmas/gao_huang) | 1 | Gao and Huang coefficients: nonnegativity of ordinary coefficients | Not submitted to Left to Solve |
| [chord_matching](OpenProblemLemmas/chord_matching) | 2 | Chord matching: graph excess and random permutation sampling | Not submitted to Left to Solve |
| [erdos_142](OpenProblemLemmas/erdos_142) | 1 | Erdos 142: diagonal values of maxCard and a failed reversed bound | Not submitted to Left to Solve |
| [manhattan_box](OpenProblemLemmas/manhattan_box) | 1 | Manhattan box: label-change and same-side loss bounds | Not submitted to Left to Solve |
| [thue_morse_rho](OpenProblemLemmas/thue_morse_rho) | 1 | Thue-Morse reduced abelian complexity: sign, closed form, recursion, unboundedness | Not submitted to Left to Solve |
| [fourier_gap](OpenProblemLemmas/fourier_gap) | 6 | Fourier gap: Lean parts of the paper | Not submitted to Left to Solve |
| [prime_rectangle_blocks](OpenProblemLemmas/prime_rectangle_blocks) | 13 | Bounded unions of progressions and prime dilates (v8 Lean parts) | Not submitted to Left to Solve |
| [shift_ten_classification](OpenProblemLemmas/shift_ten_classification) | 7 | Distinct subset sums modulo 2^n + 10 (shift ten) | Not submitted to Left to Solve |
| [deletion_counts](OpenProblemLemmas/deletion_counts) | 6 | Counting one-deletion obstructions for generalized Sidon sets (v4 Lean parts) | Not submitted to Left to Solve |
| [grid_step_laws](OpenProblemLemmas/grid_step_laws) | 3 | Grid step densities for sums of dilates of one probability law (v3 Lean parts) | Not submitted to Left to Solve |
| [weighted_blocks](OpenProblemLemmas/weighted_blocks) | 2 | When nearly maximal weighted sumsets fill arithmetic progressions (v2 Lean parts) | Not submitted to Left to Solve |
| [four_sum_exclusion](OpenProblemLemmas/four_sum_exclusion) | 1 | A sharp one-deletion criterion for generalized Sidon sets: affine and primitive reductions | Not submitted to Left to Solve |
| [one_deletion](OpenProblemLemmas/one_deletion) | 1 | When one deletion fails for generalized Sidon sets | Not submitted to Left to Solve |
| [near_symmetric_extraction](OpenProblemLemmas/near_symmetric_extraction) | 1 | Optimal generalized Sidon subsets of nearly symmetric integer sets | Not submitted to Left to Solve |
| [reflection_gain](OpenProblemLemmas/reflection_gain) | 1 | Sidon transversals of reflection pairs with a square-root gain outside the fiber | Not submitted to Left to Solve |
| [symmetric_extraction](OpenProblemLemmas/symmetric_extraction) | 1 | A sharp difference threshold for generalized Sidon subsets of symmetric sets | Not submitted to Left to Solve |
| [last_marked_power](OpenProblemLemmas/last_marked_power) | 1 | A sharp parity threshold for projected powers in distinct modular subset sums | Not submitted to Left to Solve |
| [bounded_digit_singleton_sums](OpenProblemLemmas/bounded_digit_singleton_sums) | 1 | Unique pair sums in bounded sumsets of smooth numbers: four-slot rigidity | Not submitted to Left to Solve |
| [quasi_sidon_density](OpenProblemLemmas/quasi_sidon_density) | 1 | An upper bound for the density of quasi-Sidon sets: deficit transfer | Not submitted to Left to Solve |
| [antiprimitive_coset_leaders](OpenProblemLemmas/antiprimitive_coset_leaders) | 1 | The largest antiprimitive coset leaders in even degree: counterexample | Not submitted to Left to Solve |
| [almost_distinct_modular](OpenProblemLemmas/almost_distinct_modular) | 1 | Almost distinct modular subset sums: carry lemmas | Not submitted to Left to Solve |

## How to install

```toml
[[require]]
name = "open_problem_lemmas"
git = "https://github.com/alchemist2014/open-problem-lemmas"
rev = "v1.0.0"
```

or add the folder to your `lakefile.toml` and import a module such as `OpenProblemLemmas.wp_hodge_conjecture.H1`.
The package requires Mathlib at the revision pinned in `lakefile.toml` (Lean 4.33.1, Mathlib v4.33.1).

## How to cite

Use `CITATION.cff` (Jamar Johnson, ORCID 0009-0006-2122-6991). Release v1.0.0 is archived at Zenodo (see the release page for the DOI).

## License

Apache-2.0. Individual files keep the credit lines in their headers.

## Disclosure

The Lean files were written by AI systems named in each folder README under the project director's direction. Correctness rests on the Lean kernel check, not on the model.
