# Open problem lemmas

Library page: https://alchemist2014.github.io/lemmas.html (research page: https://alchemist2014.github.io/research.html; Zenodo archive: https://doi.org/10.5281/zenodo.25818720, version 1.3.0)
Theorem dataset (one row per theorem in INDEX.md, with its assumptions and status): https://huggingface.co/datasets/jamarjohnson/open-problem-lemmas-theorems

This repository collects checked Lean 4 lemmas from the project's work on open problems, each with a README stating what it says in plain words, its status, what stays open, the model that wrote it, the axioms, and the sources. It has 28 problem folders and 89 Lean files.

A partial result is called partial. Each folder README states the result in plain words, its status, what stays open, the model, the axioms and the sources. An index by subject, with each main theorem in plain words, its Lean name and a copyable import line, is in [INDEX.md](INDEX.md).

**Correction note (v1.2.1).** Z11_final_H1.lean in powerful_density has been withdrawn. It added its assumption through a custom command, so the word axiom never appeared in the file, and it called the assumption a classical external result. That assumption is not a known theorem: no zero-free strip of fixed width for the zeta function is known, and H1 is an open problem. The file proved nothing new, and no other file uses it. All other files are unchanged.

## Lemmas

| folder | files | what is proved | status |
|---|---|---|---|
| [erdos_950](OpenProblemLemmas/erdos_950) | 16 | Erdos 950 (de Bruijn-Erdos-Turan second moment): L1 to L6 with unconditional o(x) bounds for L4 and L5 and a Lean proof of the prime number theorem | Partial: L4 and L5 unconditional o(x), L6pnt_theta proves theta ~ id, L6 partial (named inputs); L6j residue and kernel identities; not submitted to Left to Solve |
| [erdos_827](OpenProblemLemmas/erdos_827) | 4 | Erdos 827 (Martinez-Roldan-Pensado, n_5 <= 37): four partial steps P1 to P4 | Partial steps P1 to P4 of n_5 <= 37; P3 conditional on H1 to H4, X.card = 37 and InGeneralPosition X (exists_rainbow_four on the H5 block); P4 conditional on H1 to H5 and htwo; not submitted to Left to Solve |
| [oeis_a033093](OpenProblemLemmas/oeis_a033093) | 1 | OEIS A033093: finite classification of the value-one case | Partial; conditional on the finite check `check` (not proved in Lean); not submitted to Left to Solve |
| [oeis_a113010](OpenProblemLemmas/oeis_a113010) | 1 | OEIS A113010: fixed points of length raised to digit sum | Partial; not submitted to Left to Solve |
| [gao_huang](OpenProblemLemmas/gao_huang) | 1 | Gao and Huang coefficients: nonnegativity of ordinary coefficients | Partial; not submitted to Left to Solve |
| [chord_matching](OpenProblemLemmas/chord_matching) | 2 | Chord matching: graph excess and random permutation sampling | Supplementary lemmas; not submitted to Left to Solve |
| [erdos_142](OpenProblemLemmas/erdos_142) | 1 | Erdos 142: diagonal values of maxCard and a failed reversed bound | Partial; not submitted to Left to Solve |
| [manhattan_box](OpenProblemLemmas/manhattan_box) | 1 | Manhattan box: label-change and same-side loss bounds | Partial bounds; not submitted to Left to Solve |
| [thue_morse_rho](OpenProblemLemmas/thue_morse_rho) | 1 | Thue-Morse reduced abelian complexity: sign, closed form, recursion, unboundedness | Not submitted to Left to Solve |
| [fourier_gap](OpenProblemLemmas/fourier_gap) | 6 | Fourier gap: Lean parts of the paper | Lean parts of the paper; Repair.lean conditional on a cyclic planar difference set hypothesis; not submitted to Left to Solve |
| [prime_rectangle_blocks](OpenProblemLemmas/prime_rectangle_blocks) | 13 | Bounded unions of progressions and prime dilates (v8 Lean parts) | Lean parts of the paper; not submitted to Left to Solve |
| [shift_ten_classification](OpenProblemLemmas/shift_ten_classification) | 7 | Distinct subset sums modulo 2^n + 10 (shift ten) | Lean parts of the paper; not submitted to Left to Solve |
| [deletion_counts](OpenProblemLemmas/deletion_counts) | 6 | Counting one-deletion obstructions for generalized Sidon sets (v4 Lean parts) | Lean parts of the paper; not submitted to Left to Solve |
| [grid_step_laws](OpenProblemLemmas/grid_step_laws) | 3 | Grid step densities for sums of dilates of one probability law (v3 Lean parts) | Lean parts of the paper; not submitted to Left to Solve |
| [weighted_blocks](OpenProblemLemmas/weighted_blocks) | 2 | When nearly maximal weighted sumsets fill arithmetic progressions (v2 Lean parts) | Lean parts of the paper; not submitted to Left to Solve |
| [four_sum_exclusion](OpenProblemLemmas/four_sum_exclusion) | 1 | A sharp one-deletion criterion for generalized Sidon sets: affine and primitive reductions | Lean part of the paper; not submitted to Left to Solve |
| [one_deletion](OpenProblemLemmas/one_deletion) | 1 | When one deletion fails for generalized Sidon sets | Lean proof of the paper; not submitted to Left to Solve |
| [near_symmetric_extraction](OpenProblemLemmas/near_symmetric_extraction) | 1 | Optimal generalized Sidon subsets of nearly symmetric integer sets | Lean part of the preprint; not submitted to Left to Solve |
| [reflection_gain](OpenProblemLemmas/reflection_gain) | 1 | Sidon transversals of reflection pairs with a square-root gain outside the fiber | Lean lemmas of the preprint; not submitted to Left to Solve |
| [symmetric_extraction](OpenProblemLemmas/symmetric_extraction) | 1 | A sharp difference threshold for generalized Sidon subsets of symmetric sets | Lean theorem of the preprint; not submitted to Left to Solve |
| [last_marked_power](OpenProblemLemmas/last_marked_power) | 1 | A sharp parity threshold for projected powers in distinct modular subset sums | Lean theorem of the preprint; not submitted to Left to Solve |
| [bounded_digit_singleton_sums](OpenProblemLemmas/bounded_digit_singleton_sums) | 1 | Unique pair sums in bounded sumsets of smooth numbers: four-slot rigidity | Lean part of the paper; not submitted to Left to Solve |
| [quasi_sidon_density](OpenProblemLemmas/quasi_sidon_density) | 1 | An upper bound for the density of quasi-Sidon sets: deficit transfer | Lean part of the paper; not submitted to Left to Solve |
| [antiprimitive_coset_leaders](OpenProblemLemmas/antiprimitive_coset_leaders) | 1 | The largest antiprimitive coset leaders in even degree: counterexample | Lean part of the paper; not submitted to Left to Solve |
| [almost_distinct_modular](OpenProblemLemmas/almost_distinct_modular) | 1 | Almost distinct modular subset sums: carry lemmas | Subsidiary lemmas; not submitted to Left to Solve; the paper is continued by arXiv:2612.47194 |
| [erdos_504](OpenProblemLemmas/erdos_504) | 2 | Erdos 504 (Sendov): cycle independence bound and five-centre profile bound | Partial lemmas; not submitted to Left to Solve |
| [powerful_density](OpenProblemLemmas/powerful_density) | 9 | PowerfulNumbersDensity: the 3-4-1 zero-free region and the strip growth bound | Partial: unconditional zero-free region (exponent 10); not submitted to Left to Solve |
| [wp_hodge_conjecture](OpenProblemLemmas/wp_hodge_conjecture) | 3 | Steps of a reduction of the rational Hodge conjecture (H1, H2, H3) | Three kernel-checked steps (H1, H2, H3) of a reduction; ladder main theorems conditional on H1 to H4; not submitted to Left to Solve |

## How to install

```toml
[[require]]
name = "open_problem_lemmas"
git = "https://github.com/alchemist2014/open-problem-lemmas"
rev = "v1.3.0"
```

or add the folder to your `lakefile.toml` and import a module such as `OpenProblemLemmas.manhattan_box.ManhattanBoxBounds`.
The package requires Mathlib at the revision pinned in `lakefile.toml` (Lean 4.33.1, Mathlib v4.33.1).

## Related repositories

- Left to Solve research notes and computations: https://github.com/alchemist2014/left-to-solve-research
- Single-result Lean repositories: https://github.com/alchemist2014/thue-morse-reduced-abelian-sign, https://github.com/alchemist2014/arrow-wilf-equivalence, https://github.com/alchemist2014/a400520-lean, https://github.com/alchemist2014/a135508-mceachen-lean

## How to cite

Use `CITATION.cff` (Jamar Johnson, ORCID 0009-0006-2122-6991). Release v1.3.0 is archived at Zenodo: https://doi.org/10.5281/zenodo.25818720

## License

Apache-2.0. Individual files keep the credit lines in their headers.

## Disclosure

The Lean files were written by AI systems named in each folder README under the project director's direction. Correctness rests on the Lean kernel check, not on the model.
