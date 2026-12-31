# Open Problem Lemmas 1.3.0: Index by Subject

Release 1.3.0, 28 problem folders, 89 Lean files. Every file imports Mathlib only and checks with the standard axioms `propext`, `Classical.choice`, `Quot.sound` unless marked otherwise. Theorem names are given as declared, with their namespace; the import line is copyable. `CONDITIONAL` marks a theorem whose hypothesis is named in the same row.

Each module is self-contained (it imports Mathlib only). Some helper names repeat across modules (for example Closure, DeletionCounts and Odd in deletion_counts, and L5_lemma1_of_shortInterval in L5_lemma1 and L5b_lemma1_ox in erdos_950). Where two modules share a name, import them in separate files (separate import groups), not together; the published theorem names are not renamed.

## Analytic number theory

| Theorem (Lean) | What it says | Import |
|---|---|---|
| `Erdos950L1.erdos950_L1_diagonal` | For every x, the double sum of 1/(n-p)^2 over primes p < n < x is at most 2 pi(x). | `import OpenProblemLemmas.erdos_950.L1_diagonal` |
| `Erdos950P1.mertens_sum_le` | There is C > 0 with sum of 1/p over primes p < x at most C log log x for all x >= 16. | `import OpenProblemLemmas.erdos_950.L3_mertens` |
| `Erdos950L4b.erdos950_L4_ox` | Unconditional o(x) bound: for every eps > 0 and all large x, sum of 1/(q-p) over primes p < q < x is at most eps x, with an explicit rate. | `import OpenProblemLemmas.erdos_950.L4b_lemma2_ox` |
| `Erdos950L5.L5b_lemma1_ox` | Unconditional o(x) form of Lemma 1: sum of q/((x-q+1) log q) over primes q < x is o(x). | `import OpenProblemLemmas.erdos_950.L5b_lemma1_ox` |
| `Erdos950L6.L6_isBigO` | The sum of log(q-p)/(q-p) over primes p < q < x is O(x log x). | `import OpenProblemLemmas.erdos_950.L6_lemma3` |
| `chebyshev_asymptotic` | Self-contained Mathlib-only proof of the prime number theorem: theta(x) is asymptotic to x. | `import OpenProblemLemmas.erdos_950.L6pnt_theta` |
| `Erdos950L6c.L6_asymptotic_of_PNTReplacement` | CONDITIONAL on `PNTReplacement`: the L6 sum satisfies L6Sum x / x -> 1/2. | `import OpenProblemLemmas.erdos_950.L6c_lemma3_asymptotic` |
| `Erdos950L6c.PNTReplacement_of_inner` | CONDITIONAL on `InnerReplacement`: PNTReplacement follows from it together with theta ~ id. | `import OpenProblemLemmas.erdos_950.L6d_pnt_replacement` |
| `Erdos950L6e.thetaRatePow_inv11` | CONDITIONAL on `ExplicitFormulaBound`: the theta rate with exponent 1/11 (and 1/20) follows from the zero-free region. | `import OpenProblemLemmas.erdos_950.L6e_theta_rate` |
| `Erdos950L6f.inner_replacement_log_sq` | Unconditional bound abs(InnerSum q - J q) <= C (log q)^2 for q >= 32; the uniform O(1) bound remains open. | `import OpenProblemLemmas.erdos_950.L6f_inner_replacement` |
| `Erdos950L6g.explicitFormulaBound_of_zeroCount_perron` | CONDITIONAL on `ZeroCountBound` and `PerronTruncationBound`: ExplicitFormulaBound follows. | `import OpenProblemLemmas.erdos_950.L6g_explicit_formula` |
| `Erdos950L6j.residue_at_simple_zero` | At a simple zero rho of zeta, the Perron integrand has residue -x^rho/rho. | `import OpenProblemLemmas.erdos_950.L6j_perron` |
| `Erdos950L6j.residue_at_one` | At s = 1 the explicit-formula integrand has residue x. | `import OpenProblemLemmas.erdos_950.L6j_perron` |
| `Erdos950L6j.rect_one_div` | The boundary integral of 1/s around the rectangle [a, b] x [-T, T] (a < 0 < b, 0 < T) is 2 pi i. | `import OpenProblemLemmas.erdos_950.L6j_perron` |
| `Erdos950L6j.boundary_kernel_eq` | The boundary integral of the kernel integrand y^s/s around the same rectangle is 2 pi i. | `import OpenProblemLemmas.erdos_950.L6j_perron` |
| `Erdos950L6j.integral_kernelIntegrand_eq` | kernelIntegrand y s = kernelG y s + 1/s for s != 0, hence the interval integral of the kernel integrand splits into the kernelG part and the 1/s part. | `import OpenProblemLemmas.erdos_950.L6j_perron` |
| `PowerfulDensityZ1.three_four_one` | 3 + 4 cos t + cos 2t = 2 (1 + cos t)^2 >= 0 for all real t. | `import OpenProblemLemmas.powerful_density.Z1_three_four_one` |
| `PowerfulDensityZ3.zeta_key_inequality` | For sigma > 1 and real t, 3 log abs zeta(sigma) + 4 log abs zeta(sigma+it) + log abs zeta(sigma+2it) >= 0. | `import OpenProblemLemmas.powerful_density.Z3_key_inequality` |
| `PowerfulDensityZ4.exists_zero_free_strip` | For each fixed T there is a zero-free strip near Re s = 1 with height bound T. | `import OpenProblemLemmas.powerful_density.Z4_zero_free_region` |
| `PowerfulDensityZ5.exists_growth_bound` | On Re s >= 1, abs zeta(s) <= C log(abs Im s + 2), with a pole term near s = 1. | `import OpenProblemLemmas.powerful_density.Z5_growth_bound` |
| `PowerfulDensityZ6.borelCaratheodory_deriv` | Borel-Caratheodory derivative estimate abs f'(z) <= 2 (M - Re f(z))/(R - abs z) on a ball where Re f < M. | `import OpenProblemLemmas.powerful_density.Z6_derivative_bound` |
| `PowerfulDensityZ8.exists_log_branch_rectangle` | Zeta has a holomorphic logarithm on the rectangle 1-c < Re s < 1, abs Im s < T whenever zeta is zero-free on 1-c <= Re s, abs Im s <= T; that zero-free hypothesis is proved in Z4_zero_free_region.lean (exists_zero_free_strip). | `import OpenProblemLemmas.powerful_density.Z8_log_branch` |
| `PowerfulDensityZ9.exists_zero_free_region_of_strip_growth` | If zeta obeys the strip growth bound, then it has no zeros with 1 - c/(log(abs Im s + 2))^10 <= Re s; the strip growth hypothesis is proved in Z10_strip_growth.lean (exists_strip_growth_bound). | `import OpenProblemLemmas.powerful_density.Z9_zero_free_final` |
| `Atom.atom_bound` | Bounded unions of arithmetic progressions cannot approximate nearly maximal sums of prime dilates: atom bound. | `import OpenProblemLemmas.prime_rectangle_blocks.Atom` |
| `Capture.capture` | Capture estimate for prime dilates used in the prime-rectangle argument. | `import OpenProblemLemmas.prime_rectangle_blocks.Capture` |
| `Corners.incompatible` | Binary corner compatibility obstruction for bounded progression unions. | `import OpenProblemLemmas.prime_rectangle_blocks.Corners` |
| `Packing.packed` | Packing bound for exact prime-dilate patterns. | `import OpenProblemLemmas.prime_rectangle_blocks.Packing` |
| `Profile.rectangle` | Rectangle periodicity and profile bound for prime dilates. | `import OpenProblemLemmas.prime_rectangle_blocks.Profile` |
| `Transition.transition` | Transition and digit-residue bound for the prime-rectangle argument. | `import OpenProblemLemmas.prime_rectangle_blocks.Transition` |

## Number theory and digit problems

| Theorem (Lean) | What it says | Import |
|---|---|---|
| `BCHCosetWitness.exactValues` | Exact values of the proposed third antiprimitive coset leader at (q, m) = (4, 12). | `import OpenProblemLemmas.antiprimitive_coset_leaders.Counterexample` |
| `BCHCosetWitness.proposedThirdIsNotLeader` | The proposed third leader at (4, 12) is not a leader. | `import OpenProblemLemmas.antiprimitive_coset_leaders.Counterexample` |
| `BCHCosetWitness.oddAndEvenDegree24` | At degree 24, the proposed leaders for q = 3 and q = 4 are not leaders. | `import OpenProblemLemmas.antiprimitive_coset_leaders.Counterexample` |
| `A033093.finite_classification` | CONDITIONAL on `check` (finite check over 5 <= k <= K coprime to 6, verified by computation for K = 10^22): a(n) = 1 exactly for n = 2, 3, 7 below 2^(K+1) - 1. | `import OpenProblemLemmas.oeis_a033093.A033093` |
| `A033093.classification_from_coprime_check` | CONDITIONAL on `check`: the same value-one classification from the coprime-exponent check. | `import OpenProblemLemmas.oeis_a033093.A033093` |
| `A033093.classification_from_ternary_check` | CONDITIONAL on a ternary-zero check: the same classification from that check. | `import OpenProblemLemmas.oeis_a033093.A033093` |
| `OeisA113010.small_length` | For numbers with fewer than 10 decimal digits, a(n) = n only for n = 1 and n = 32. | `import OpenProblemLemmas.oeis_a113010.A113010` |
| `OeisA113010.question_iff_lengths` | A fixed point other than 1 and 32 exists exactly when some length d >= 10 gives d^c a d-digit number with digit sum c. | `import OpenProblemLemmas.oeis_a113010.A113010` |

## Additive combinatorics and Sidon sets

| Theorem (Lean) | What it says | Import |
|---|---|---|
| `ModularSubset.fiberLossIdentities` | Fiber loss identities for modular subset sums: the mass splits into unit and excess parts. | `import OpenProblemLemmas.almost_distinct_modular.CarryLemmas` |
| `ModularSubset.finiteMapLoss` | Loss bound for a finite map on subset-sum words. | `import OpenProblemLemmas.almost_distinct_modular.CarryLemmas` |
| `ModularSubset.carryTelescope` | Carry telescoping identity for a doubling recurrence. | `import OpenProblemLemmas.almost_distinct_modular.CarryLemmas` |
| `ModularSubset.clearedCarry` | Cleared carry estimate: the carry terms force z = 0 and equal endpoints. | `import OpenProblemLemmas.almost_distinct_modular.CarryLemmas` |
| `BoundedDigitSlots.fourSlotRigidity` | The four-slot parity condition on a two-variable parity table forces zero diagonal and symmetry. | `import OpenProblemLemmas.bounded_digit_singleton_sums.FourSlots` |
| `BoundedDigitSlots.offsetMatchingRigidity` | Offset version: the four-slot condition forces the diagonal and matching entries to vanish. | `import OpenProblemLemmas.bounded_digit_singleton_sums.FourSlots` |
| `DeletionCounts.omitted` | If two sums exceed the baseline, all but at most one point of A lie in the union of their fibers. | `import OpenProblemLemmas.deletion_counts.DeletionCounts` |
| `DeletionCounts.extremum` | Extremal point lemma for the four-sum closure in the deletion-counts argument. | `import OpenProblemLemmas.deletion_counts.DeletionCounts` |
| `NoCommon.no_common_omission` | No common omission for arithmetic rows in the odd single-omission case. | `import OpenProblemLemmas.deletion_counts.NoCommon` |
| `ArithmeticRows.ap_impossible` | Arithmetic rows cannot occur in the odd case with even step. | `import OpenProblemLemmas.deletion_counts.ArithmeticRows` |
| `OddClosure.global_bound` | Global bound from three excessive sums in the odd closure argument. | `import OpenProblemLemmas.deletion_counts.Odd` |
| `Erdos142Diagonal.above_diagonal` | For the largest k-AP-free subset of {1, ..., n}: maxCard k n = n when n < k. | `import OpenProblemLemmas.erdos_142.Erdos142Diagonal` |
| `Erdos142Diagonal.on_diagonal` | On the diagonal, maxCard n n = n - 1 for n >= 2. | `import OpenProblemLemmas.erdos_142.Erdos142Diagonal` |
| `Erdos142Diagonal.reversed_bound_fails` | The reversed inequality maxCard k N <= maxCard 3 N for all k >= 4 fails. | `import OpenProblemLemmas.erdos_142.Erdos142Diagonal` |
| `FourLocal.affine` | Affine normalization lemma for the one-deletion criterion for generalized Sidon sets. | `import OpenProblemLemmas.four_sum_exclusion.Exception` |
| `FourLocal.primitive` | Primitivity reduction for the same one-deletion criterion. | `import OpenProblemLemmas.four_sum_exclusion.Exception` |
| `Gap.gap` | Gap lemma on shortfalls of pair sumsets and arithmetic-progression unions. | `import OpenProblemLemmas.fourier_gap.Gap` |
| `Repair.cut_and_repair` | CONDITIONAL on `seed : Perfect A v` (cyclic planar difference set; known for prime powers, open in general): cut-and-repair step. | `import OpenProblemLemmas.fourier_gap.Repair` |
| `Repair.arbitrary_targets` | CONDITIONAL on `seed : Perfect A v`: repair reaches arbitrary targets. | `import OpenProblemLemmas.fourier_gap.Repair` |
| `Repair.unroll_sidon` | CONDITIONAL on `seed : Perfect A v`: the unrolled Sidon construction. | `import OpenProblemLemmas.fourier_gap.Repair` |
| `Window.window` | Window estimate for the Fourier-gap argument. | `import OpenProblemLemmas.fourier_gap.Window` |
| `ShiftTen.sharp_threshold` | Sharp parity threshold for projected powers in distinct modular subset sums. | `import OpenProblemLemmas.last_marked_power.MarkedPower` |
| `MarkedPower.threshold` | Threshold theorem for n-element sets with distinct subset sums modulo 2M omitting M. | `import OpenProblemLemmas.last_marked_power.MarkedPower` |
| `LiftFromCoins.marked` | Marked lift lemma supporting the sharp parity threshold. | `import OpenProblemLemmas.last_marked_power.MarkedPower` |
| `NearSymmetry.reduce` | Reduction to the half-fiber and difference-cap bounds for nearly symmetric integer sets. | `import OpenProblemLemmas.near_symmetric_extraction.NearSymmetry` |
| `NearSymmetry.ordered` | Ordered bound: a fiber other than the central one is bounded by the cap plus the unpaired count. | `import OpenProblemLemmas.near_symmetric_extraction.NearSymmetry` |
| `NearSymmetry.saturated` | Saturation alternative for a fiber above the generalized Sidon threshold. | `import OpenProblemLemmas.near_symmetric_extraction.NearSymmetry` |
| `OneDeletion.criterion` | Criterion for how many marks must be deleted when one deletion fails for generalized Sidon sets. | `import OpenProblemLemmas.one_deletion.OneDeletion` |
| `OneDeletion.cap_two` | The cap-two case (difference cap b = 2) of the one-deletion criterion. | `import OpenProblemLemmas.one_deletion.OneDeletion` |
| `OneDeletion.dichotomy` | Dichotomy for the fiber and excess structure in the one-deletion argument. | `import OpenProblemLemmas.one_deletion.OneDeletion` |
| `QuasiSidonDeficitTransfer.finite_smoothing_le` | A kernel row of mass at most one converts excess above a baseline into a uniform bound. | `import OpenProblemLemmas.quasi_sidon_density.QuasiSidonDeficitTransfer` |
| `QuasiSidonDeficitTransfer.ordered_excess_diagonal` | Ordered excess identity with the diagonal separated. | `import OpenProblemLemmas.quasi_sidon_density.QuasiSidonDeficitTransfer` |
| `QuasiSidonDeficitTransfer.convolution_le_of_unordered_deficit` | Convolution bound from an unordered deficit. | `import OpenProblemLemmas.quasi_sidon_density.QuasiSidonDeficitTransfer` |
| `SidonReflection.sidon_half_at_three` | Sidon half extraction at difference cap three, plus the half-fiber inequality. | `import OpenProblemLemmas.reflection_gain.ExteriorGain` |
| `SidonReflection.half_can_fail_at_four` | The extraction fails at difference cap four. | `import OpenProblemLemmas.reflection_gain.ExteriorGain` |
| `ExteriorGain.survival` | Scalar survival inequality: k p^2 = 1/36 with p <= 1/84. | `import OpenProblemLemmas.reflection_gain.ExteriorGain` |
| `ExteriorGain.square_root` | Scalar square-root inequality: k >= 196 gives the square-root gain. | `import OpenProblemLemmas.reflection_gain.ExteriorGain` |
| `EvenSubsetStarts.even_support_iff` | For odd M, a subset-sum fiber modulo M has even size exactly when a coin equals M. | `import OpenProblemLemmas.shift_ten_classification.EvenSubsetStarts` |
| `ShiftTen.shift_ten_dichotomy` | Dichotomy for the shift-ten case modulo 2^n + 10. | `import OpenProblemLemmas.shift_ten_classification.ShiftTenSharp` |
| `PairedProjection.odd_pairing_iff_kernel` | Parity pairing for odd M: even fibers are equivalent to a kernel relation. | `import OpenProblemLemmas.shift_ten_classification.PairedProjection` |
| `NarrowRigidity.narrow_rigidity` | Narrow rigidity for the shift-ten subset-sum structure. | `import OpenProblemLemmas.shift_ten_classification.NarrowRigidity` |
| `SymmetricSidon.optimum` | Sharp difference threshold for generalized Sidon subsets of a symmetric set (cap three). | `import OpenProblemLemmas.symmetric_extraction.SymmetricExtraction` |
| `SymmetricExtraction.optimum` | Sharp difference threshold for generalized Sidon subsets of a symmetric set with parameter g. | `import OpenProblemLemmas.symmetric_extraction.SymmetricExtraction` |
| `SymmetricExtraction.on_fiber` | Best size of a subset of a fiber with all half-fibers at most g. | `import OpenProblemLemmas.symmetric_extraction.SymmetricExtraction` |
| `Prefix.zero_return` | Prefix recurrence returns to zero for the weighted-blocks argument. | `import OpenProblemLemmas.weighted_blocks.Prefix` |
| `Splice.splice_divides` | Divisibility obstruction for the splice argument on weighted sumsets. | `import OpenProblemLemmas.weighted_blocks.Splice` |
| `Splice.no_unit_splice` | No unit splice: duplicating a unit entry in a profile that is a sum of translates gives a contradiction. | `import OpenProblemLemmas.weighted_blocks.Splice` |

## Extremal, enumerative, and graph combinatorics

| Theorem (Lean) | What it says | Import |
|---|---|---|
| `ChordMatchingExcess.excess_change` | Change of edge excess under graph inclusion equals new edges plus the change in component count. | `import OpenProblemLemmas.chord_matching.ChordMatchingExcess` |
| `ChordMatchingExcess.bad_connected_induced_needs_edges` | A connected induced set that crosses the excess threshold needs many new edges. | `import OpenProblemLemmas.chord_matching.ChordMatchingExcess` |
| `ChordMatchingExcess.min_feedback_connected` | In a connected graph the minimum number of edges to delete for acyclicity is abs E - abs V + 1. | `import OpenProblemLemmas.chord_matching.ChordMatchingExcess` |
| `ChordMatchingSampling.restriction_power_bound` | Power bound for the probability that a random permutation maps k fixed vertices into a set T. | `import OpenProblemLemmas.chord_matching.ChordMatchingSampling` |
| `GaoHuang.ordinary_sign` | The ordinary coefficients of the normalized walk polynomial have the alternating sign pattern of Gao and Huang. | `import OpenProblemLemmas.gao_huang.GaoHuang` |
| `GaoHuang.positive_walk` | Coefficients of the positive walk polynomial are nonnegative. | `import OpenProblemLemmas.gao_huang.GaoHuang` |
| `Orbit.uniform` | Universal periods in the finite recurrence for the orbit of a grid step. | `import OpenProblemLemmas.grid_step_laws.Orbit` |
| `Orbit.cycle` | Cycle structure of the grid-step orbit. | `import OpenProblemLemmas.grid_step_laws.Orbit` |
| `DigitBound.narrow` | Narrow-interval bound for the Cantor digit set in the grid-step laws. | `import OpenProblemLemmas.grid_step_laws.DigitBound` |
| `DigitBound.no_three` | Three-point exclusion for the Cantor digit set. | `import OpenProblemLemmas.grid_step_laws.DigitBound` |
| `SixCells.nine_exclusion` | Exclusion of the nine-cell configuration in the six-cell computation. | `import OpenProblemLemmas.grid_step_laws.SixCells` |
| `ThueMorseSign.rho_sign` | Sign formula: rho(4n+2) - rho(4n) = (hi n mod 2) - (lo n mod 2) for the Thue-Morse reduced abelian complexity. | `import OpenProblemLemmas.thue_morse_rho.ThueMorseRho` |
| `ThueMorseSign.rho_closed` | Closed form for the Thue-Morse reduced abelian complexity rho. | `import OpenProblemLemmas.thue_morse_rho.ThueMorseRho` |
| `ThueMorseSign.rho_four_mul` | Recursion for rho at 4n. | `import OpenProblemLemmas.thue_morse_rho.ThueMorseRho` |
| `ThueMorseSign.rho_unbounded` | The Thue-Morse reduced abelian complexity rho is unbounded. | `import OpenProblemLemmas.thue_morse_rho.ThueMorseRho` |

## Geometry and algebraic geometry

| Theorem (Lean) | What it says | Import |
|---|---|---|
| `Erdos504L1.erdos504_L1_cyclic_independent_set` | For n >= 2, a 2-separated subset of the cycle Z/(2n-1) has at most n-1 elements. | `import OpenProblemLemmas.erdos_504.L1_cyclic_independent_set` |
| `Erdos504.L2_five_profile_fin` | For n >= 7, a five-element profile dominated by (n-2, n-3, n-3, n-4, n-4) has weight at most 2^(n-1) + 2^(n-3). | `import OpenProblemLemmas.erdos_504.L2_five_profile` |
| `Erdos504.L2_five_profile_general` | General finite-set form of the five-center profile bound. | `import OpenProblemLemmas.erdos_504.L2_five_profile` |
| `Erdos827P1.erdos827_P1_three_equal_radius_triangles` | Three triangles sharing an edge with equal circumradius: one of the three 4-sets is concyclic. | `import OpenProblemLemmas.erdos_827.P1_equal_radius_concyclic` |
| `Erdos827P2.erdos827_P2_double_count` | Double-count identity for ordered pairs of distinct equal-radius triangles. | `import OpenProblemLemmas.erdos_827.P2_double_count` |
| `Erdos827P3.erdos827_P3_partial` | CONDITIONAL on H1 to H4: the partial bound 18648 + 798 times the number of extreme points is at most the excess. | `import OpenProblemLemmas.erdos_827.P3_from_H1_H4_to_H5` |
| `Erdos827P3.P3_combined_bound` | CONDITIONAL on H1 and H2: the combined bound of P3. | `import OpenProblemLemmas.erdos_827.P3_from_H1_H4_to_H5` |
| `Erdos827P4.erdos827_P4_last_step_from_H5` | CONDITIONAL on H1 to H5 and htwo: for 37 points in general position, a five-point set with distinct circumradii exists. | `import OpenProblemLemmas.erdos_827.P4_last_step_from_H5` |
| `Erdos827P4.platform_of_two_dense_radius_step` | CONDITIONAL on TwoDenseRadiusStep (the single named remaining step): the platform statement follows from it. | `import OpenProblemLemmas.erdos_827.P4_last_step_from_H5` |
| `Erdos827P2.erdos827_P2_common_pairs_card` | The number of common 2-subsets of two distinct 3-subsets T, T' is 1 when (T inter T').card = 2, else 0. | `import OpenProblemLemmas.erdos_827.P2_double_count` |
| `Erdos827P3.P3_H3_dense_triangles` | CONDITIONAL on the H3 count: 13 pairs at a point give 13 equal-radius triangles through that point for the same radius. | `import OpenProblemLemmas.erdos_827.P3_from_H1_H4_to_H5` |
| `Erdos827P3.H5Block.exists_rainbow_four` | CONDITIONAL on the H5 block: any pair lies in a 4-subset with distinct circumradii. | `import OpenProblemLemmas.erdos_827.P3_from_H1_H4_to_H5` |
| `ManhattanBox.distinct_le_changes` | A sequence of length k visiting k distinct labels changes label at least k-1 times. | `import OpenProblemLemmas.manhattan_box.ManhattanBoxBounds` |
| `ManhattanBox.same_side_loss` | Two same-sign nonzero integer coordinates incur at least two units of loss in doubled coordinates. | `import OpenProblemLemmas.manhattan_box.ManhattanBoxBounds` |

## Formal and algebraic lemmas

| Theorem (Lean) | What it says | Import |
|---|---|---|
| `OMA.solution` (H1) | Unconditional proof of the H1 step: the bad set of projective points has Hausdorff dimension at most 2k for n <= 300. | `import OpenProblemLemmas.wp_hodge_conjecture.H1` |
| `OMA.solution` (H2) | Unconditional proof of the H2 step: the same dimension bound for n > 300. | `import OpenProblemLemmas.wp_hodge_conjecture.H2` |
| `OMA.solution` (H3) | Unconditional proof of the H3 step: rational linear algebra producing a bilinear form and a large isotropic subspace. | `import OpenProblemLemmas.wp_hodge_conjecture.H3` |
| `OMA.R_wp_hodge_conjecture_R3.main`; `OMA.R_wp_hodge_conjecture_R3_H2_R1.main`; `OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.main`; `OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.main` | CONDITIONAL on the ladder hypotheses H1 to H4 (finite Betti rank, finite rational period rank, relative estimate, comparison and ambient realization): the four ladder main theorems of H3.lean. | `import OpenProblemLemmas.wp_hodge_conjecture.H3` |
