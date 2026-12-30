module

public import Mathlib

@[expose] public section

/-!
# L6e: rate form of the PNT from the log-shaped zero-free region

Target (`L6d_pnt_replacement.lean`): `ThetaRate`,
  `∃ c C, 0 < c ∧ 0 ≤ C ∧ ∀ x ≥ 2, |θ x - x| ≤ C x exp(-c (log x)^{1/10})`.

## What is proved here

* `zeroFreeRegion_pow10`: the unconditional log-shaped zero-free region
  `1 - c / (log(|Im s|+2))^10 ≤ Re s → ζ s ≠ 0` (copied from Z9 + Z10 of the
  `powerfuldensity` project).
* `psi_rate_eventually`, `theta_sub_eventually_of_psi`,
  `thetaRatePow_of_zeroFreeRegionPow`: for a zero-free region with exponent `p` and
  any `a` with `a (p+1) ≤ 1`, the truncated explicit formula for `ψ` plus the harmonic
  zero-count bound `∑_{|γ|≤T} 1/|ρ| ≪ (log T)^2` gives
  `|θ x - x| ≤ C x exp(-c (log x)^a)` eventually, and hence for all `x ≥ 2`.
* `thetaRatePow_inv11`: with `p = 10` this gives exponent `a = 1/11`.
* `thetaRatePow_inv20`: the weaker rate `a = 1/20` (implies the `1/20` partial).
* `thetaRate_of_zeroFreeRegionPow9`: with a zero-free region of exponent `9`
  (`|ζ'| ≪ log t` instead of `log² t`), the exact `L6d` exponent `1/10` follows.

## Missing step (named)

`ExplicitFormulaBound`: the truncated explicit formula for `ψ` (Perron's formula
`ψ(x) = x - ∑_ρ x^ρ/ρ - ...` with contour shift and `O(x log²(xT)/T)` truncation)
together with the zero-counting/harmonic bound `∑_{|γ|≤T} 1/|ρ| ≪ (log T)^2`.
This is the analytic residue/contour argument not yet formalised.

## Exponent bookkeeping (why `1/10` is not reached from exponent `10`)

Balancing the zero sum `x^{1-δ}` with `δ = c/(log T)^p` against the truncation
`x (log x)^2 / T` at `T = exp((log x)^a)` requires `a ≤ 1/(p+1)`.  For `p = 10`
the best exponent is `1/11`; `1/10` needs `p ≤ 9`.
-/
/-!
# Z9: quantitative zero-free region for `ζ` (reduction to the strip growth bound)

This file proves the quantitative zero-free region of de la Vallée Poussin up to a single
named analytic input.  The main results are

* `exists_zero_free_region_of_strip_growth` (and its derivative-form companion
  `exists_zero_free_region_quantitative`): if the strip growth bound

      `∃ C > 0, ∀ s, 1 - 2 / log (|Im s| + 2) ≤ Re s → 2 ≤ |Im s| →
          ‖riemannZeta s‖ ≤ C * log (|Im s| + 2)`

  holds, then there is `c > 0` with

      `∀ s ≠ 1, 1 - c / log (|Im s| + 2)^10 ≤ Re s → riemannZeta s ≠ 0`.

* `exists_deriv_growth_of_strip_growth`: the strip value bound implies, by Cauchy's
  estimate, the strip derivative bound `‖ζ'(s)‖ ≤ C' * log(|Im s| + 2)^2` on
  `Re s ≥ 1 - 1/log(|Im s| + 2)`.

* `exists_zero_free_region_of_deriv_growth`: the strip derivative bound implies the
  zero-free region, by combining the 3-4-1 product inequality (`zeta_product_ge_one`),
  the mean value theorem from a hypothetical zero, and the growth bounds of Z5.

## Missing step

The only unproved input is the strip growth bound above (equivalently, an extension of
Z5's Abel-summation identity `ζ(s) = Σ_{k≤N} k^{-s} + ...` from `Re s > 1` to the strip
`Re s ≥ 1 - 2/log(|Im s| + 2)` by analytic continuation, or the classical bound
`|ζ(s)| ≪ log t` there).  With the sharper classical estimate `|ζ'(s)| ≪ log t` the same
argument gives exponent `2` (or `1` with the `log ζ` argument); the exponent `10` here
comes from `|ζ'| ≪ log² t`.

All statements of Z4 and Z5 are reproduced below so that this file is self-contained.
-/

open Complex Filter Topology
open scoped LSeries.notation

namespace PowerfulDensityZ4

/-!
# Z4 (quantitative zero-free region), partial formalisation

The full Z4 statement is

  `exists c > 0, forall s : ℂ, s ≠ 1 → 1 - c / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0`.

This file proves the two ingredients that are formalisable without growth estimates
for `ζ` in vertical strips:

* `zeta_product_ge_one` — the Z3 3-4-1 inequality in product form (from Mathlib's
  `DirichletCharacter.norm_LSeries_product_ge_one`).
* `riemannZeta_one_add_I_mul_ne_zero` — nonvanishing of `ζ` on the line `Re s = 1`
  (`s ≠ 1`) *derived from the 3-4-1 inequality and the pole at 1*.
* `exists_zero_free_strip` — for every fixed `T ≥ 0` there is `c > 0` such that `ζ`
  has no zeros in `{s : |s.im| ≤ T, 1 - c ≤ s.re}` (`s ≠ 1`).

The missing step for the full log-shaped region is the classical growth bound
`‖ζ(σ + i t)‖ ≤ C * log (|t| + 2)` for `σ ≥ 1/2` (together with the derivative bound
near a hypothetical zero), which turns the fixed-`T` constant `c` into `c₀ / log (T + 2)`.
-/

/-- Z3 in product form: for `sigma > 1` and real `t`,
`‖ζ(sigma)^3 * ζ(sigma + i t)^4 * ζ(sigma + 2 i t)‖ ≥ 1`. -/
theorem zeta_product_ge_one (sigma : ℝ) (hsigma : 1 < sigma) (t : ℝ) :
    1 ≤ ‖riemannZeta (sigma : ℂ) ^ 3 *
        riemannZeta ((sigma : ℂ) + Complex.I * (t : ℂ)) ^ 4 *
        riemannZeta ((sigma : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
  set x : ℝ := sigma - 1 with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have h := DirichletCharacter.norm_LSeries_product_ge_one (N := 1)
    (χ := (1 : DirichletCharacter ℂ 1)) hx0 t
  simp only [one_pow] at h
  rw [DirichletCharacter.LSeries_modOne_eq] at h
  have hre0 : 1 < ((1 : ℂ) + (x : ℂ)).re := by
    simp only [add_re, one_re, ofReal_re]; linarith
  have hre1 : 1 < ((1 : ℂ) + (x : ℂ) + Complex.I * (t : ℂ)).re := by
    simp only [add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_self,
      add_zero, zero_mul]; linarith
  have hre2 : 1 < ((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (t : ℂ)).re := by
    simp only [add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_self,
      add_zero, zero_mul, re_ofNat, im_ofNat, mul_one]; linarith
  rw [LSeries_one_eq_riemannZeta hre0, LSeries_one_eq_riemannZeta hre1,
    LSeries_one_eq_riemannZeta hre2] at h
  have h_eq0 : (1 : ℂ) + (x : ℂ) = (sigma : ℂ) := by
    rw [hx]; push_cast; ring
  rw [h_eq0] at h
  simpa only [ge_iff_le] using h

/-- Nonvanishing of `ζ` on `Re s = 1`, `s ≠ 1`, derived from the 3-4-1 inequality
`zeta_product_ge_one` and the simple pole at `1` (`riemannZeta_residue_one`). -/
theorem riemannZeta_one_add_I_mul_ne_zero (t : ℝ) (ht : t ≠ 0) :
    riemannZeta (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  intro hz
  -- (A) |ζ(1+x)| ≤ 2/x for small x > 0, from the pole at 1
  have hA : ∀ᶠ x : ℝ in 𝓝[>] 0,
      ‖riemannZeta ((1 + x : ℝ) : ℂ)‖ ≤ 2 / x := by
    have hcomp : Tendsto (fun x : ℝ => (1 + (x : ℂ))) (𝓝[>] 0) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Tendsto (fun x : ℝ => (1 : ℂ) + (x : ℂ)) (𝓝 0) (𝓝 (1 + 0)) :=
          (continuous_const.add Complex.continuous_ofReal).tendsto 0
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have hx0 : x ≠ 0 := ne_of_gt hx
        have hx' : (x : ℂ) = 0 := by
          have := congrArg (fun z : ℂ => z - 1) h
          simpa using this
        exact hx0 (Complex.ofReal_eq_zero.mp hx')
    have hlim : Tendsto (fun x : ℝ => (x : ℂ) * riemannZeta (1 + (x : ℂ)))
        (𝓝[>] 0) (𝓝 1) := by
      have h := riemannZeta_residue_one.comp hcomp
      simpa only [Function.comp_def, add_sub_cancel_left] using h
    have hb : ‖(1 : ℂ)‖ < 2 := by norm_num
    have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0,
        ‖(x : ℂ) * riemannZeta (1 + (x : ℂ))‖ < 2 :=
      hlim.norm.eventually (gt_mem_nhds hb)
    filter_upwards [hlt, self_mem_nhdsWithin] with x hx hxpos
    have hx' : ‖(x : ℂ) * riemannZeta (1 + (x : ℂ))‖ =
        x * ‖riemannZeta (1 + (x : ℂ))‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hxpos)]
    rw [hx'] at hx
    have hcast : ((1 + x : ℝ) : ℂ) = 1 + (x : ℂ) := by push_cast; ring
    rw [hcast, le_div_iff₀ hxpos]
    linarith
  -- (B) |ζ(1+x+it)| = O(x) for small x > 0, since ζ(1+it) = 0
  have hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      ‖riemannZeta (((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ))‖ ≤ C * x := by
    have hs0 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      exact ht him
    have hd : HasDerivAt riemannZeta (deriv riemannZeta (1 + Complex.I * (t : ℂ)))
        (1 + Complex.I * (t : ℂ)) := (differentiableAt_riemannZeta hs0).hasDerivAt
    have hO := hd.isBigO_sub
    have htend : Tendsto (fun x : ℝ => ((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ))
        (𝓝[>] 0) (𝓝 (1 + Complex.I * (t : ℂ))) := by
      have hc : Tendsto (fun x : ℝ => ((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ)) (𝓝 0)
          (𝓝 (((1 + 0 : ℝ) : ℂ) + Complex.I * (t : ℂ))) :=
        (((Complex.continuous_ofReal.comp
            (continuous_const.add continuous_id)).add continuous_const)).tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hO2 := hO.comp_tendsto htend
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO2
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with x hx hxpos
    simp only [Function.comp_def] at hx
    have hsub : ((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ) -
        (1 + Complex.I * (t : ℂ)) = (x : ℂ) := by push_cast; ring
    rw [hsub, hz, sub_zero] at hx
    simp only [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hxpos)] at hx
    calc ‖riemannZeta (((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ))‖
        ≤ C * x := hx
      _ ≤ max C 0 * x := mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hxpos)
  -- (C) ζ(1+x+2it) is bounded for small x
  have hC : ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      ‖riemannZeta (((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ))‖ ≤ M := by
    have hs2 : (1 : ℂ) + 2 * Complex.I * (t : ℂ) ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      exact ht him
    have hcont : ContinuousAt riemannZeta (1 + 2 * Complex.I * (t : ℂ)) :=
      (differentiableAt_riemannZeta hs2).continuousAt
    have htend : Tendsto (fun x : ℝ => ((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ))
        (𝓝[>] 0) (𝓝 (1 + 2 * Complex.I * (t : ℂ))) := by
      have hc : Tendsto (fun x : ℝ => ((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ)) (𝓝 0)
          (𝓝 (((1 + 0 : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ))) :=
        (((Complex.continuous_ofReal.comp
            (continuous_const.add continuous_id)).add continuous_const)).tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hcomp := hcont.tendsto.comp htend
    have hev : ∀ᶠ x : ℝ in 𝓝[>] 0,
        ‖riemannZeta (((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ)) -
          riemannZeta (1 + 2 * Complex.I * (t : ℂ))‖ < 1 := by
      have h := (Metric.tendsto_nhds.mp hcomp) 1 one_pos
      simpa only [Function.comp_def, dist_eq_norm] using h
    refine ⟨‖riemannZeta (1 + 2 * Complex.I * (t : ℂ))‖ + 1, by positivity, ?_⟩
    filter_upwards [hev] with x hx
    have hsplit : riemannZeta (((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ)) =
        (riemannZeta (((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ)) -
          riemannZeta (1 + 2 * Complex.I * (t : ℂ))) +
          riemannZeta (1 + 2 * Complex.I * (t : ℂ)) := by ring
    rw [hsplit]
    calc ‖riemannZeta (((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ)) -
          riemannZeta (1 + 2 * Complex.I * (t : ℂ)) +
          riemannZeta (1 + 2 * Complex.I * (t : ℂ))‖
        ≤ ‖riemannZeta (((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ)) -
            riemannZeta (1 + 2 * Complex.I * (t : ℂ))‖ +
            ‖riemannZeta (1 + 2 * Complex.I * (t : ℂ))‖ := norm_add_le _ _
      _ ≤ 1 + ‖riemannZeta (1 + 2 * Complex.I * (t : ℂ))‖ := by linarith
      _ = ‖riemannZeta (1 + 2 * Complex.I * (t : ℂ))‖ + 1 := by ring
  -- combine: the product is < 1 for some small x, contradicting Z3
  obtain ⟨C, hC0, hBev⟩ := hB
  obtain ⟨M, hM0, hCev⟩ := hC
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 / (8 * C ^ 4 * M + 1) := by
    have hpos : (0 : ℝ) < 8 * C ^ 4 * M + 1 := by positivity
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact hid.eventually (Iio_mem_nhds (by positivity))
  have hprod : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧
      ‖riemannZeta ((1 + x : ℝ) : ℂ)‖ ^ 3 *
      ‖riemannZeta (((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
      ‖riemannZeta (((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ))‖ < 1 := by
    filter_upwards [hA, hBev, hCev, hsmall, self_mem_nhdsWithin] with x hAx hBx hCx hsx hxpos
    have hx0 : 0 < x := hxpos
    have hCx0 : 0 ≤ C * x := mul_nonneg hC0 (le_of_lt hx0)
    have h1 : ‖riemannZeta ((1 + x : ℝ) : ℂ)‖ ^ 3 *
        ‖riemannZeta (((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
        ‖riemannZeta (((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ))‖
        ≤ (2 / x) ^ 3 * (C * x) ^ 4 * M := by
      have hA3 : ‖riemannZeta ((1 + x : ℝ) : ℂ)‖ ^ 3 ≤ (2 / x) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hAx 3
      have hB4 : ‖riemannZeta (((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
          ≤ (C * x) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hBx 4
      have hAB : ‖riemannZeta ((1 + x : ℝ) : ℂ)‖ ^ 3 *
          ‖riemannZeta (((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
          ≤ (2 / x) ^ 3 * (C * x) ^ 4 :=
        mul_le_mul hA3 hB4 (pow_nonneg (norm_nonneg _) 4)
          (pow_nonneg (div_nonneg (by norm_num) (le_of_lt hx0)) 3)
      exact mul_le_mul hAB hCx (norm_nonneg _) (mul_nonneg
        (pow_nonneg (div_nonneg (by norm_num) (le_of_lt hx0)) 3) (pow_nonneg hCx0 4))
    have h2 : (2 / x) ^ 3 * (C * x) ^ 4 * M = 8 * C ^ 4 * M * x := by
      have hxne : x ≠ 0 := ne_of_gt (show 0 < x from hxpos)
      field_simp
      ring
    have hpos : (0 : ℝ) < 8 * C ^ 4 * M + 1 := by positivity
    have h3 : 8 * C ^ 4 * M * x < 1 := by
      have h4 := (lt_div_iff₀ hpos).mp hsx
      have hx0 : 0 < x := hxpos
      nlinarith
    exact ⟨hxpos, by linarith⟩
  obtain ⟨x, hxpos, hx⟩ := hprod.exists
  have hge := zeta_product_ge_one (1 + x) (by linarith) t
  have hge' : 1 ≤ ‖riemannZeta ((1 + x : ℝ) : ℂ)‖ ^ 3 *
      ‖riemannZeta (((1 + x : ℝ) : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
      ‖riemannZeta (((1 + x : ℝ) : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
    simpa only [norm_mul, norm_pow, Nat.cast_one, Nat.cast_add, ofReal_one, ofReal_add,
      add_re, one_re, ofReal_re] using hge
  linarith

/-- For every fixed `T`, `ζ` is zero-free in a strip `1 - c ≤ Re s` on `|Im s| ≤ T`. -/
theorem exists_zero_free_strip (T : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 → 1 - c ≤ s.re → |s.im| ≤ T →
      riemannZeta s ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hstep : ∀ n : ℕ, ∃ s : ℂ, s ≠ 1 ∧ 1 - 1 / ((n : ℝ) + 1) ≤ s.re ∧
      |s.im| ≤ T ∧ riemannZeta s = 0 := fun n =>
    hcon (1 / ((n : ℝ) + 1)) (by positivity)
  choose s hs using hstep
  have hre_lt : ∀ n : ℕ, (s n).re < 1 := by
    intro n
    rcases lt_or_ge (s n).re 1 with h | h
    · exact h
    · exact absurd (hs n).2.2.2 (riemannZeta_ne_zero_of_one_le_re h)
  have hbound : ∀ n : ℕ, ‖s n‖ ≤ |T| + 2 := by
    intro n
    have hre0 : 0 ≤ (s n).re := by
      have h1 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) := by
        have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        linarith
      linarith [(hs n).2.1]
    have h1 : |(s n).re| ≤ 1 := by
      rw [abs_of_nonneg hre0]; exact le_of_lt (hre_lt n)
    have h2 : |(s n).im| ≤ |T| := ((hs n).2.2.1).trans (le_abs_self T)
    calc ‖s n‖ ≤ |(s n).re| + |(s n).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 + |T| := add_le_add h1 h2
      _ ≤ |T| + 2 := by linarith
  obtain ⟨a, ha_mem, φ, hφ, htend⟩ :=
    (isCompact_closedBall (0 : ℂ) (|T| + 2)).tendsto_subseq
      (fun n => by rw [mem_closedBall_zero_iff]; exact hbound n)
  have htend_re : Tendsto (fun n => (s (φ n)).re) atTop (𝓝 a.re) :=
    (Complex.continuous_re.tendsto a).comp htend
  have ha_le : a.re ≤ 1 :=
    le_of_tendsto' htend_re (fun n => le_of_lt (hre_lt (φ n)))
  have ha_ge : 1 ≤ a.re := by
    have hlow : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
      simpa using h
    refine le_of_tendsto_of_tendsto' hlow htend_re (fun n => ?_)
    have hphi : n ≤ φ n := hφ.id_le n
    have h1 : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.add_le_add_right hphi 1
    linarith [(hs (φ n)).2.1]
  have ha_re : a.re = 1 := le_antisymm ha_le ha_ge
  by_cases ha1 : a = 1
  · have hmem : {z : ℂ | riemannZeta z ≠ 0} ∈ 𝓝 a := by
      rw [ha1]; exact riemannZeta_eventually_ne_zero_nhds_one
    have hne := htend.eventually hmem
    obtain ⟨n, hn⟩ := hne.exists
    exact hn (hs (φ n)).2.2.2
  · have hca : ContinuousAt riemannZeta a :=
      (differentiableAt_riemannZeta ha1).continuousAt
    have ht : Tendsto (fun n => riemannZeta (s (φ n))) atTop (𝓝 (riemannZeta a)) :=
      hca.tendsto.comp htend
    have h0 : Tendsto (fun n => riemannZeta (s (φ n))) atTop (𝓝 0) := by
      have hfun : (fun n => riemannZeta (s (φ n))) = fun _ : ℕ => (0 : ℂ) := by
        funext n; exact (hs (φ n)).2.2.2
      rw [hfun]
      exact tendsto_const_nhds
    have hzero : riemannZeta a = 0 := tendsto_nhds_unique ht h0
    exact riemannZeta_ne_zero_of_one_le_re (le_of_eq ha_re.symm) hzero

/-- Log-shaped corollary on a bounded imaginary range: there is `c > 0` such that
`1 - c / log(|Im s| + 2) ≤ Re s` forces `ζ s ≠ 0` on every bounded imaginary range
(here with the constant independent of the range; on `|Im s| ≤ T` the constant
`c * log 2` suffices). -/
theorem exists_zero_free_log_strip (T : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 → |s.im| ≤ T →
      1 - c / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨c, hc, hz⟩ := exists_zero_free_strip T
  refine ⟨c * Real.log 2, mul_pos hc (Real.log_pos (by norm_num)), ?_⟩
  intro s hs hT' hre
  apply hz s hs _ hT'
  have hlogpos : 0 < Real.log (|s.im| + 2) := Real.log_pos (by linarith [abs_nonneg s.im])
  have h2 : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hle : c * Real.log 2 / Real.log (|s.im| + 2) ≤ c := by
    rw [div_le_iff₀ hlogpos]
    nlinarith
  linarith

end PowerfulDensityZ4

/-!
# Z5: uniform growth bound for `ζ` on `Re s ≥ 1`

The literal requested statement

  `exists C > 0, forall s, 1 ≤ s.re → ‖riemannZeta s‖ ≤ C * Real.log (|s.im| + 2)`

is **false** as stated: `ζ(σ) → ∞` as `σ → 1⁺` along the real axis, while
`Real.log (|0| + 2) = Real.log 2` stays fixed.  The correct statements proved here are

* `exists_growth_bound_with_pole`:
  `∃ C > 0, ∀ s, 1 ≤ s.re → s ≠ 1 →
     ‖riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖)`.

* `exists_growth_bound`:
  `∃ C > 0, ∀ s, 1 ≤ s.re → 1 ≤ |s.im| →
     ‖riemannZeta s‖ ≤ C * Real.log (|s.im| + 2)`.

The proof uses Abel summation (Mathlib's `sum_mul_eq_sub_sub_integral_mul'`) with the
cut-off `N = ⌊|Im s|⌋ + 2`:

  `ζ(s) = ∑_{k ≤ N} k^{-s} + N^{1-s}/(s-1) - N^{-s}
          + s ∫_N^∞ t^{-s-1} (1 - (t - ⌊t⌋)) dt`

and bounds the partial sum by `harmonic N ≤ 1 + log N`, the error integral by
`|s| N^{-Re s}/Re s`, and extends from `Re s > 1` to `Re s = 1` by continuity.

Still missing for the full quantitative zero-free region (Z4): a uniform bound on the
logarithmic derivative `ζ'(s)/ζ(s)` near a hypothetical zero on `Re s = 1`
(or the standard Borel–Carathéodory derivative estimate), which turns the fixed-`T`
zero-free strip into the log-shaped region `Re s ≥ 1 - c/log(|Im s| + 2)`.
-/


open Complex Filter Topology MeasureTheory
open scoped LSeries.notation

namespace PowerfulDensityZ5

noncomputable section

private lemma hasDerivAt_cpow_neg {s : ℂ} (hs : s ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-s - 1)) x :=
  hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hs)

/-- Abel summation identity for the Dirichlet series of `ζ`, with the integral
written as `∫ t^{-s-1} (⌊t⌋+1)`. -/
private lemma abel_identity (s : ℂ) (hs : 1 < s.re) (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ k ∈ Finset.Ioc N M, (k : ℂ) ^ (-s)) =
      (M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
        + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
            (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1) := by
  have hs0 : s ≠ 0 := by
    intro h; subst h; norm_num at hs
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiff : ∀ t ∈ Set.Icc (N : ℝ) (M : ℝ),
      DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) ^ (-s)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
    exact (hasDerivAt_cpow_neg hs0 ht0).differentiableAt
  have hint : IntegrableOn (deriv (fun t : ℝ => (t : ℂ) ^ (-s))) (Set.Icc (N : ℝ) (M : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1)) (Set.Icc (N : ℝ) (M : ℝ)) := by
      refine ContinuousOn.const_mul ?_ (-s)
      intro t ht
      have ht0 : t ≠ 0 := by
        have : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
        exact this.ne'
      exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0)).continuousWithinAt
    have hInt : IntegrableOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1))
        (Set.Icc (N : ℝ) (M : ℝ)) :=
      hcont.integrableOn_compact isCompact_Icc
    refine hInt.congr_fun ?_ measurableSet_Icc
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
    exact (hasDerivAt_cpow_neg hs0 ht0).deriv.symm
  have h := sum_mul_eq_sub_sub_integral_mul' (c := fun _ : ℕ => (1 : ℂ))
    (f := fun t : ℝ => (t : ℂ) ^ (-s)) hNM hdiff hint
  have hsum1 : ∀ n : ℕ, (∑ k ∈ Finset.Icc 0 n, (1 : ℂ)) = (n : ℂ) + 1 := by
    intro n
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hsum2 : ∀ t : ℝ,
      (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (1 : ℂ)) = (((⌊t⌋₊ : ℕ) : ℂ) + 1) := by
    intro t
    exact hsum1 ⌊t⌋₊
  simp only [mul_one, hsum1, hsum2, Complex.ofReal_natCast] at h
  have hint_eq : (∫ t in Set.Ioc (N : ℝ) (M : ℝ),
      deriv (fun t : ℝ => (t : ℂ) ^ (-s)) t * (((⌊t⌋₊ : ℕ) : ℂ) + 1))
      = -s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
    rw [(hasDerivAt_cpow_neg hs0 ht0).deriv]
    push_cast
    ring
  rw [hint_eq] at h
  rw [h]
  push_cast
  ring

private lemma hasSum_one_div_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => 1 / (k : ℂ) ^ s) (riemannZeta s) := by
  have h := (Complex.summable_one_div_nat_cpow (p := s)).mpr hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  exact h.hasSum

/-- Pure algebra for the tail expression. -/
private lemma E_algebra {s : ℂ} (hs : s ≠ 1) {N M : ℕ} (hN0 : N ≠ 0) (hM0 : M ≠ 0) :
    (M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
      + s * (((M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s))
    = ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
      + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s) := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hM1 : (M : ℂ) ^ (-s) * (M : ℂ) = (M : ℂ) ^ (1 - s) := by
    have h := Complex.cpow_add (-s) (1 : ℂ) hMc
    rw [Complex.cpow_one] at h
    rw [← h]
    congr 1; ring
  have hN1 : (N : ℂ) ^ (-s) * (N : ℂ) = (N : ℂ) ^ (1 - s) := by
    have h := Complex.cpow_add (-s) (1 : ℂ) hNc
    rw [Complex.cpow_one] at h
    rw [← h]
    congr 1; ring
  have hMX : (M : ℂ) ^ (-s) * ((M : ℂ) + 1) = (M : ℂ) ^ (1 - s) + (M : ℂ) ^ (-s) := by
    rw [mul_add, mul_one, hM1]
  have hNX : (N : ℂ) ^ (-s) * ((N : ℂ) + 1) = (N : ℂ) ^ (1 - s) + (N : ℂ) ^ (-s) := by
    rw [mul_add, mul_one, hN1]
  rw [hMX, hNX]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h1s : (1 : ℂ) - s = -(s - 1) := by ring
  rw [h1s]
  field_simp
  ring

private lemma integrableOn_Ioc_cpow {s : ℂ} (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioc (N : ℝ) (M : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Icc (N : ℝ) (M : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
      exact this.ne'
    exact (Complex.continuousAt_ofReal_cpow_const t (-s) (Or.inr ht0)).continuousWithinAt
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma integrableOn_Ioc_error {s : ℂ} (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ))
      (Set.Ioc (N : ℝ) (M : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 ?_
  · have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioc (N : ℝ) (M : ℝ)) := by
      intro t ht
      have ht0 : t ≠ 0 := by
        have : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
        exact this.ne'
      exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0)).continuousWithinAt
    have hmeas : Measurable (fun t : ℝ => ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)) := by
      measurability
    exact hcont.aestronglyMeasurable measurableSet_Ioc |>.mul hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
    have hfl1 : 0 ≤ 1 - (t - (⌊t⌋₊ : ℝ)) := by
      have := Nat.lt_floor_add_one t; linarith
    have hfl2 : 1 - (t - (⌊t⌋₊ : ℝ)) ≤ 1 := by
      have := Nat.floor_le (le_of_lt ht0); linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hfl1]
    have hpow : t ^ (-s.re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_trans hN1 ht.1.le) (by linarith)
    calc t ^ (-s.re - 1) * (1 - (t - (⌊t⌋₊ : ℝ)))
        ≤ t ^ (-s.re - 1) * 1 :=
          mul_le_mul_of_nonneg_left hfl2 (Real.rpow_nonneg ht0.le _)
      _ = t ^ (-s.re - 1) := mul_one _
      _ ≤ 1 := hpow

/-- Split the floor-weighted integral into the exact main term and a bounded error. -/
private lemma integral_split (s : ℂ) (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∫ t in Set.Ioc (N : ℝ) (M : ℝ),
        (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1))
      = (∫ t in Set.Ioc (N : ℝ) (M : ℝ), (t : ℂ) ^ (-s))
        + (∫ t in Set.Ioc (N : ℝ) (M : ℝ),
            (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpt : ∀ t ∈ Set.Ioc (N : ℝ) (M : ℝ),
      (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1)
        = (t : ℂ) ^ (-s) + (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
    have ht0c : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hpow : (t : ℂ) ^ (-s - 1) * (t : ℂ) = (t : ℂ) ^ (-s) := by
      have h := Complex.cpow_add (-s - 1) (1 : ℂ) ht0c
      rw [Complex.cpow_one] at h
      rw [← h]
      congr 1; ring
    have hcast : (((⌊t⌋₊ : ℝ) : ℂ) + 1)
        = (t : ℂ) + ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, mul_add, hpow]
  have hg : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioc (N : ℝ) (M : ℝ)) :=
    integrableOn_Ioc_cpow hs hN hNM
  have hh : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ))
      (Set.Ioc (N : ℝ) (M : ℝ)) :=
    integrableOn_Ioc_error hs hN hNM
  rw [← MeasureTheory.integral_add hg hh]
  exact setIntegral_congr_fun measurableSet_Ioc hpt

private lemma integral_Ioc_cpow_neg {s : ℂ} (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∫ t in Set.Ioc (N : ℝ) (M : ℝ), (t : ℂ) ^ (-s))
      = ((M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
  have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [← intervalIntegral.integral_of_le hNM']
  rw [integral_cpow (Or.inr ⟨?_, ?_⟩)]
  · simp only [Complex.ofReal_natCast]
    have e1 : -s + 1 = 1 - s := by ring
    rw [e1]
  · intro h
    have hs1 : s = 1 := by
      have := congrArg Neg.neg h
      simpa using this
    rw [hs1] at hs
    norm_num at hs
  · rw [Set.uIcc_of_le hNM']
    simp only [Set.mem_Icc, not_and_or]
    left; exact not_le.mpr hNpos

private lemma integral_Ioc_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∫ t in Set.Ioc (N : ℝ) (M : ℝ), t ^ (-σ - 1)) ≤ (N : ℝ) ^ (-σ) / σ := by
  have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [← intervalIntegral.integral_of_le hNM']
  rw [integral_rpow (Or.inr ⟨?_, ?_⟩)]
  · have e1 : -σ - 1 + 1 = -σ := by ring
    rw [e1]
    have hσ0 : σ ≠ 0 := by linarith
    rw [show ((M : ℝ) ^ (-σ) - (N : ℝ) ^ (-σ)) / (-σ)
        = ((N : ℝ) ^ (-σ) - (M : ℝ) ^ (-σ)) / σ by field_simp; ring]
    rw [div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < σ)]
    linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (M : ℝ) by positivity) (-σ)]
  · intro h
    have : σ = 0 := by linarith
    linarith
  · rw [Set.uIcc_of_le hNM']
    simp only [Set.mem_Icc, not_and_or]
    left; exact not_le.mpr hNpos

private lemma norm_error_integral_le {s : ℂ} (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ‖∫ t in Set.Ioc (N : ℝ) (M : ℝ),
        (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
      ≤ (N : ℝ) ^ (-s.re) / s.re := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have herr : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ))
      (Set.Ioc (N : ℝ) (M : ℝ)) := integrableOn_Ioc_error hs hN hNM
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioc (N : ℝ) (M : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Icc (N : ℝ) (M : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
      exact (Real.continuousAt_rpow_const t (-s.re - 1) (Or.inl ht0.ne')).continuousWithinAt
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  calc ‖∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
      ≤ ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          ‖(t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioc (N : ℝ) (M : ℝ), t ^ (-s.re - 1) := by
        refine setIntegral_mono_on herr.norm hpow measurableSet_Ioc ?_
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
        have hfl1 : 0 ≤ 1 - (t - (⌊t⌋₊ : ℝ)) := by
          have := Nat.lt_floor_add_one t; linarith
        have hfl2 : 1 - (t - (⌊t⌋₊ : ℝ)) ≤ 1 := by
          have := Nat.floor_le (le_of_lt ht0); linarith
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hfl1]
        calc t ^ (-s.re - 1) * (1 - (t - (⌊t⌋₊ : ℝ)))
            ≤ t ^ (-s.re - 1) * 1 :=
              mul_le_mul_of_nonneg_left hfl2 (Real.rpow_nonneg ht0.le _)
          _ = t ^ (-s.re - 1) := mul_one _
    _ ≤ (N : ℝ) ^ (-s.re) / s.re := integral_Ioc_rpow_neg_le hs hN hNM

private lemma tail_bound {s : ℂ} (hs : 1 < s.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖riemannZeta s - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
      ≤ 2 / ‖s - 1‖ + 1 + (N : ℝ) ^ (-s.re)
        + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsne : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  set a : ℕ → ℂ := fun k => 1 / (k : ℂ) ^ s with ha_def
  have ha : ∀ k : ℕ, a k = (k : ℂ) ^ (-s) := by
    intro k
    simp only [ha_def, Complex.cpow_neg, div_eq_mul_inv, one_mul]
  have hsum : HasSum a (riemannZeta s) := hasSum_one_div_cpow hs
  have hrange : (∑ k ∈ Finset.range (N + 1), a k) = ∑ k ∈ Finset.Icc 1 N, a k := by
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have h0 : a 0 = 0 := by
      rw [ha_def]
      simp [Complex.zero_cpow hs0]
    rw [h0, zero_add]
  -- limit of partial sums over Ioc N M
  have hlim_sum : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + 1), a k) atTop
      (𝓝 (riemannZeta s)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_tail : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Ioc N M, a k) atTop
      (𝓝 (riemannZeta s - ∑ k ∈ Finset.Icc 1 N, a k)) := by
    have h2 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range (M + 1), a k)
        - (∑ k ∈ Finset.range (N + 1), a k)) atTop
        (𝓝 (riemannZeta s - ∑ k ∈ Finset.range (N + 1), a k)) :=
      hlim_sum.sub tendsto_const_nhds
    rw [hrange] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    have hsplit : ∑ k ∈ Finset.Ioc N M, a k
        = (∑ k ∈ Finset.range (M + 1), a k) - (∑ k ∈ Finset.Icc 1 N, a k) := by
      have hIco : Finset.Ico (N + 1) (M + 1) = Finset.Ioc N M := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
      rw [← hrange, ← Finset.sum_Ico_eq_sub a (Nat.succ_le_succ hM), hIco]
    exact hsplit.symm
  -- the tail expression tends to the same limit
  have hE : Tendsto (fun M : ℕ =>
        (M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
          + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1)) atTop
      (𝓝 (riemannZeta s - ∑ k ∈ Finset.Icc 1 N, a k)) := by
    refine hlim_tail.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    have h1 : (∑ k ∈ Finset.Ioc N M, a k) = ∑ k ∈ Finset.Ioc N M, (k : ℂ) ^ (-s) := by
      exact Finset.sum_congr rfl (fun k _ => ha k)
    rw [h1]
    exact abel_identity s hs N M hN hM
  -- uniform bound on the terms
  have hbound : ∀ M : ℕ, N ≤ M →
      ‖(M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
          + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1)‖
        ≤ 2 / ‖s - 1‖ + 1 + (N : ℝ) ^ (-s.re)
          + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
    intro M hM
    have hEeq : (M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
        + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
            (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1)
        = ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
          + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)
          + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ) := by
      rw [integral_split s hs hN hM, integral_Ioc_cpow_neg hs hN hM]
      have halg := E_algebra (s := s) hsne (N := N) (M := M) (by omega) (by omega)
      rw [mul_add]
      linear_combination halg
    rw [hEeq]
    have h1 : ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)‖ ≤ 2 / ‖s - 1‖ := by
      rw [norm_div, div_le_div_iff_of_pos_right (norm_pos_iff.mpr (sub_ne_zero.mpr hsne))]
      have hNt : ‖(N : ℂ) ^ (1 - s)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
        simp only [Complex.sub_re, Complex.one_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
      have hMt : ‖(M : ℂ) ^ (1 - s)‖ ≤ 1 := by
        have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hNpos (by exact_mod_cast hM)
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := le_trans hN1 (by exact_mod_cast hM)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
        simp only [Complex.sub_re, Complex.one_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
      calc ‖(N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)‖
          ≤ ‖(N : ℂ) ^ (1 - s)‖ + ‖(M : ℂ) ^ (1 - s)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hNt hMt
        _ = 2 := by norm_num
    have h2 : ‖(M : ℂ) ^ (-s)‖ ≤ 1 := by
      have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hNpos (by exact_mod_cast hM)
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := le_trans hN1 (by exact_mod_cast hM)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
      simp only [Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
    have h3 : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
      simp
    have h4 : ‖s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
        ≤ ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_error_integral_le hs hN hM) (norm_nonneg s)
    have h4' : ‖s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
        ≤ ‖s‖ * (‖(N : ℂ) ^ (-s)‖ / s.re) := by
      rw [h3]; exact h4
    have hnorm_le : ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
          + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)‖
        ≤ ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)‖
          + ‖(M : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (-s)‖ := by
      calc ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
              + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)‖
          ≤ ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
              + (M : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (-s)‖ := norm_sub_le _ _
        _ ≤ ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)‖
              + ‖(M : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (-s)‖ := by
            linarith [norm_add_le (((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1))
              ((M : ℂ) ^ (-s))]
    calc ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
          + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)
          + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
        ≤ ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
            + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)‖
          + ‖s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)‖
            + ‖(M : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (-s)‖)
          + ‖s‖ * (‖(N : ℂ) ^ (-s)‖ / s.re) := add_le_add hnorm_le h4'
      _ ≤ 2 / ‖s - 1‖ + 1 + (N : ℝ) ^ (-s.re)
            + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
          rw [h3]
          linarith
  have hfinal := le_of_tendsto_of_tendsto hE.norm tendsto_const_nhds
    (by filter_upwards [eventually_ge_atTop N] with M hM; exact hbound M hM)
  simpa [a] using hfinal


private lemma sum_norm_le_harmonic {s : ℂ} (hs : 1 < s.re) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖ ≤ 1 + Real.log N := by
  have h1 : ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
      ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
    calc ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
        ≤ ∑ k ∈ Finset.Icc 1 N, ‖1 / (k : ℂ) ^ s‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Icc.mp hk).1
            exact_mod_cast this
          have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le one_pos hk1
          rw [norm_div, norm_one, one_div, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
          rw [← Real.rpow_neg hkpos.le, ← Real.rpow_neg_one (k : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  calc ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
      ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := h1
    _ = (harmonic N : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp [Rat.cast_inv]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N

private lemma zeta_norm_le_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ (8 / Real.log 2 + 2) * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := by
  set N : ℕ := ⌊|s.im|⌋₊ + 2 with hNdef
  have hN1nat : 1 ≤ N := by omega
  have hN2nat : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1nat
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2nat
  have hNge : |s.im| ≤ (N : ℝ) := by
    have hfl := Nat.floor_le (show (0 : ℝ) ≤ |s.im| by positivity)
    have hfl2 := Nat.lt_floor_add_one |s.im|
    have hcast : (N : ℝ) = (⌊|s.im|⌋₊ : ℝ) + 2 := by simp [hNdef]
    linarith
  have hNle : (N : ℝ) ≤ |s.im| + 2 := by
    have hfl := Nat.floor_le (show (0 : ℝ) ≤ |s.im| by positivity)
    have hcast : (N : ℝ) = (⌊|s.im|⌋₊ : ℝ) + 2 := by simp [hNdef]
    linarith
  have hlogN : Real.log (N : ℝ) ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log hNpos hNle
  have htail := tail_bound hs N hN1nat
  have hsum := sum_norm_le_harmonic hs N
  have hσpos : 0 < s.re := by linarith
  have hNpow_le_one : (N : ℝ) ^ (-s.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hnorm_s : ‖s‖ ≤ s.re + (N : ℝ) := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.re| = s.re := abs_of_pos hσpos
    linarith
  have hNpow_le : (N : ℝ) ^ (-s.re) ≤ (N : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hterm : ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) ≤ 2 := by
    have hfrac : (N : ℝ) ^ (-s.re) / s.re ≤ ((N : ℝ)⁻¹) / s.re :=
      div_le_div_of_nonneg_right hNpow_le hσpos.le
    have hc : 0 ≤ (N : ℝ) ^ (-s.re) / s.re :=
      div_nonneg (Real.rpow_nonneg hNpos.le _) hσpos.le
    have hb : 0 ≤ s.re + (N : ℝ) := by positivity
    calc ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re)
        ≤ (s.re + (N : ℝ)) * ((N : ℝ)⁻¹ / s.re) :=
          mul_le_mul hnorm_s hfrac hc hb
      _ = (s.re + (N : ℝ)) / ((N : ℝ) * s.re) := by field_simp
      _ ≤ 2 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) * s.re)]
          nlinarith [hNpos, hσpos, hN2, show (1 : ℝ) ≤ s.re by linarith]
  have hmain : ‖riemannZeta s‖ ≤ Real.log (|s.im| + 2) + 7 + 2 / ‖s - 1‖ := by
    have hsplit : riemannZeta s
        = (riemannZeta s - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s)
          + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s := by ring
    rw [hsplit]
    calc ‖(riemannZeta s - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s)
          + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
        ≤ ‖riemannZeta s - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
          + ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖ := norm_add_le _ _
      _ ≤ (2 / ‖s - 1‖ + 1 + (N : ℝ) ^ (-s.re)
            + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re)) + (1 + Real.log N) :=
          add_le_add htail hsum
      _ ≤ Real.log (|s.im| + 2) + 7 + 2 / ‖s - 1‖ := by
          have := hlogN
          linarith [hNpow_le_one, hterm]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_le_log (by norm_num)
    linarith [abs_nonneg s.im]
  have h8 : (8 : ℝ) ≤ (8 / Real.log 2) * Real.log (|s.im| + 2) := by
    calc (8 : ℝ) = (8 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (8 / Real.log 2) * Real.log (|s.im| + 2) := by
          apply mul_le_mul_of_nonneg_left hL (by positivity)
  have hD : 0 ≤ 1 / ‖s - 1‖ := by positivity
  have hbig : Real.log (|s.im| + 2) + 7 + 2 / ‖s - 1‖
      ≤ (8 / Real.log 2 + 2) * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := by
    have hR : (8 / Real.log 2 + 2) * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖)
        = (8 / Real.log 2) * Real.log (|s.im| + 2) + 2 * Real.log (|s.im| + 2)
          + (8 / Real.log 2) * (1 / ‖s - 1‖) + 2 * (1 / ‖s - 1‖) := by ring
    rw [hR, show 2 / ‖s - 1‖ = 2 * (1 / ‖s - 1‖) by ring]
    have hD2 : 0 ≤ (8 / Real.log 2) * (1 / ‖s - 1‖) := by positivity
    have hD3 : 0 ≤ 2 * (1 / ‖s - 1‖) := by positivity
    have hLnonneg : 0 ≤ Real.log (|s.im| + 2) := le_of_lt (lt_of_lt_of_le hlog2pos hL)
    linarith [h8, hD2, hD3, hLnonneg]
  exact le_trans hmain hbig

private lemma zeta_norm_le_of_re_eq_one {s : ℂ} (hre : s.re = 1) (hne : s ≠ 1) :
    ‖riemannZeta s‖ ≤ (8 / Real.log 2 + 2) * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := by
  set C : ℝ := 8 / Real.log 2 + 2 with hC
  set seq : ℕ → ℂ := fun n => s + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hseqdef
  have hseq : Tendsto seq atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
      refine h.congr (fun n => ?_)
      push_cast; ring
    have h2 := h1.const_add s
    simpa [hseqdef] using h2
  have hre_gt : ∀ n : ℕ, 1 < (seq n).re := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hseqdef, Complex.add_re, Complex.ofReal_re, hre]
    linarith
  have him : ∀ n : ℕ, (seq n).im = s.im := by
    intro n
    simp [hseqdef]
  have hL : Tendsto (fun n : ℕ => ‖riemannZeta (seq n)‖) atTop (𝓝 ‖riemannZeta s‖) := by
    have hζ : Tendsto (fun n : ℕ => riemannZeta (seq n)) atTop (𝓝 (riemannZeta s)) :=
      (differentiableAt_riemannZeta hne).continuousAt.tendsto.comp hseq
    exact hζ.norm
  have hD : Tendsto (fun n : ℕ => 1 / ‖seq n - 1‖) atTop (𝓝 (1 / ‖s - 1‖)) := by
    have hnorm : Tendsto (fun n : ℕ => ‖seq n - 1‖) atTop (𝓝 ‖s - 1‖) :=
      (hseq.sub_const 1).norm
    have hpos : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    exact tendsto_const_nhds.div hnorm hpos
  have hR : Tendsto (fun n : ℕ => C * (Real.log (|(seq n).im| + 2) + 1 / ‖seq n - 1‖)) atTop
      (𝓝 (C * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖))) := by
    simp only [him]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add hD)
  have hbound : ∀ n : ℕ, ‖riemannZeta (seq n)‖
      ≤ C * (Real.log (|(seq n).im| + 2) + 1 / ‖seq n - 1‖) := by
    intro n
    exact zeta_norm_le_of_one_lt (hre_gt n)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hbound)

/-- Uniform growth bound for `ζ` on `Re s ≥ 1`, with the pole term at `s = 1`. -/
theorem exists_growth_bound_with_pole :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 / Real.log 2 + 2, by positivity, ?_⟩
  intro s hs hne
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact zeta_norm_le_of_one_lt hlt
  · exact zeta_norm_le_of_re_eq_one heq.symm hne

/-- Uniform growth bound `‖ζ(σ + i t)‖ ≤ C log(|t| + 2)` for `σ ≥ 1` and `|t| ≥ 1`. -/
theorem exists_growth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * Real.log (|s.im| + 2) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C₀, hC₀pos, hC₀⟩ := exists_growth_bound_with_pole
  refine ⟨C₀ * (1 + 1 / Real.log 2), by positivity, ?_⟩
  intro s hs hsi
  have hne : s ≠ 1 := by
    intro h; rw [h] at hsi; simp at hsi; norm_num at hsi
  have hL : Real.log 2 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_le_log (by norm_num)
    linarith [abs_nonneg s.im]
  have hlogpos : 0 < Real.log (|s.im| + 2) := lt_of_lt_of_le hlog2pos hL
  have hnorm_ge : 1 ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    have him : (s - 1).im = s.im := by simp
    rw [him] at this
    linarith
  have hinv : 1 / ‖s - 1‖ ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hnorm_ge
  have hratio : 1 ≤ Real.log (|s.im| + 2) / Real.log 2 := by
    rw [one_le_div hlog2pos]
    exact hL
  have hlin : Real.log (|s.im| + 2) + 1 / ‖s - 1‖
      ≤ (1 + 1 / Real.log 2) * Real.log (|s.im| + 2) := by
    have h1 : Real.log (|s.im| + 2) / Real.log 2
        = (1 / Real.log 2) * Real.log (|s.im| + 2) := by ring
    nlinarith [hlogpos, hlog2pos, hinv, hratio, h1]
  calc ‖riemannZeta s‖
      ≤ C₀ * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := hC₀ s hs hne
    _ ≤ C₀ * ((1 + 1 / Real.log 2) * Real.log (|s.im| + 2)) := by
        apply mul_le_mul_of_nonneg_left hlin hC₀pos.le
    _ = (C₀ * (1 + 1 / Real.log 2)) * Real.log (|s.im| + 2) := by ring

end

end PowerfulDensityZ5

open Complex Filter Topology MeasureTheory
open scoped LSeries.notation

namespace PowerfulDensityZ9

noncomputable section

/-- Segment mean-value bound for `ζ` from a zero: if `ζ(β + i t) = 0` and
`‖ζ'(u + i t)‖ ≤ M` on `u ∈ [β, σ]`, then `‖ζ(σ + i t)‖ ≤ M * (σ - β)`. -/
theorem norm_zeta_sub_zero_le {β σ t M : ℝ} (hβσ : β ≤ σ)
    (hz : riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0)
    (hM : ∀ u ∈ Set.Icc β σ, ‖deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ))‖ ≤ M)
    (hdiff : ∀ u ∈ Set.Icc β σ, ((u : ℂ) + Complex.I * (t : ℂ)) ≠ 1) :
    ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ M * (σ - β) := by
  set f : ℝ → ℂ := fun u => riemannZeta ((u : ℂ) + Complex.I * (t : ℂ)) with hf
  have hγ : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (u : ℂ) + Complex.I * (t : ℂ)) (1 : ℂ) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) u :=
      Complex.ofRealCLM.hasDerivAt (x := u)
    exact h1.add_const (Complex.I * (t : ℂ))
  have hderiv : ∀ u ∈ Set.Icc β σ, DifferentiableAt ℝ f u := by
    intro u hu
    have h2 : HasDerivAt f (deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ)) * 1) u := by
      have h := (differentiableAt_riemannZeta (hdiff u hu)).hasDerivAt.comp u (hγ u)
      simpa [hf, Function.comp_def] using h
    exact h2.differentiableAt
  have hbound : ∀ u ∈ Set.Icc β σ, ‖deriv f u‖ ≤ M := by
    intro u hu
    have h2 : HasDerivAt f (deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ)) * 1) u := by
      have h := (differentiableAt_riemannZeta (hdiff u hu)).hasDerivAt.comp u (hγ u)
      simpa [hf, Function.comp_def] using h
    rw [h2.deriv, mul_one]
    exact hM u hu
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.Icc β σ) (C := M)
    hderiv hbound (convex_Icc β σ) (Set.left_mem_Icc.mpr hβσ) (Set.right_mem_Icc.mpr hβσ)
  have hfβ : f β = 0 := hz
  rw [hfβ, sub_zero] at h
  have hnorm : ‖σ - β‖ = σ - β := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [hnorm] at h
  exact h

private lemma deriv_bound_at {C : ℝ}
    (hderiv : ∀ s : ℂ, 1 - 1 / Real.log (|s.im| + 2) ≤ s.re → 4 ≤ |s.im| →
      ‖deriv riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ 2)
    {u t : ℝ} (hu : 1 - 1 / Real.log (|t| + 2) ≤ u) (ht : 4 ≤ |t|) :
    ‖deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ))‖ ≤ C * (Real.log (|t| + 2)) ^ 2 := by
  have h := hderiv ((u : ℂ) + Complex.I * (t : ℂ)) (by simpa using hu) (by simpa using ht)
  simpa using h

/-- **Z9**: the quantitative zero-free region `Re s ≥ 1 - c / log(|Im s| + 2)^10`,
conditional on the strip derivative growth bound `‖ζ'(s)‖ ≤ C log(|Im s| + 2)^2` on
`Re s ≥ 1 - 1/log(|Im s| + 2)`. -/
theorem exists_zero_free_region_of_deriv_growth
    (C : ℝ) (hC : 0 < C)
    (hderiv : ∀ s : ℂ, 1 - 1 / Real.log (|s.im| + 2) ≤ s.re → 4 ≤ |s.im| →
      ‖deriv riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 →
      1 - c / (Real.log (|s.im| + 2)) ^ 10 ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨C0, hC0pos, hC0⟩ := PowerfulDensityZ5.exists_growth_bound_with_pole
  obtain ⟨C1, hC1pos, hC1⟩ := PowerfulDensityZ5.exists_growth_bound
  obtain ⟨cb, hcbpos, hcb⟩ := PowerfulDensityZ4.exists_zero_free_strip 5
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  set c : ℝ := min (min (Real.log 5 / (512 * C0 ^ 3 * C ^ 4 * C1)) (cb * (Real.log 2) ^ 10))
                   (min ((Real.log 5) ^ 9) ((Real.log 5) ^ 10 / 2)) with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    have h1 : 0 < Real.log 5 / (512 * C0 ^ 3 * C ^ 4 * C1) := by positivity
    have h2 : 0 < cb * (Real.log 2) ^ 10 := by positivity
    have h3 : 0 < (Real.log 5) ^ 9 := by positivity
    have h4 : 0 < (Real.log 5) ^ 10 / 2 := by positivity
    exact lt_min (lt_min h1 h2) (lt_min h3 h4)
  have hc_le1 : c ≤ Real.log 5 / (512 * C0 ^ 3 * C ^ 4 * C1) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hc_le2 : c ≤ cb * (Real.log 2) ^ 10 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hc_le3 : c ≤ (Real.log 5) ^ 9 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le4 : c ≤ (Real.log 5) ^ 10 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hcpos, ?_⟩
  intro s hs hre
  set t : ℝ := s.im with htdef
  set β : ℝ := s.re with hβdef
  set ell : ℝ := Real.log (|t| + 2) with helldef
  have hellpos : 0 < ell := Real.log_pos (by linarith [abs_nonneg t] : (1 : ℝ) < |t| + 2)
  have hellge2 : Real.log 2 ≤ ell := by
    rw [helldef]; exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hre' : 1 - c / ell ^ 10 ≤ β := by
    simpa [hβdef, htdef, helldef] using hre
  by_cases hsmall : |t| ≤ 5
  · -- bounded imaginary range: use the fixed-strip result Z4
    refine hcb s hs ?_ hsmall
    have hell10 : (Real.log 2) ^ 10 ≤ ell ^ 10 := pow_le_pow_left₀ hlog2.le hellge2 10
    have hdiv : c / ell ^ 10 ≤ cb := by
      rw [div_le_iff₀ (by positivity)]
      calc c ≤ cb * (Real.log 2) ^ 10 := hc_le2
        _ ≤ cb * ell ^ 10 := by
            apply mul_le_mul_of_nonneg_left hell10 hcbpos.le
    linarith
  · -- unbounded range
    have ht3 : 5 < |t| := lt_of_not_ge hsmall
    have ht2 : 4 ≤ |t| := by linarith
    have hellge5 : Real.log 5 ≤ ell := by
      rw [helldef]; exact Real.log_le_log (by norm_num) (by linarith)
    have hell9 : (Real.log 5) ^ 9 ≤ ell ^ 9 := pow_le_pow_left₀ hlog5.le hellge5 9
    have hell10' : (Real.log 5) ^ 10 ≤ ell ^ 10 := pow_le_pow_left₀ hlog5.le hellge5 10
    set d : ℝ := c / ell ^ 10 with hddef
    have hdpos : 0 < d := by rw [hddef]; positivity
    have hdle_half : d ≤ 1 / 2 := by
      rw [hddef]
      have h1 : (1 : ℝ) / 2 = (ell ^ 10 / 2) / ell ^ 10 := by
        field_simp
      rw [h1, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < ell ^ 10)]
      linarith [hc_le4, hell10']
    have hdle_inv : d ≤ 1 / ell := by
      have heq : (1 : ℝ) / ell = ell ^ 9 / ell ^ 10 := by
        field_simp
      rw [heq, hddef, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < ell ^ 10)]
      calc c ≤ (Real.log 5) ^ 9 := hc_le3
        _ ≤ ell ^ 9 := hell9
    intro hz
    -- β < 1
    have hβlt1 : β < 1 := by
      rcases lt_or_ge β 1 with h | h
      · exact h
      · exact absurd hz (riemannZeta_ne_zero_of_one_le_re h)
    have hβge : 1 - d ≤ β := by simpa [hddef] using hre'
    have hβhalf : (1 : ℝ) / 2 ≤ β := by linarith
    set σ : ℝ := 1 + d with hσdef
    have hσgt1 : 1 < σ := by rw [hσdef]; linarith
    have hz' : riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 := by
      have hs_eq : ((β : ℂ) + Complex.I * (t : ℂ)) = s := by
        apply Complex.ext <;> simp [hβdef, htdef]
      rw [hs_eq]; exact hz
    -- upper bound on ‖ζ(σ + i t)‖ via the mean value theorem
    have hsmall_zeta : ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ 2 * d * C * ell ^ 2 := by
      have hseg := norm_zeta_sub_zero_le (β := β) (σ := σ) (t := t) (M := C * ell ^ 2)
        (by rw [hσdef]; linarith) hz' ?_ ?_
      · refine le_trans hseg ?_
        have hdiff_le : σ - β ≤ 2 * d := by rw [hσdef]; linarith
        have hCL : 0 ≤ C * ell ^ 2 := by positivity
        calc (C * ell ^ 2) * (σ - β) ≤ (C * ell ^ 2) * (2 * d) := by
              apply mul_le_mul_of_nonneg_left hdiff_le hCL
          _ = 2 * d * C * ell ^ 2 := by ring
      · intro u hu
        apply deriv_bound_at hderiv _ ht2
        have h1 : 1 - d ≤ u := le_trans hβge hu.1
        have h2 : d ≤ 1 / ell := hdle_inv
        rw [helldef] at h2
        linarith
      · intro u hu
        have him : ((u : ℂ) + Complex.I * (t : ℂ)).im = t := by simp
        intro h1
        have := congrArg Complex.im h1
        simp only [Complex.one_im, him] at this
        have habs : |t| = 0 := abs_eq_zero.mpr this
        linarith
    -- lower bound on ‖ζ(σ + i t)‖ from the 3-4-1 inequality
    have hprod := PowerfulDensityZ4.zeta_product_ge_one σ hσgt1 t
    have hprod' : 1 ≤ ‖riemannZeta (σ : ℂ)‖ ^ 3 *
        ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
        ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
      simpa only [norm_mul, norm_pow] using hprod
    have hzσ : ‖riemannZeta (σ : ℂ)‖ ≤ 2 * C0 / d := by
      have h := hC0 (σ : ℂ) (by rw [hσdef]; simp; linarith) (by
        rw [hσdef]; simp; intro h1; linarith)
      have hnorm : ‖(σ : ℂ) - 1‖ = d := by
        have : (σ : ℂ) - 1 = (d : ℂ) := by rw [hσdef]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg hdpos.le]
      have him : (σ : ℂ).im = 0 := by simp
      rw [hnorm, him] at h
      simp only [abs_zero, zero_add] at h
      have hinv : 1 ≤ 1 / d := by rw [le_div_iff₀ hdpos]; linarith
      calc ‖riemannZeta (σ : ℂ)‖ ≤ C0 * (Real.log 2 + 1 / d) := h
        _ ≤ C0 * (1 + 1 / d) :=
            mul_le_mul_of_nonneg_left (by linarith [hL2]) hC0pos.le
        _ ≤ C0 * (2 * (1 / d)) :=
            mul_le_mul_of_nonneg_left (by linarith [hinv]) hC0pos.le
        _ = 2 * C0 / d := by ring
    have hz2 : ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ ≤ 2 * C1 * ell := by
      have hre1 : 1 ≤ ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re := by
        have : ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re = σ := by simp
        rw [this]; exact hσgt1.le
      have him1 : 1 ≤ |((σ : ℂ) + 2 * Complex.I * (t : ℂ)).im| := by
        have h1 : ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).im = 2 * t := by simp
        rw [h1, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        nlinarith [abs_nonneg t]
      have h := hC1 ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) hre1 him1
      have him2 : |((σ : ℂ) + 2 * Complex.I * (t : ℂ)).im| + 2 = 2 * |t| + 2 := by
        have h1 : ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).im = 2 * t := by simp
        rw [h1, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      rw [him2] at h
      refine le_trans h ?_
      have hlog : Real.log (2 * |t| + 2) ≤ 2 * ell := by
        have hle : 2 * |t| + 2 ≤ (|t| + 2) ^ 2 := by nlinarith [abs_nonneg t]
        have h1 : Real.log (2 * |t| + 2) ≤ Real.log ((|t| + 2) ^ 2) :=
          Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at h1
        rw [helldef]
        exact h1
      calc C1 * Real.log (2 * |t| + 2) ≤ C1 * (2 * ell) := by
            apply mul_le_mul_of_nonneg_left hlog hC1pos.le
        _ = 2 * C1 * ell := by ring
    -- combine: 1 ≤ (2C0/d)^3 (2dCℓ²)^4 (2C1 ℓ) = 256 C0³ C⁴ C1 c / ℓ < 1
    have hpow1 : ‖riemannZeta (σ : ℂ)‖ ^ 3 ≤ (2 * C0 / d) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hzσ 3
    have hpow2 : ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 ≤ (2 * d * C * ell ^ 2) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hsmall_zeta 4
    have hchain : ‖riemannZeta (σ : ℂ)‖ ^ 3 *
        ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
        ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖
        ≤ (2 * C0 / d) ^ 3 * (2 * d * C * ell ^ 2) ^ 4 * (2 * C1 * ell) := by
      have hA : 0 ≤ (2 * C0 / d) ^ 3 := by positivity
      have hB : 0 ≤ (2 * d * C * ell ^ 2) ^ 4 := by positivity
      have hC' : 0 ≤ 2 * C1 * ell := by positivity
      have hAB : ‖riemannZeta (σ : ℂ)‖ ^ 3 *
          ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
          ≤ (2 * C0 / d) ^ 3 * (2 * d * C * ell ^ 2) ^ 4 :=
        mul_le_mul hpow1 hpow2 (by positivity) hA
      exact mul_le_mul hAB hz2 (norm_nonneg _) (by positivity)
    have heq : (2 * C0 / d) ^ 3 * (2 * d * C * ell ^ 2) ^ 4 * (2 * C1 * ell)
        = 256 * C0 ^ 3 * C ^ 4 * C1 * c / ell := by
      rw [hddef]
      field_simp
      ring
    have hlt : 256 * C0 ^ 3 * C ^ 4 * C1 * c / ell < 1 := by
      have hcoef : 0 < 256 * C0 ^ 3 * C ^ 4 * C1 := by positivity
      have hc' : 256 * C0 ^ 3 * C ^ 4 * C1 * c ≤ Real.log 5 / 2 := by
        have h512 : 256 * C0 ^ 3 * C ^ 4 * C1 * (Real.log 5 / (512 * C0 ^ 3 * C ^ 4 * C1))
            = Real.log 5 / 2 := by
          field_simp
          norm_num
        calc 256 * C0 ^ 3 * C ^ 4 * C1 * c
            ≤ 256 * C0 ^ 3 * C ^ 4 * C1 * (Real.log 5 / (512 * C0 ^ 3 * C ^ 4 * C1)) :=
              mul_le_mul_of_nonneg_left hc_le1 hcoef.le
          _ = Real.log 5 / 2 := h512
      have h1 : 256 * C0 ^ 3 * C ^ 4 * C1 * c / ell ≤ (Real.log 5 / 2) / ell :=
        div_le_div_of_nonneg_right hc' hellpos.le
      have h2 : (Real.log 5 / 2) / ell ≤ 1 / 2 := by
        have hrw : (Real.log 5 / 2) / ell = Real.log 5 / (2 * ell) := by ring
        rw [hrw, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hellge5]
      linarith only [h1, h2]
    have h1 := hprod'
    rw [heq] at hchain
    linarith only [h1, hchain, hlt]

/-- The quantitative zero-free region with exponent `10`, conditional on the strip
derivative bound. -/
theorem exists_zero_free_region_quantitative
    (hstrip : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 - 1 / Real.log (|s.im| + 2) ≤ s.re → 4 ≤ |s.im| →
      ‖deriv riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2)) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 →
      1 - c / (Real.log (|s.im| + 2)) ^ 10 ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨C, hC, h⟩ := hstrip
  exact exists_zero_free_region_of_deriv_growth C hC h

/-- From the strip value bound `‖ζ(s)‖ ≤ C log(|Im s| + 2)` on `Re s ≥ 1 - 2/log(|Im s| + 2)`
one gets the strip derivative bound by Cauchy's estimate. -/
theorem exists_deriv_growth_of_strip_growth
    (C : ℝ) (hC : 0 < C)
    (h : ∀ s : ℂ, 1 - 2 / Real.log (|s.im| + 2) ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * Real.log (|s.im| + 2)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ s : ℂ, 1 - 1 / Real.log (|s.im| + 2) ≤ s.re → 4 ≤ |s.im| →
      ‖deriv riemannZeta s‖ ≤ C' * (Real.log (|s.im| + 2)) ^ 2 := by
  refine ⟨16 * C, by positivity, ?_⟩
  intro s hs ht
  set t : ℝ := s.im with htdef
  set ell : ℝ := Real.log (|t| + 2) with hLdef
  have hLge : Real.log 6 ≤ ell := by
    rw [hLdef]; exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hlog6 : 1 < Real.log 6 := by
    have h2 : Real.exp 1 < 6 := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 6)).mpr h2
  have hL1 : 1 < ell := lt_of_lt_of_le hlog6 hLge
  have hLpos : 0 < ell := by linarith
  set R : ℝ := 1 / (8 * ell) with hRdef
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hRle : R ≤ 1 / 8 := by
    rw [hRdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hre_s : 1 - 1 / ell ≤ s.re := by simpa [htdef, hLdef] using hs
  -- every point of the closed ball is away from the pole 1
  have hne1 : ∀ z ∈ Metric.closedBall s R, z ≠ 1 := by
    intro z hz hz1
    have hdist : ‖z - s‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz; exact hz
    have him : |z.im - t| ≤ ‖z - s‖ := Complex.abs_im_le_norm (z - s)
    have hzim : z.im = 0 := by rw [hz1]; simp
    have : |t| ≤ R := by
      have him' : |0 - t| ≤ ‖z - s‖ := by simpa [hzim] using him
      have h1 : |0 - t| ≤ R := le_trans him' hdist
      simpa using h1
    rw [htdef] at ht
    linarith
  have hdiffOn : DifferentiableOn ℂ riemannZeta (Metric.closedBall s R) := by
    intro z hz
    exact (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hdc : DiffContOnCl ℂ riemannZeta (Metric.ball s R) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (differentiableAt_riemannZeta (hne1 z (Metric.ball_subset_closedBall hz))).differentiableWithinAt
    · rw [closure_ball s hRpos.ne']
      exact hdiffOn.continuousOn
  have hbound : ∀ z ∈ Metric.sphere s R, ‖riemannZeta z‖ ≤ 2 * C * ell := by
    intro z hz
    have hdist : ‖z - s‖ = R := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz; exact hz
    have him1 : |z.im - t| ≤ R := le_trans (Complex.abs_im_le_norm (z - s)) (le_of_eq hdist)
    have hzim_le : |z.im| ≤ |t| + R := by
      have := abs_sub_abs_le_abs_sub z.im t
      linarith
    have hzim_ge : |t| - R ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub t z.im
      have : |t - z.im| = |z.im - t| := abs_sub_comm t z.im
      linarith
    have hzim2 : 2 ≤ |z.im| := by
      rw [htdef] at ht
      linarith
    -- the hypothesis applies at z
    have hlog_le : Real.log (|z.im| + 2) ≤ (16 / 9) * ell := by
      have h1 : |z.im| + 2 ≤ (17 / 16) * (|t| + 2) := by
        have ht2 : (2 : ℝ) ≤ |t| := by rw [htdef] at ht; linarith
        nlinarith [hzim_le, hRle, ht2]
      have hlog := Real.log_le_log (by linarith [abs_nonneg z.im]) h1
      have hlogmul : Real.log ((17 / 16) * (|t| + 2)) = Real.log (17 / 16) + ell := by
        rw [Real.log_mul (by norm_num) (by linarith [abs_nonneg t]), hLdef]
      have hlog17 : Real.log (17 / 16) ≤ 1 / 16 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 16)
        linarith
      rw [hlogmul] at hlog
      nlinarith [hLge, hlog]
    have hre_z : 1 - 2 / Real.log (|z.im| + 2) ≤ z.re := by
      have hre1 : s.re - R ≤ z.re := by
        have := Complex.abs_re_le_norm (z - s)
        have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
          have : (z - s).re = z.re - s.re := by simp
          rw [← this]; exact Complex.abs_re_le_norm (z - s)
        rw [hdist] at h1
        have h3 : -(z.re - s.re) ≤ |z.re - s.re| := neg_le_abs _
        linarith [h1, h3]
      have hlogpos : 0 < Real.log (|z.im| + 2) := by
        apply Real.log_pos; linarith [abs_nonneg z.im]
      have hle : 9 / (8 * ell) ≤ 2 / Real.log (|z.im| + 2) := by
        rw [div_le_div_iff₀ (by positivity) hlogpos]
        have h9 : 9 * Real.log (|z.im| + 2) ≤ 16 * ell := by linarith [hlog_le]
        linarith [h9]
      have hsum : 1 / ell + 1 / (8 * ell) = 9 / (8 * ell) := by field_simp; ring
      have hlow : 1 - 9 / (8 * ell) ≤ s.re - R := by
        rw [hRdef]; linarith [hre_s, hsum]
      linarith [hlow, hle, hre1]
    have h := h z hre_z hzim2
    have hlog2 : Real.log (|z.im| + 2) ≤ 2 * ell := by nlinarith [hlog_le, hLpos]
    calc ‖riemannZeta z‖ ≤ C * Real.log (|z.im| + 2) := h
      _ ≤ C * (2 * ell) := mul_le_mul_of_nonneg_left hlog2 hC.le
      _ = 2 * C * ell := by ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := R)
    (C := 2 * C * ell) (f := riemannZeta) hRpos hdc hbound
  have h16 : (2 * C * ell) / R = 16 * C * ell ^ 2 := by
    rw [hRdef]; field_simp; ring
  rw [h16] at hcauchy
  simpa [htdef, hLdef] using hcauchy

/-- The quantitative zero-free region from the strip value growth bound. -/
theorem exists_zero_free_region_of_strip_growth
    (hstrip : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 - 2 / Real.log (|s.im| + 2) ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * Real.log (|s.im| + 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 →
      1 - c / (Real.log (|s.im| + 2)) ^ 10 ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨C, hC, h⟩ := hstrip
  obtain ⟨C', hC', h'⟩ := exists_deriv_growth_of_strip_growth C hC h
  exact exists_zero_free_region_of_deriv_growth C' hC' h'

end

end PowerfulDensityZ9


/-!
# Z5: uniform growth bound for `ζ` on `Re s ≥ 1`

The literal requested statement

  `exists C > 0, forall s, 1 ≤ s.re → ‖riemannZeta s‖ ≤ C * Real.log (|s.im| + 2)`

is **false** as stated: `ζ(σ) → ∞` as `σ → 1⁺` along the real axis, while
`Real.log (|0| + 2) = Real.log 2` stays fixed.  The correct statements proved here are

* `exists_growth_bound_with_pole`:
  `∃ C > 0, ∀ s, 1 ≤ s.re → s ≠ 1 →
     ‖riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖)`.

* `exists_growth_bound`:
  `∃ C > 0, ∀ s, 1 ≤ s.re → 1 ≤ |s.im| →
     ‖riemannZeta s‖ ≤ C * Real.log (|s.im| + 2)`.

The proof uses Abel summation (Mathlib's `sum_mul_eq_sub_sub_integral_mul'`) with the
cut-off `N = ⌊|Im s|⌋ + 2`:

  `ζ(s) = ∑_{k ≤ N} k^{-s} + N^{1-s}/(s-1) - N^{-s}
          + s ∫_N^∞ t^{-s-1} (1 - (t - ⌊t⌋)) dt`

and bounds the partial sum by `harmonic N ≤ 1 + log N`, the error integral by
`|s| N^{-Re s}/Re s`, and extends from `Re s > 1` to `Re s = 1` by continuity.

Still missing for the full quantitative zero-free region (Z4): a uniform bound on the
logarithmic derivative `ζ'(s)/ζ(s)` near a hypothetical zero on `Re s = 1`
(or the standard Borel–Carathéodory derivative estimate), which turns the fixed-`T`
zero-free strip into the log-shaped region `Re s ≥ 1 - c/log(|Im s| + 2)`.
-/


open Complex Filter Topology MeasureTheory
open scoped LSeries.notation

namespace PowerfulDensityZ10

noncomputable section

private lemma hasDerivAt_cpow_neg {s : ℂ} (hs : s ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-s - 1)) x :=
  hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hs)

/-- Abel summation identity for the Dirichlet series of `ζ`, with the integral
written as `∫ t^{-s-1} (⌊t⌋+1)`. -/
private lemma abel_identity (s : ℂ) (hs : 1 < s.re) (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ k ∈ Finset.Ioc N M, (k : ℂ) ^ (-s)) =
      (M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
        + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
            (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1) := by
  have hs0 : s ≠ 0 := by
    intro h; subst h; norm_num at hs
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiff : ∀ t ∈ Set.Icc (N : ℝ) (M : ℝ),
      DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) ^ (-s)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
    exact (hasDerivAt_cpow_neg hs0 ht0).differentiableAt
  have hint : IntegrableOn (deriv (fun t : ℝ => (t : ℂ) ^ (-s))) (Set.Icc (N : ℝ) (M : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1)) (Set.Icc (N : ℝ) (M : ℝ)) := by
      refine ContinuousOn.const_mul ?_ (-s)
      intro t ht
      have ht0 : t ≠ 0 := by
        have : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
        exact this.ne'
      exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0)).continuousWithinAt
    have hInt : IntegrableOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1))
        (Set.Icc (N : ℝ) (M : ℝ)) :=
      hcont.integrableOn_compact isCompact_Icc
    refine hInt.congr_fun ?_ measurableSet_Icc
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
    exact (hasDerivAt_cpow_neg hs0 ht0).deriv.symm
  have h := sum_mul_eq_sub_sub_integral_mul' (c := fun _ : ℕ => (1 : ℂ))
    (f := fun t : ℝ => (t : ℂ) ^ (-s)) hNM hdiff hint
  have hsum1 : ∀ n : ℕ, (∑ k ∈ Finset.Icc 0 n, (1 : ℂ)) = (n : ℂ) + 1 := by
    intro n
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hsum2 : ∀ t : ℝ,
      (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (1 : ℂ)) = (((⌊t⌋₊ : ℕ) : ℂ) + 1) := by
    intro t
    exact hsum1 ⌊t⌋₊
  simp only [mul_one, hsum1, hsum2, Complex.ofReal_natCast] at h
  have hint_eq : (∫ t in Set.Ioc (N : ℝ) (M : ℝ),
      deriv (fun t : ℝ => (t : ℂ) ^ (-s)) t * (((⌊t⌋₊ : ℕ) : ℂ) + 1))
      = -s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
    rw [(hasDerivAt_cpow_neg hs0 ht0).deriv]
    push_cast
    ring
  rw [hint_eq] at h
  rw [h]
  push_cast
  ring

private lemma hasSum_one_div_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => 1 / (k : ℂ) ^ s) (riemannZeta s) := by
  have h := (Complex.summable_one_div_nat_cpow (p := s)).mpr hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  exact h.hasSum

/-- Pure algebra for the tail expression. -/
private lemma E_algebra {s : ℂ} (hs : s ≠ 1) {N M : ℕ} (hN0 : N ≠ 0) (hM0 : M ≠ 0) :
    (M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
      + s * (((M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s))
    = ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
      + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s) := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hM1 : (M : ℂ) ^ (-s) * (M : ℂ) = (M : ℂ) ^ (1 - s) := by
    have h := Complex.cpow_add (-s) (1 : ℂ) hMc
    rw [Complex.cpow_one] at h
    rw [← h]
    congr 1; ring
  have hN1 : (N : ℂ) ^ (-s) * (N : ℂ) = (N : ℂ) ^ (1 - s) := by
    have h := Complex.cpow_add (-s) (1 : ℂ) hNc
    rw [Complex.cpow_one] at h
    rw [← h]
    congr 1; ring
  have hMX : (M : ℂ) ^ (-s) * ((M : ℂ) + 1) = (M : ℂ) ^ (1 - s) + (M : ℂ) ^ (-s) := by
    rw [mul_add, mul_one, hM1]
  have hNX : (N : ℂ) ^ (-s) * ((N : ℂ) + 1) = (N : ℂ) ^ (1 - s) + (N : ℂ) ^ (-s) := by
    rw [mul_add, mul_one, hN1]
  rw [hMX, hNX]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h1s : (1 : ℂ) - s = -(s - 1) := by ring
  rw [h1s]
  field_simp
  ring

private lemma integrableOn_Ioc_cpow {s : ℂ} (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioc (N : ℝ) (M : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Icc (N : ℝ) (M : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
      exact this.ne'
    exact (Complex.continuousAt_ofReal_cpow_const t (-s) (Or.inr ht0)).continuousWithinAt
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma integrableOn_Ioc_error {s : ℂ} (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ))
      (Set.Ioc (N : ℝ) (M : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 ?_
  · have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioc (N : ℝ) (M : ℝ)) := by
      intro t ht
      have ht0 : t ≠ 0 := by
        have : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
        exact this.ne'
      exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0)).continuousWithinAt
    have hmeas : Measurable (fun t : ℝ => ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)) := by
      measurability
    exact hcont.aestronglyMeasurable measurableSet_Ioc |>.mul hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
    have hfl1 : 0 ≤ 1 - (t - (⌊t⌋₊ : ℝ)) := by
      have := Nat.lt_floor_add_one t; linarith
    have hfl2 : 1 - (t - (⌊t⌋₊ : ℝ)) ≤ 1 := by
      have := Nat.floor_le (le_of_lt ht0); linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hfl1]
    have hpow : t ^ (-s.re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_trans hN1 ht.1.le) (by linarith)
    calc t ^ (-s.re - 1) * (1 - (t - (⌊t⌋₊ : ℝ)))
        ≤ t ^ (-s.re - 1) * 1 :=
          mul_le_mul_of_nonneg_left hfl2 (Real.rpow_nonneg ht0.le _)
      _ = t ^ (-s.re - 1) := mul_one _
      _ ≤ 1 := hpow

/-- Split the floor-weighted integral into the exact main term and a bounded error. -/
private lemma integral_split (s : ℂ) (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∫ t in Set.Ioc (N : ℝ) (M : ℝ),
        (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1))
      = (∫ t in Set.Ioc (N : ℝ) (M : ℝ), (t : ℂ) ^ (-s))
        + (∫ t in Set.Ioc (N : ℝ) (M : ℝ),
            (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpt : ∀ t ∈ Set.Ioc (N : ℝ) (M : ℝ),
      (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1)
        = (t : ℂ) ^ (-s) + (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
    have ht0c : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hpow : (t : ℂ) ^ (-s - 1) * (t : ℂ) = (t : ℂ) ^ (-s) := by
      have h := Complex.cpow_add (-s - 1) (1 : ℂ) ht0c
      rw [Complex.cpow_one] at h
      rw [← h]
      congr 1; ring
    have hcast : (((⌊t⌋₊ : ℝ) : ℂ) + 1)
        = (t : ℂ) + ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, mul_add, hpow]
  have hg : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioc (N : ℝ) (M : ℝ)) :=
    integrableOn_Ioc_cpow hs hN hNM
  have hh : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ))
      (Set.Ioc (N : ℝ) (M : ℝ)) :=
    integrableOn_Ioc_error hs hN hNM
  rw [← MeasureTheory.integral_add hg hh]
  exact setIntegral_congr_fun measurableSet_Ioc hpt

private lemma integral_Ioc_cpow_neg {s : ℂ} (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∫ t in Set.Ioc (N : ℝ) (M : ℝ), (t : ℂ) ^ (-s))
      = ((M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
  have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [← intervalIntegral.integral_of_le hNM']
  rw [integral_cpow (Or.inr ⟨?_, ?_⟩)]
  · simp only [Complex.ofReal_natCast]
    have e1 : -s + 1 = 1 - s := by ring
    rw [e1]
  · intro h
    have hs1 : s = 1 := by
      have := congrArg Neg.neg h
      simpa using this
    rw [hs1] at hs
    norm_num at hs
  · rw [Set.uIcc_of_le hNM']
    simp only [Set.mem_Icc, not_and_or]
    left; exact not_le.mpr hNpos

private lemma integral_Ioc_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∫ t in Set.Ioc (N : ℝ) (M : ℝ), t ^ (-σ - 1)) ≤ (N : ℝ) ^ (-σ) / σ := by
  have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [← intervalIntegral.integral_of_le hNM']
  rw [integral_rpow (Or.inr ⟨?_, ?_⟩)]
  · have e1 : -σ - 1 + 1 = -σ := by ring
    rw [e1]
    have hσ0 : σ ≠ 0 := by linarith
    rw [show ((M : ℝ) ^ (-σ) - (N : ℝ) ^ (-σ)) / (-σ)
        = ((N : ℝ) ^ (-σ) - (M : ℝ) ^ (-σ)) / σ by field_simp; ring]
    rw [div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < σ)]
    linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (M : ℝ) by positivity) (-σ)]
  · intro h
    have : σ = 0 := by linarith
    linarith
  · rw [Set.uIcc_of_le hNM']
    simp only [Set.mem_Icc, not_and_or]
    left; exact not_le.mpr hNpos

private lemma norm_error_integral_le {s : ℂ} (hs : 1 < s.re) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ‖∫ t in Set.Ioc (N : ℝ) (M : ℝ),
        (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
      ≤ (N : ℝ) ^ (-s.re) / s.re := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have herr : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ))
      (Set.Ioc (N : ℝ) (M : ℝ)) := integrableOn_Ioc_error hs hN hNM
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioc (N : ℝ) (M : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Icc (N : ℝ) (M : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1)
      exact (Real.continuousAt_rpow_const t (-s.re - 1) (Or.inl ht0.ne')).continuousWithinAt
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  calc ‖∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
      ≤ ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          ‖(t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioc (N : ℝ) (M : ℝ), t ^ (-s.re - 1) := by
        refine setIntegral_mono_on herr.norm hpow measurableSet_Ioc ?_
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans hN1 ht.1.le)
        have hfl1 : 0 ≤ 1 - (t - (⌊t⌋₊ : ℝ)) := by
          have := Nat.lt_floor_add_one t; linarith
        have hfl2 : 1 - (t - (⌊t⌋₊ : ℝ)) ≤ 1 := by
          have := Nat.floor_le (le_of_lt ht0); linarith
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hfl1]
        calc t ^ (-s.re - 1) * (1 - (t - (⌊t⌋₊ : ℝ)))
            ≤ t ^ (-s.re - 1) * 1 :=
              mul_le_mul_of_nonneg_left hfl2 (Real.rpow_nonneg ht0.le _)
          _ = t ^ (-s.re - 1) := mul_one _
    _ ≤ (N : ℝ) ^ (-s.re) / s.re := integral_Ioc_rpow_neg_le hs hN hNM

private lemma tail_bound {s : ℂ} (hs : 1 < s.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖riemannZeta s - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
      ≤ 2 / ‖s - 1‖ + 1 + (N : ℝ) ^ (-s.re)
        + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsne : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  set a : ℕ → ℂ := fun k => 1 / (k : ℂ) ^ s with ha_def
  have ha : ∀ k : ℕ, a k = (k : ℂ) ^ (-s) := by
    intro k
    simp only [ha_def, Complex.cpow_neg, div_eq_mul_inv, one_mul]
  have hsum : HasSum a (riemannZeta s) := hasSum_one_div_cpow hs
  have hrange : (∑ k ∈ Finset.range (N + 1), a k) = ∑ k ∈ Finset.Icc 1 N, a k := by
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have h0 : a 0 = 0 := by
      rw [ha_def]
      simp [Complex.zero_cpow hs0]
    rw [h0, zero_add]
  -- limit of partial sums over Ioc N M
  have hlim_sum : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + 1), a k) atTop
      (𝓝 (riemannZeta s)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_tail : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Ioc N M, a k) atTop
      (𝓝 (riemannZeta s - ∑ k ∈ Finset.Icc 1 N, a k)) := by
    have h2 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range (M + 1), a k)
        - (∑ k ∈ Finset.range (N + 1), a k)) atTop
        (𝓝 (riemannZeta s - ∑ k ∈ Finset.range (N + 1), a k)) :=
      hlim_sum.sub tendsto_const_nhds
    rw [hrange] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    have hsplit : ∑ k ∈ Finset.Ioc N M, a k
        = (∑ k ∈ Finset.range (M + 1), a k) - (∑ k ∈ Finset.Icc 1 N, a k) := by
      have hIco : Finset.Ico (N + 1) (M + 1) = Finset.Ioc N M := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
      rw [← hrange, ← Finset.sum_Ico_eq_sub a (Nat.succ_le_succ hM), hIco]
    exact hsplit.symm
  -- the tail expression tends to the same limit
  have hE : Tendsto (fun M : ℕ =>
        (M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
          + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1)) atTop
      (𝓝 (riemannZeta s - ∑ k ∈ Finset.Icc 1 N, a k)) := by
    refine hlim_tail.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    have h1 : (∑ k ∈ Finset.Ioc N M, a k) = ∑ k ∈ Finset.Ioc N M, (k : ℂ) ^ (-s) := by
      exact Finset.sum_congr rfl (fun k _ => ha k)
    rw [h1]
    exact abel_identity s hs N M hN hM
  -- uniform bound on the terms
  have hbound : ∀ M : ℕ, N ≤ M →
      ‖(M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
          + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1)‖
        ≤ 2 / ‖s - 1‖ + 1 + (N : ℝ) ^ (-s.re)
          + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
    intro M hM
    have hEeq : (M : ℂ) ^ (-s) * ((M : ℂ) + 1) - (N : ℂ) ^ (-s) * ((N : ℂ) + 1)
        + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
            (t : ℂ) ^ (-s - 1) * ((⌊t⌋₊ : ℝ) + 1)
        = ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
          + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)
          + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ) := by
      rw [integral_split s hs hN hM, integral_Ioc_cpow_neg hs hN hM]
      have halg := E_algebra (s := s) hsne (N := N) (M := M) (by omega) (by omega)
      rw [mul_add]
      linear_combination halg
    rw [hEeq]
    have h1 : ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)‖ ≤ 2 / ‖s - 1‖ := by
      rw [norm_div, div_le_div_iff_of_pos_right (norm_pos_iff.mpr (sub_ne_zero.mpr hsne))]
      have hNt : ‖(N : ℂ) ^ (1 - s)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
        simp only [Complex.sub_re, Complex.one_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
      have hMt : ‖(M : ℂ) ^ (1 - s)‖ ≤ 1 := by
        have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hNpos (by exact_mod_cast hM)
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := le_trans hN1 (by exact_mod_cast hM)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
        simp only [Complex.sub_re, Complex.one_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
      calc ‖(N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)‖
          ≤ ‖(N : ℂ) ^ (1 - s)‖ + ‖(M : ℂ) ^ (1 - s)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hNt hMt
        _ = 2 := by norm_num
    have h2 : ‖(M : ℂ) ^ (-s)‖ ≤ 1 := by
      have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hNpos (by exact_mod_cast hM)
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := le_trans hN1 (by exact_mod_cast hM)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
      simp only [Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
    have h3 : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
      simp
    have h4 : ‖s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
        ≤ ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_error_integral_le hs hN hM) (norm_nonneg s)
    have h4' : ‖s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
          (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
        ≤ ‖s‖ * (‖(N : ℂ) ^ (-s)‖ / s.re) := by
      rw [h3]; exact h4
    have hnorm_le : ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
          + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)‖
        ≤ ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)‖
          + ‖(M : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (-s)‖ := by
      calc ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
              + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)‖
          ≤ ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
              + (M : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (-s)‖ := norm_sub_le _ _
        _ ≤ ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)‖
              + ‖(M : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (-s)‖ := by
            linarith [norm_add_le (((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1))
              ((M : ℂ) ^ (-s))]
    calc ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
          + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)
          + s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖
        ≤ ‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
            + (M : ℂ) ^ (-s) - (N : ℂ) ^ (-s)‖
          + ‖s * ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
              (t : ℂ) ^ (-s - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)‖
            + ‖(M : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (-s)‖)
          + ‖s‖ * (‖(N : ℂ) ^ (-s)‖ / s.re) := add_le_add hnorm_le h4'
      _ ≤ 2 / ‖s - 1‖ + 1 + (N : ℝ) ^ (-s.re)
            + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
          rw [h3]
          linarith
  have hfinal := le_of_tendsto_of_tendsto hE.norm tendsto_const_nhds
    (by filter_upwards [eventually_ge_atTop N] with M hM; exact hbound M hM)
  simpa [a] using hfinal


private lemma sum_norm_le_harmonic {s : ℂ} (hs : 1 < s.re) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖ ≤ 1 + Real.log N := by
  have h1 : ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
      ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
    calc ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
        ≤ ∑ k ∈ Finset.Icc 1 N, ‖1 / (k : ℂ) ^ s‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Icc.mp hk).1
            exact_mod_cast this
          have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le one_pos hk1
          rw [norm_div, norm_one, one_div, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
          rw [← Real.rpow_neg hkpos.le, ← Real.rpow_neg_one (k : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  calc ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
      ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := h1
    _ = (harmonic N : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp [Rat.cast_inv]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N

private lemma zeta_norm_le_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ (8 / Real.log 2 + 2) * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := by
  set N : ℕ := ⌊|s.im|⌋₊ + 2 with hNdef
  have hN1nat : 1 ≤ N := by omega
  have hN2nat : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1nat
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2nat
  have hNge : |s.im| ≤ (N : ℝ) := by
    have hfl := Nat.floor_le (show (0 : ℝ) ≤ |s.im| by positivity)
    have hfl2 := Nat.lt_floor_add_one |s.im|
    have hcast : (N : ℝ) = (⌊|s.im|⌋₊ : ℝ) + 2 := by simp [hNdef]
    linarith
  have hNle : (N : ℝ) ≤ |s.im| + 2 := by
    have hfl := Nat.floor_le (show (0 : ℝ) ≤ |s.im| by positivity)
    have hcast : (N : ℝ) = (⌊|s.im|⌋₊ : ℝ) + 2 := by simp [hNdef]
    linarith
  have hlogN : Real.log (N : ℝ) ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log hNpos hNle
  have htail := tail_bound hs N hN1nat
  have hsum := sum_norm_le_harmonic hs N
  have hσpos : 0 < s.re := by linarith
  have hNpow_le_one : (N : ℝ) ^ (-s.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hnorm_s : ‖s‖ ≤ s.re + (N : ℝ) := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.re| = s.re := abs_of_pos hσpos
    linarith
  have hNpow_le : (N : ℝ) ^ (-s.re) ≤ (N : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hterm : ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) ≤ 2 := by
    have hfrac : (N : ℝ) ^ (-s.re) / s.re ≤ ((N : ℝ)⁻¹) / s.re :=
      div_le_div_of_nonneg_right hNpow_le hσpos.le
    have hc : 0 ≤ (N : ℝ) ^ (-s.re) / s.re :=
      div_nonneg (Real.rpow_nonneg hNpos.le _) hσpos.le
    have hb : 0 ≤ s.re + (N : ℝ) := by positivity
    calc ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re)
        ≤ (s.re + (N : ℝ)) * ((N : ℝ)⁻¹ / s.re) :=
          mul_le_mul hnorm_s hfrac hc hb
      _ = (s.re + (N : ℝ)) / ((N : ℝ) * s.re) := by field_simp
      _ ≤ 2 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) * s.re)]
          nlinarith [hNpos, hσpos, hN2, show (1 : ℝ) ≤ s.re by linarith]
  have hmain : ‖riemannZeta s‖ ≤ Real.log (|s.im| + 2) + 7 + 2 / ‖s - 1‖ := by
    have hsplit : riemannZeta s
        = (riemannZeta s - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s)
          + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s := by ring
    rw [hsplit]
    calc ‖(riemannZeta s - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s)
          + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
        ≤ ‖riemannZeta s - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖
          + ‖∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s‖ := norm_add_le _ _
      _ ≤ (2 / ‖s - 1‖ + 1 + (N : ℝ) ^ (-s.re)
            + ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re)) + (1 + Real.log N) :=
          add_le_add htail hsum
      _ ≤ Real.log (|s.im| + 2) + 7 + 2 / ‖s - 1‖ := by
          have := hlogN
          linarith [hNpow_le_one, hterm]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_le_log (by norm_num)
    linarith [abs_nonneg s.im]
  have h8 : (8 : ℝ) ≤ (8 / Real.log 2) * Real.log (|s.im| + 2) := by
    calc (8 : ℝ) = (8 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (8 / Real.log 2) * Real.log (|s.im| + 2) := by
          apply mul_le_mul_of_nonneg_left hL (by positivity)
  have hD : 0 ≤ 1 / ‖s - 1‖ := by positivity
  have hbig : Real.log (|s.im| + 2) + 7 + 2 / ‖s - 1‖
      ≤ (8 / Real.log 2 + 2) * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := by
    have hR : (8 / Real.log 2 + 2) * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖)
        = (8 / Real.log 2) * Real.log (|s.im| + 2) + 2 * Real.log (|s.im| + 2)
          + (8 / Real.log 2) * (1 / ‖s - 1‖) + 2 * (1 / ‖s - 1‖) := by ring
    rw [hR, show 2 / ‖s - 1‖ = 2 * (1 / ‖s - 1‖) by ring]
    have hD2 : 0 ≤ (8 / Real.log 2) * (1 / ‖s - 1‖) := by positivity
    have hD3 : 0 ≤ 2 * (1 / ‖s - 1‖) := by positivity
    have hLnonneg : 0 ≤ Real.log (|s.im| + 2) := le_of_lt (lt_of_lt_of_le hlog2pos hL)
    linarith [h8, hD2, hD3, hLnonneg]
  exact le_trans hmain hbig

private lemma zeta_norm_le_of_re_eq_one {s : ℂ} (hre : s.re = 1) (hne : s ≠ 1) :
    ‖riemannZeta s‖ ≤ (8 / Real.log 2 + 2) * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := by
  set C : ℝ := 8 / Real.log 2 + 2 with hC
  set seq : ℕ → ℂ := fun n => s + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hseqdef
  have hseq : Tendsto seq atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
      refine h.congr (fun n => ?_)
      push_cast; ring
    have h2 := h1.const_add s
    simpa [hseqdef] using h2
  have hre_gt : ∀ n : ℕ, 1 < (seq n).re := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hseqdef, Complex.add_re, Complex.ofReal_re, hre]
    linarith
  have him : ∀ n : ℕ, (seq n).im = s.im := by
    intro n
    simp [hseqdef]
  have hL : Tendsto (fun n : ℕ => ‖riemannZeta (seq n)‖) atTop (𝓝 ‖riemannZeta s‖) := by
    have hζ : Tendsto (fun n : ℕ => riemannZeta (seq n)) atTop (𝓝 (riemannZeta s)) :=
      (differentiableAt_riemannZeta hne).continuousAt.tendsto.comp hseq
    exact hζ.norm
  have hD : Tendsto (fun n : ℕ => 1 / ‖seq n - 1‖) atTop (𝓝 (1 / ‖s - 1‖)) := by
    have hnorm : Tendsto (fun n : ℕ => ‖seq n - 1‖) atTop (𝓝 ‖s - 1‖) :=
      (hseq.sub_const 1).norm
    have hpos : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    exact tendsto_const_nhds.div hnorm hpos
  have hR : Tendsto (fun n : ℕ => C * (Real.log (|(seq n).im| + 2) + 1 / ‖seq n - 1‖)) atTop
      (𝓝 (C * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖))) := by
    simp only [him]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add hD)
  have hbound : ∀ n : ℕ, ‖riemannZeta (seq n)‖
      ≤ C * (Real.log (|(seq n).im| + 2) + 1 / ‖seq n - 1‖) := by
    intro n
    exact zeta_norm_le_of_one_lt (hre_gt n)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hbound)

/-- Uniform growth bound for `ζ` on `Re s ≥ 1`, with the pole term at `s = 1`. -/
theorem exists_growth_bound_with_pole :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ C * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 / Real.log 2 + 2, by positivity, ?_⟩
  intro s hs hne
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact zeta_norm_le_of_one_lt hlt
  · exact zeta_norm_le_of_re_eq_one heq.symm hne

/-- Uniform growth bound `‖ζ(σ + i t)‖ ≤ C log(|t| + 2)` for `σ ≥ 1` and `|t| ≥ 1`. -/
theorem exists_growth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * Real.log (|s.im| + 2) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C₀, hC₀pos, hC₀⟩ := exists_growth_bound_with_pole
  refine ⟨C₀ * (1 + 1 / Real.log 2), by positivity, ?_⟩
  intro s hs hsi
  have hne : s ≠ 1 := by
    intro h; rw [h] at hsi; simp at hsi; norm_num at hsi
  have hL : Real.log 2 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_le_log (by norm_num)
    linarith [abs_nonneg s.im]
  have hlogpos : 0 < Real.log (|s.im| + 2) := lt_of_lt_of_le hlog2pos hL
  have hnorm_ge : 1 ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    have him : (s - 1).im = s.im := by simp
    rw [him] at this
    linarith
  have hinv : 1 / ‖s - 1‖ ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hnorm_ge
  have hratio : 1 ≤ Real.log (|s.im| + 2) / Real.log 2 := by
    rw [one_le_div hlog2pos]
    exact hL
  have hlin : Real.log (|s.im| + 2) + 1 / ‖s - 1‖
      ≤ (1 + 1 / Real.log 2) * Real.log (|s.im| + 2) := by
    have h1 : Real.log (|s.im| + 2) / Real.log 2
        = (1 / Real.log 2) * Real.log (|s.im| + 2) := by ring
    nlinarith [hlogpos, hlog2pos, hinv, hratio, h1]
  calc ‖riemannZeta s‖
      ≤ C₀ * (Real.log (|s.im| + 2) + 1 / ‖s - 1‖) := hC₀ s hs hne
    _ ≤ C₀ * ((1 + 1 / Real.log 2) * Real.log (|s.im| + 2)) := by
        apply mul_le_mul_of_nonneg_left hlin hC₀pos.le
    _ = (C₀ * (1 + 1 / Real.log 2)) * Real.log (|s.im| + 2) := by ring

end


/-! ## Z10: analytic continuation of the Abel identity to `Re s > 0` -/

/-- The periodic error factor `1 - {t}` (`{t} = t - ⌊t⌋`), in `ℂ`. -/
noncomputable def errF (t : ℝ) : ℂ := ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ)

lemma norm_errF_le_one (t : ℝ) (ht : 0 < t) : ‖errF t‖ ≤ 1 := by
  have h1 : 0 ≤ 1 - (t - (⌊t⌋₊ : ℝ)) := by
    have := Nat.lt_floor_add_one t; linarith
  have h2 : 1 - (t - (⌊t⌋₊ : ℝ)) ≤ 1 := by
    have := Nat.floor_le (le_of_lt ht); linarith
  simp only [errF, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
  linarith

lemma measurable_errF : Measurable errF := by
  unfold errF; measurability

lemma integrableOn_Ioi_errF (s : ℂ) (hs : 0 < s.re) (N : ℕ) (hN : 1 ≤ N) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * errF t) (Set.Ioi (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbound : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s - 1) * errF t)
      (volume.restrict (Set.Ioi (N : ℝ))) := by
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (N : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hNpos ht.le
      exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0.ne')).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi |>.mul measurable_errF.aestronglyMeasurable
  refine Integrable.mono' hbound hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le hNpos ht.le
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have hnorm := norm_errF_le_one t ht0
  calc t ^ (-s.re - 1) * ‖errF t‖ ≤ t ^ (-s.re - 1) * 1 :=
        mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg ht0.le _)
    _ = t ^ (-s.re - 1) := mul_one _

lemma continuousOn_log_ofReal_Ioi (N : ℕ) :
    ContinuousOn (fun t : ℝ => Complex.log (t : ℂ)) (Set.Ioi (N : ℝ)) := by
  refine ContinuousOn.clog (Complex.continuous_ofReal.continuousOn) ?_
  intro t ht
  have ht' : (N : ℝ) < t := ht
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact Complex.ofReal_mem_slitPlane.mpr (by linarith)

lemma hasDerivAt_integral_errF (s : ℂ) (hs : 0 < s.re) (N : ℕ) (hN : 1 ≤ N) :
    HasDerivAt (fun z : ℂ => ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-z - 1) * errF t)
      (∫ t in Set.Ioi (N : ℝ), -((t : ℂ) ^ (-s - 1) * Complex.log (t : ℂ)) * errF t) s := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set μ : Measure ℝ := volume.restrict (Set.Ioi (N : ℝ))
  set r : ℝ := s.re / 2
  have hrpos : 0 < r := by simp only [r]; linarith
  set F : ℂ → ℝ → ℂ := fun z t => (t : ℂ) ^ (-z - 1) * errF t
  set F' : ℂ → ℝ → ℂ := fun z t => -((t : ℂ) ^ (-z - 1) * Complex.log (t : ℂ)) * errF t
  set bound : ℝ → ℝ := fun t => (4 / s.re) * t ^ (-s.re / 4 - 1)
  have hF_meas : ∀ᶠ z : ℂ in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have hopen : ∀ᶠ z : ℂ in 𝓝 s, 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hopen] with z hz
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-z - 1)) (Set.Ioi (N : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hNpos ht.le
      exact (Complex.continuousAt_ofReal_cpow_const t (-z - 1) (Or.inr ht0.ne')).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi |>.mul measurable_errF.aestronglyMeasurable
  have hF_int : Integrable (F s) μ := integrableOn_Ioi_errF s hs N hN
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    have hcont : ContinuousOn (fun t : ℝ => -((t : ℂ) ^ (-s - 1) * Complex.log (t : ℂ)))
        (Set.Ioi (N : ℝ)) := by
      have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (N : ℝ)) := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hNpos ht.le
        exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0.ne')).continuousWithinAt
      exact (h1.mul (continuousOn_log_ofReal_Ioi N)).neg
    exact hcont.aestronglyMeasurable measurableSet_Ioi |>.mul measurable_errF.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball s r, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : 0 < t := lt_of_lt_of_le hNpos ht.le
    have ht1 : (1 : ℝ) ≤ t := le_trans hN1 ht.le
    have hsr : s.re = 2 * r := by simp only [r]; ring
    have hzre : r ≤ z.re := by
      have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
        simpa using Complex.abs_re_le_norm (z - s)
      have h2 : ‖z - s‖ < r := by
        rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz
      have h3 : -(z.re - s.re) ≤ |z.re - s.re| := neg_le_abs _
      linarith [hsr]
    have hlog : ‖Complex.log (t : ℂ)‖ ≤ (4 / s.re) * t ^ (s.re / 4) := by
      have hlogeq : Complex.log (t : ℂ) = (Real.log t : ℂ) :=
        (Complex.ofReal_log ht0.le).symm
      rw [hlogeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1)]
      have hu : 0 < t ^ (s.re / 4) := Real.rpow_pos_of_pos ht0 _
      have h1 : Real.log t = (4 / s.re) * Real.log (t ^ (s.re / 4)) := by
        rw [Real.log_rpow ht0]; field_simp
      rw [h1]
      have h2 : Real.log (t ^ (s.re / 4)) ≤ t ^ (s.re / 4) := by
        have := Real.log_le_sub_one_of_pos hu; linarith
      have hposc : 0 ≤ 4 / s.re := by positivity
      exact mul_le_mul_of_nonneg_left h2 hposc
    have hpow : ‖(t : ℂ) ^ (-z - 1)‖ ≤ t ^ (-s.re / 2 - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hexp : (-z - 1).re = -z.re - 1 := by simp
      rw [hexp]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hzre, hsr])
    have hnorm : ‖F' z t‖ = ‖(t : ℂ) ^ (-z - 1)‖ * ‖Complex.log (t : ℂ)‖ * ‖errF t‖ := by
      simp only [F', norm_mul, norm_neg]
    rw [hnorm]
    have hlogc : 0 ≤ (4 / s.re) * t ^ (s.re / 4) := by positivity
    have herr : ‖errF t‖ ≤ 1 := norm_errF_le_one t ht0
    calc ‖(t : ℂ) ^ (-z - 1)‖ * ‖Complex.log (t : ℂ)‖ * ‖errF t‖
        ≤ (t ^ (-s.re / 2 - 1) * ((4 / s.re) * t ^ (s.re / 4))) * 1 := by
          apply mul_le_mul (mul_le_mul hpow hlog (norm_nonneg _) (Real.rpow_nonneg ht0.le _)) herr
            (norm_nonneg _) (by positivity)
      _ = bound t := by
          simp only [bound]
          rw [mul_one]
          have h : t ^ (-s.re / 2 - 1) * t ^ (s.re / 4) = t ^ (-s.re / 4 - 1) := by
            rw [← Real.rpow_add ht0]
            congr 1
            ring
          rw [mul_left_comm, h]
  have hbound_int : Integrable bound μ := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-s.re / 4 - 1)) (Set.Ioi (N : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
    have := h1.const_mul (4 / s.re)
    simpa [bound, μ, mul_comm] using this
  have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball s r, HasDerivAt (fun z : ℂ => F z t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : 0 < t := lt_of_lt_of_le hNpos ht.le
    have ht0c : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hg : HasDerivAt (fun z : ℂ => -z - 1) (-1) z := by
      have h1 : HasDerivAt (fun z : ℂ => -z) (-1) z := (hasDerivAt_id z).neg
      simpa using h1.sub_const 1
    have h2 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-z - 1))
        ((t : ℂ) ^ (-z - 1) * Complex.log (t : ℂ) * (-1)) z :=
      hg.const_cpow (Or.inl ht0c)
    have h3 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-z - 1) * errF t)
        (((t : ℂ) ^ (-z - 1) * Complex.log (t : ℂ) * (-1)) * errF t) z :=
      h2.mul_const (errF t)
    convert h3 using 1
    · simp only [F', F]
      ring
  have hmain : HasDerivAt (fun z : ℂ => ∫ t, F z t ∂μ) (∫ t, F' s t ∂μ) s :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hrpos)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  simpa [F, F', μ] using hmain

lemma differentiableOn_integral_errF (N : ℕ) (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t)
      {s : ℂ | 0 < s.re} := by
  intro s hs
  exact (hasDerivAt_integral_errF s hs N hN).differentiableAt.differentiableWithinAt


lemma tendsto_nat_cpow_zero {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ)) ^ (-(-c.re))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -c.re)).comp tendsto_natCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  simp

lemma abel_identity_of_one_lt (w : ℂ) (hw : 1 < w.re) (N : ℕ) (hN : 1 ≤ N) :
    riemannZeta w = (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-w))
      + (N : ℂ) ^ (1 - w) / (w - 1) - (N : ℂ) ^ (-w)
      + w * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-w - 1) * errF t := by
  have hw0 : 0 < w.re := by linarith
  have hwne : w ≠ 1 := by intro h; rw [h] at hw; norm_num at hw
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set a : ℕ → ℂ := fun k => (k : ℂ) ^ (-w) with ha_def
  have ha_eq : a = fun k : ℕ => 1 / (k : ℂ) ^ w := by
    funext k
    simp only [ha_def, Complex.cpow_neg, one_div]
  have ha_sum : HasSum a (riemannZeta w) := by
    have h := (Complex.summable_one_div_nat_cpow (p := w)).mpr hw
    have h2 : HasSum (fun k : ℕ => 1 / (k : ℂ) ^ w) (riemannZeta w) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hw]
      exact h.hasSum
    rw [ha_eq]
    exact h2
  have hrange : (∑ k ∈ Finset.range (N + 1), a k) = ∑ k ∈ Finset.Icc 1 N, a k := by
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have h0 : a 0 = 0 := by
      simp only [ha_def]
      have hw0' : -w ≠ 0 := by
        intro h; have : w = 0 := by linear_combination -h
        rw [this] at hw; norm_num at hw
      simp [Complex.zero_cpow hw0']
    rw [h0, zero_add]
  have hlim_sum : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + 1), a k) atTop
      (𝓝 (riemannZeta w)) :=
    ha_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_tail : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Ioc N M, a k) atTop
      (𝓝 (riemannZeta w - ∑ k ∈ Finset.Icc 1 N, a k)) := by
    have h2 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range (M + 1), a k)
        - (∑ k ∈ Finset.range (N + 1), a k)) atTop
        (𝓝 (riemannZeta w - ∑ k ∈ Finset.range (N + 1), a k)) :=
      hlim_sum.sub tendsto_const_nhds
    rw [hrange] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    have hsplit : ∑ k ∈ Finset.Ioc N M, a k
        = (∑ k ∈ Finset.range (M + 1), a k) - (∑ k ∈ Finset.Icc 1 N, a k) := by
      have hIco : Finset.Ico (N + 1) (M + 1) = Finset.Ioc N M := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
      rw [← hrange, ← Finset.sum_Ico_eq_sub a (Nat.succ_le_succ hM), hIco]
    exact hsplit.symm
  -- the finite tail expression equals the sum
  have hE : ∀ M : ℕ, N ≤ M →
      (∑ k ∈ Finset.Ioc N M, a k)
        = ((N : ℂ) ^ (1 - w) - (M : ℂ) ^ (1 - w)) / (w - 1)
          + (M : ℂ) ^ (-w) - (N : ℂ) ^ (-w)
          + w * ∫ t in Set.Ioc (N : ℝ) (M : ℝ), (t : ℂ) ^ (-w - 1) * errF t := by
    intro M hM
    have h1 : (∑ k ∈ Finset.Ioc N M, a k) = ∑ k ∈ Finset.Ioc N M, (k : ℂ) ^ (-w) := rfl
    rw [h1, abel_identity w hw N M hN hM, integral_split w hw hN hM,
      integral_Ioc_cpow_neg hw hN hM]
    have halg := E_algebra (s := w) hwne (N := N) (M := M) (by omega) (by omega)
    rw [mul_add]
    have herr : (fun t : ℝ => (t : ℂ) ^ (-w - 1) * ((1 - (t - (⌊t⌋₊ : ℝ)) : ℝ) : ℂ))
        = fun t : ℝ => (t : ℂ) ^ (-w - 1) * errF t := by
      funext t; simp only [errF]
    rw [herr]
    linear_combination halg
  -- convergence of the integral term
  have hunion : (⋃ M : ℕ, Set.Ioc (N : ℝ) (M : ℝ)) = Set.Ioi (N : ℝ) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨M, h1, _⟩; exact h1
    · intro ht
      obtain ⟨M, hM⟩ := exists_nat_gt t
      exact ⟨M, ht, le_of_lt hM⟩
  have hInt_tendsto : Tendsto (fun M : ℕ => ∫ t in Set.Ioc (N : ℝ) (M : ℝ),
        (t : ℂ) ^ (-w - 1) * errF t) atTop
      (𝓝 (∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-w - 1) * errF t)) := by
    have h := tendsto_setIntegral_of_monotone
      (f := fun t : ℝ => (t : ℂ) ^ (-w - 1) * errF t)
      (s := fun M : ℕ => Set.Ioc (N : ℝ) (M : ℝ)) (fun M => measurableSet_Ioc)
      (fun M M' hMM' => by
        intro x hx
        exact ⟨hx.1, le_trans hx.2 (by exact_mod_cast hMM')⟩)
      (by rw [hunion]; exact integrableOn_Ioi_errF w hw0 N hN)
    rwa [hunion] at h
  have h1w : Tendsto (fun M : ℕ => (M : ℂ) ^ (1 - w)) atTop (𝓝 0) :=
    tendsto_nat_cpow_zero (c := 1 - w) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have h2w : Tendsto (fun M : ℕ => (M : ℂ) ^ (-w)) atTop (𝓝 0) :=
    tendsto_nat_cpow_zero (c := -w) (by simp only [Complex.neg_re]; linarith)
  have hlimE : Tendsto (fun M : ℕ =>
        ((N : ℂ) ^ (1 - w) - (M : ℂ) ^ (1 - w)) / (w - 1)
          + (M : ℂ) ^ (-w) - (N : ℂ) ^ (-w)
          + w * ∫ t in Set.Ioc (N : ℝ) (M : ℝ), (t : ℂ) ^ (-w - 1) * errF t) atTop
      (𝓝 ((N : ℂ) ^ (1 - w) / (w - 1) - (N : ℂ) ^ (-w)
          + w * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-w - 1) * errF t)) := by
    have hA : Tendsto (fun M : ℕ => ((N : ℂ) ^ (1 - w) - (M : ℂ) ^ (1 - w)) / (w - 1)) atTop
        (𝓝 (((N : ℂ) ^ (1 - w) - 0) / (w - 1))) :=
      ((tendsto_const_nhds (x := (N : ℂ) ^ (1 - w))).sub h1w).div_const (w - 1)
    have hC : Tendsto (fun M : ℕ => (N : ℂ) ^ (-w)) atTop (𝓝 ((N : ℂ) ^ (-w))) :=
      tendsto_const_nhds
    have hD : Tendsto (fun M : ℕ => w * ∫ t in Set.Ioc (N : ℝ) (M : ℝ), (t : ℂ) ^ (-w - 1) * errF t)
        atTop (𝓝 (w * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-w - 1) * errF t)) :=
      (tendsto_const_nhds (x := w)).mul hInt_tendsto
    have h := ((hA.add h2w).sub hC).add hD
    convert h using 1
    ring_nf
  have hlimE' : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Ioc N M, a k) atTop
      (𝓝 ((N : ℂ) ^ (1 - w) / (w - 1) - (N : ℂ) ^ (-w)
          + w * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-w - 1) * errF t)) :=
    hlimE.congr' (by filter_upwards [eventually_ge_atTop N] with M hM; exact (hE M hM).symm)
  have hR := tendsto_nhds_unique hlim_tail hlimE'
  have hsum_eq : (∑ k ∈ Finset.Icc 1 N, a k) = ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-w) := rfl
  rw [hsum_eq] at hR ⊢
  linear_combination hR


lemma norm_sum_cpow_le (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hre : (1 : ℝ) / 2 ≤ s.re) :
    ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖ ≤ (N : ℝ) := by
  calc ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖
      ≤ ∑ k ∈ Finset.Icc 1 N, ‖(k : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
        simp only [Complex.neg_re]
        calc (k : ℝ) ^ (-s.re) ≤ (k : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
          _ = 1 := by simp
    _ = (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have h : N + 1 - 1 = N := by omega
        rw [h]

lemma norm_integral_errF_le (s : ℂ) (hs : 0 < s.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖ ≤ (N : ℝ) ^ (-s.re) / s.re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * errF t) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_errF s hs N hN
  have h2 : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  calc ‖∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖
      ≤ ∫ t in Set.Ioi (N : ℝ), ‖(t : ℂ) ^ (-s - 1) * errF t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (N : ℝ), t ^ (-s.re - 1) := by
        refine setIntegral_mono_on h1.norm h2 measurableSet_Ioi ?_
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hNpos ht.le
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hnorm := norm_errF_le_one t ht0
        calc t ^ (-s.re - 1) * ‖errF t‖ ≤ t ^ (-s.re - 1) * 1 :=
              mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg ht0.le _)
          _ = t ^ (-s.re - 1) := mul_one _
    _ = (N : ℝ) ^ (-s.re) / s.re := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hNpos]
        have h1' : -s.re - 1 + 1 = -s.re := by ring
        rw [h1']
        field_simp

lemma norm_quot_le (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hne : s ≠ 1) (hs : ‖s - 1‖ ≤ 1 / 2) :
    ‖((N : ℂ) ^ (1 - s) - 1) / (s - 1)‖ ≤ (3 + (N : ℝ) ^ ((1 : ℝ) / 2)) * |Real.log N| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
  have hpow : (N : ℂ) ^ (1 - s) = Complex.exp ((1 - s) * (Real.log N : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hNc, ← Complex.ofReal_natCast, ← Complex.ofReal_log hN0]
    congr 1
    ring
  have hL : 0 ≤ |Real.log N| := abs_nonneg _
  have hd : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set y : ℂ := (1 - s) * (Real.log N : ℂ) with hydef
  have hynorm : ‖y‖ = ‖s - 1‖ * |Real.log N| := by
    rw [hydef, norm_mul, norm_sub_rev (1 : ℂ) s]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hN1)]
  have hbound : ‖Complex.exp y - 1‖ ≤ (3 + (N : ℝ) ^ ((1 : ℝ) / 2)) * |Real.log N| * ‖s - 1‖ := by
    by_cases hy : ‖y‖ ≤ 1
    · have h1 := Complex.norm_exp_sub_one_le hy
      calc ‖Complex.exp y - 1‖ ≤ 2 * ‖y‖ := h1
        _ = 2 * (‖s - 1‖ * |Real.log N|) := by rw [hynorm]
        _ ≤ (3 + (N : ℝ) ^ ((1 : ℝ) / 2)) * |Real.log N| * ‖s - 1‖ := by
            have h3 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hN0 _
            have hab : 0 ≤ ‖s - 1‖ * |Real.log N| := mul_nonneg hd.le hL
            nlinarith [hL, hd.le, h3, hab]
    · push_neg at hy
      have hprod : 1 < ‖s - 1‖ * |Real.log N| := by rw [← hynorm]; exact hy
      have hy_le : ‖y‖ ≤ (1 / 2) * |Real.log N| := by
        rw [hynorm]
        exact mul_le_mul_of_nonneg_right hs hL
      have hnorm_le : ‖Complex.exp y - 1‖ ≤ Real.exp ‖y‖ + 1 := by
        calc ‖Complex.exp y - 1‖ ≤ ‖Complex.exp y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = Real.exp y.re + 1 := by rw [Complex.norm_exp]; simp
          _ ≤ Real.exp ‖y‖ + 1 := by
              have := Real.exp_le_exp.mpr (Complex.re_le_norm y); linarith
      have hexp_le : Real.exp ‖y‖ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : Real.exp ‖y‖ ≤ Real.exp ((1 / 2) * |Real.log N|) := Real.exp_le_exp.mpr hy_le
        have h2 : Real.exp ((1 / 2) * |Real.log N|) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [abs_of_nonneg (Real.log_nonneg hN1), Real.rpow_def_of_pos hNpos]
          congr 1
          ring
        linarith
      have hinv : 1 ≤ ‖s - 1‖ * |Real.log N| := le_of_lt hprod
      have hpos : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      calc ‖Complex.exp y - 1‖ ≤ Real.exp ‖y‖ + 1 := hnorm_le
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) + 1 := by linarith
        _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 2) + 1) * (‖s - 1‖ * |Real.log N|) := by
            nlinarith [hpos, hL, hd.le, hinv]
        _ ≤ (3 + (N : ℝ) ^ ((1 : ℝ) / 2)) * |Real.log N| * ‖s - 1‖ := by
            nlinarith [hpos, hL, hd.le]
  rw [norm_div, hpow]
  calc ‖Complex.exp y - 1‖ / ‖s - 1‖
      ≤ ((3 + (N : ℝ) ^ ((1 : ℝ) / 2)) * |Real.log N| * ‖s - 1‖) / ‖s - 1‖ :=
        div_le_div_of_nonneg_right hbound hd.le
    _ = (3 + (N : ℝ) ^ ((1 : ℝ) / 2)) * |Real.log N| := by
        field_simp

noncomputable def G_N (N : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) + ((N : ℂ) ^ (1 - s) - 1) / (s - 1)
    - (N : ℂ) ^ (-s) + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t

lemma norm_G_N_le_near_one (N : ℕ) (hN : 1 ≤ N) :
    ∃ B : ℝ, ∀ s : ℂ, ‖s - 1‖ ≤ 1 / 2 → s ≠ 1 → ‖G_N N s‖ ≤ B := by
  refine ⟨(N : ℝ) + 4 + (3 + (N : ℝ) ^ ((1 : ℝ) / 2)) * |Real.log N|, ?_⟩
  intro s hd hne
  have hre : (1 : ℝ) / 2 ≤ s.re := by
    have h1 : |s.re - 1| ≤ 1 / 2 := by
      have h2 : (s - 1).re = s.re - 1 := by simp
      rw [← h2]
      exact le_trans (Complex.abs_re_le_norm (s - 1)) hd
    linarith [neg_le_abs (s.re - 1), h1]
  have hnorm_s : ‖s‖ ≤ 3 / 2 := by
    have h1 : s = (s - 1) + 1 := by ring
    calc ‖s‖ = ‖(s - 1) + 1‖ := by conv_lhs => rw [h1]
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := by rw [norm_one]; linarith
      _ = 3 / 2 := by norm_num
  have hsum := norm_sum_cpow_le N hN hre
  have hquot := norm_quot_le N hN hne hd
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNneg : ‖(N : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    simp only [Complex.neg_re]
    calc (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = 1 := by simp
  have hI := norm_integral_errF_le s (by linarith) N hN
  have hI_le : ‖∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖ ≤ 2 := by
    have hpow1 : (N : ℝ) ^ (-s.re) ≤ 1 := by
      calc (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = 1 := by simp
    have hspos : 0 < s.re := by linarith
    calc _ ≤ (N : ℝ) ^ (-s.re) / s.re := hI
      _ ≤ 1 / ((1 : ℝ) / 2) := by
          rw [div_le_div_iff₀ hspos (by norm_num : (0 : ℝ) < 1 / 2)]
          nlinarith
      _ = 2 := by norm_num
  have hmul : ‖s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖ ≤ 3 := by
    rw [norm_mul]
    calc ‖s‖ * ‖∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖
        ≤ (3 / 2) * 2 := mul_le_mul hnorm_s hI_le (norm_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  have hG : G_N N s = (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
      + ((N : ℂ) ^ (1 - s) - 1) / (s - 1) - (N : ℂ) ^ (-s)
      + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t := rfl
  rw [hG]
  have htri : ‖(∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
      + ((N : ℂ) ^ (1 - s) - 1) / (s - 1) - (N : ℂ) ^ (-s)
      + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖
      ≤ ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖
        + ‖((N : ℂ) ^ (1 - s) - 1) / (s - 1)‖ + ‖(N : ℂ) ^ (-s)‖
        + ‖s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖ := by
    have a1 := norm_add_le (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)
      + ((N : ℂ) ^ (1 - s) - 1) / (s - 1) - (N : ℂ) ^ (-s))
      (s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t)
    have a2 := norm_sub_le (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)
      + ((N : ℂ) ^ (1 - s) - 1) / (s - 1)) ((N : ℂ) ^ (-s))
    have a3 := norm_add_le (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
      (((N : ℂ) ^ (1 - s) - 1) / (s - 1))
    linarith
  calc ‖(∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
      + ((N : ℂ) ^ (1 - s) - 1) / (s - 1) - (N : ℂ) ^ (-s)
      + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖
      ≤ ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖
        + ‖((N : ℂ) ^ (1 - s) - 1) / (s - 1)‖ + ‖(N : ℂ) ^ (-s)‖
        + ‖s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖ := htri
    _ ≤ (N : ℝ) + (3 + (N : ℝ) ^ ((1 : ℝ) / 2)) * |Real.log N| + 1 + 3 := by
        linarith [hsum, hquot, hNneg, hmul]
    _ = (N : ℝ) + 4 + (3 + (N : ℝ) ^ ((1 : ℝ) / 2)) * |Real.log N| := by ring

lemma differentiableOn_G_N (N : ℕ) (hN : 1 ≤ N) :
    DifferentiableOn ℂ (G_N N) {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  set U : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1} with hU
  have hsum : DifferentiableOn ℂ (fun s : ℂ => ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) U := by
    have h : ∀ k ∈ Finset.Icc 1 N, DifferentiableOn ℂ (fun s : ℂ => (k : ℂ) ^ (-s)) U := by
      intro k hk
      have hk0 : (k : ℂ) ≠ 0 := by
        have hk1 : 0 < k := (Finset.mem_Icc.mp hk).1
        exact_mod_cast hk1.ne'
      have hd : Differentiable ℂ (fun s : ℂ => (k : ℂ) ^ (-s)) := by
        have h1 := (differentiable_id (𝕜 := ℂ)).neg.const_cpow (c := (k : ℂ)) (Or.inl hk0)
        simpa using h1
      exact hd.differentiableOn
    have heq : (fun s : ℂ => ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
        = (∑ k ∈ Finset.Icc 1 N, fun s : ℂ => (k : ℂ) ^ (-s)) := by
      funext s
      rw [Finset.sum_apply]
    rw [heq]
    exact DifferentiableOn.sum h
  have hpow : DifferentiableOn ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s)) U := by
    have hd : Differentiable ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s)) := by
      have h1 := ((differentiable_const (c := (1 : ℂ))).sub (differentiable_id (𝕜 := ℂ))).const_cpow
        (c := (N : ℂ)) (Or.inl hNc)
      simpa using h1
    exact hd.differentiableOn
  have hquot : DifferentiableOn ℂ (fun s : ℂ => ((N : ℂ) ^ (1 - s) - 1) / (s - 1)) U := by
    refine DifferentiableOn.div (hpow.sub_const 1) ?_ ?_
    · have hd : Differentiable ℂ (fun s : ℂ => s - 1) := (differentiable_id (𝕜 := ℂ)).sub_const 1
      exact hd.differentiableOn
    · intro s hs
      exact sub_ne_zero.mpr hs.2
  have hNneg : DifferentiableOn ℂ (fun s : ℂ => (N : ℂ) ^ (-s)) U := by
    have hd : Differentiable ℂ (fun s : ℂ => (N : ℂ) ^ (-s)) := by
      have h1 := (differentiable_id (𝕜 := ℂ)).neg.const_cpow (c := (N : ℂ)) (Or.inl hNc)
      simpa using h1
    exact hd.differentiableOn
  have hI : DifferentiableOn ℂ (fun s : ℂ => ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t) U :=
    (differentiableOn_integral_errF N hN).mono (fun s hs => hs.1)
  have hmul : DifferentiableOn ℂ (fun s : ℂ =>
      s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t) U :=
    (differentiableOn_id).mul hI
  have hcomb : DifferentiableOn ℂ (fun s : ℂ => (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
      + ((N : ℂ) ^ (1 - s) - 1) / (s - 1) - (N : ℂ) ^ (-s)
      + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t) U :=
    ((hsum.add hquot).sub hNneg).add hmul
  have hfun : (fun s : ℂ => (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
      + ((N : ℂ) ^ (1 - s) - 1) / (s - 1) - (N : ℂ) ^ (-s)
      + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t) = G_N N := by
    funext s; rfl
  rw [hfun] at hcomb
  exact hcomb

lemma abel_identity_of_pos {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    riemannZeta s = (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
      + (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s)
      + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t := by
  set V : Set ℂ := {z : ℂ | 0 < z.re} with hVdef
  have hVopen : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hVconn : IsPreconnected V := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  obtain ⟨B, hB⟩ := norm_G_N_le_near_one N hN
  have hF1 : DifferentiableOn ℂ (Function.update (G_N N) 1 (limUnder (𝓝[≠] (1:ℂ)) (G_N N)))
      (Metric.ball (1:ℂ) (1/2)) := by
    refine differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 1 (by norm_num)) ?_ ?_
    · intro z hz
      have hz1 : z ≠ 1 := by simpa using hz.2
      have hzre : 0 < z.re := by
        have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
          have h2 : (z - 1).re = z.re - 1 := by simp
          rw [← h2]; exact Complex.abs_re_le_norm (z - 1)
        have h2 : ‖z - 1‖ < 1/2 := by
          have hm := hz.1
          rw [Metric.mem_ball, dist_eq_norm] at hm; exact hm
        linarith [neg_le_abs (z.re - 1), le_trans h1 (le_of_lt h2)]
      have hopenU : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
      have hdG : DifferentiableAt ℂ (G_N N) z :=
        (differentiableOn_G_N N hN z ⟨hzre, hz1⟩).differentiableAt (hopenU.mem_nhds ⟨hzre, hz1⟩)
      exact hdG.differentiableWithinAt
    · refine ⟨B, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hzmem : z ∈ Metric.ball (1:ℂ) (1/2) := hz.1
      have hzne : z ≠ 1 := by simpa using hz.2
      rw [Metric.mem_ball, dist_eq_norm] at hzmem
      exact hB z (le_of_lt hzmem) hzne
  set F : ℂ → ℂ := Function.update (G_N N) 1 (limUnder (𝓝[≠] (1:ℂ)) (G_N N)) with hFdef
  have hFdiff : DifferentiableOn ℂ F V := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      exact (hF1.differentiableAt (Metric.ball_mem_nhds (1:ℂ) (by norm_num))).differentiableWithinAt
    · have hset : z ∈ {w : ℂ | 0 < w.re ∧ w ≠ 1} := ⟨hz, hz1⟩
      have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
      have hdG : DifferentiableAt ℂ (G_N N) z :=
        (differentiableOn_G_N N hN z hset).differentiableAt (hopen.mem_nhds hset)
      have heq : F =ᶠ[𝓝 z] G_N N := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
        simp only [F, Function.update_of_ne hw]
      exact (hdG.congr_of_eventuallyEq heq).differentiableWithinAt
  have hFanal : AnalyticOnNhd ℂ F V := hFdiff.analyticOnNhd hVopen
  have hRZanal : AnalyticOnNhd ℂ riemannZeta₀ V :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hVopen
  have hev : F =ᶠ[𝓝 (2:ℂ)] riemannZeta₀ := by
    have hopen2 : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hopen2] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    have hFz : F z = G_N N z := by simp only [F, Function.update_of_ne hz1]
    rw [hFz]
    have habel := abel_identity_of_one_lt z hz N hN
    have hG : G_N N z = (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-z))
        + ((N : ℂ) ^ (1 - z) - 1) / (z - 1) - (N : ℂ) ^ (-z)
        + z * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-z - 1) * errF t := rfl
    rw [hG]
    have hsplit : ((N : ℂ) ^ (1 - z) - 1) / (z - 1)
        = (N : ℂ) ^ (1 - z) / (z - 1) - 1 / (z - 1) := by
      field_simp
    have hz0 : riemannZeta₀ z = riemannZeta z - (z - 1)⁻¹ := by
      simp [riemannZeta₀, hz1]
    rw [hsplit, hz0, habel]
    have h1 : (1 : ℂ) / (z - 1) = (z - 1)⁻¹ := one_div _
    rw [h1]
    ring
  have hEqOn : Set.EqOn F riemannZeta₀ V :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hFanal hRZanal hVconn
      (show (2:ℂ) ∈ V by norm_num [V]) hev
  have hsV : s ∈ V := hs
  have hFs : F s = riemannZeta₀ s := hEqOn hsV
  have hFsG : F s = G_N N s := by simp only [F, Function.update_of_ne hne]
  have hGval : G_N N s = riemannZeta s - 1 / (s - 1) := by
    rw [← hFsG, hFs, riemannZeta_eq_inv_sub_add hne]
    have h1 : (1 : ℂ) / (s - 1) = (s - 1)⁻¹ := one_div _
    rw [h1]; ring
  have hG : G_N N s = (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
      + ((N : ℂ) ^ (1 - s) - 1) / (s - 1) - (N : ℂ) ^ (-s)
      + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t := rfl
  have hsplit : ((N : ℂ) ^ (1 - s) - 1) / (s - 1)
      = (N : ℂ) ^ (1 - s) / (s - 1) - 1 / (s - 1) := by field_simp
  have hgoal : riemannZeta s - 1 / (s - 1) = (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
      + ((N : ℂ) ^ (1 - s) - 1) / (s - 1) - (N : ℂ) ^ (-s)
      + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t := by
    rw [← hGval, hG]
  rw [hsplit] at hgoal
  have hne1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp at hgoal ⊢
  linear_combination hgoal


lemma sum_rpow_neg_le (N : ℕ) (hN : 1 ≤ N) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ (-σ)) ≤ 1 + ((N : ℝ) ^ (1 - σ) - 1) / (1 - σ) := by
  have hdecomp : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ (-σ))
      = ((1:ℕ):ℝ) ^ (-σ) + ∑ i ∈ Finset.Ico 1 N, (((i+1:ℕ):ℝ) ^ (-σ)) := by
    have h : Finset.Icc 1 N = insert 1 ((Finset.Ico 1 N).image (fun i : ℕ => i + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with h | h
        · left; omega
        · right; exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨i, ⟨h1, h2⟩, rfl⟩) <;> omega
    rw [h, Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ hab => by omega)]
  rw [hdecomp]
  have h1 : ((1:ℕ):ℝ) ^ (-σ) = 1 := by simp
  rw [h1]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Icc ((1:ℕ):ℝ) (N:ℝ)) := by
    intro x hx y hy hxy
    change y ^ (-σ) ≤ x ^ (-σ)
    have hx1 : (1:ℝ) ≤ x := by simpa using hx.1
    have hy1 : (1:ℝ) ≤ y := by simpa using hy.1
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    rw [Real.rpow_neg hx0.le, Real.rpow_neg hy0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (Real.rpow_le_rpow hx0.le hxy hσ0.le)
  have hint := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x ^ (-σ)) (a := 1) (b := N) hN hanti
  have hnotmem : (0:ℝ) ∉ Set.uIcc ((1:ℕ):ℝ) (N:ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hN)]
    simp only [Set.mem_Icc, not_and_or]
    left; norm_num
  have hval : (∫ x in ((1:ℕ):ℝ)..(N:ℝ), x ^ (-σ)) = ((N:ℝ) ^ (1 - σ) - 1) / (1 - σ) := by
    rw [integral_rpow (a := ((1:ℕ):ℝ)) (b := (N:ℝ)) (r := -σ) (Or.inr ⟨by linarith, hnotmem⟩)]
    rw [show -σ + 1 = 1 - σ by ring]
    simp
  calc 1 + ∑ i ∈ Finset.Ico 1 N, (((i+1:ℕ):ℝ) ^ (-σ))
      ≤ 1 + ∫ x in ((1:ℕ):ℝ)..(N:ℝ), x ^ (-σ) := by linarith only [hint]
    _ = 1 + ((N:ℝ) ^ (1 - σ) - 1) / (1 - σ) := by rw [hval]

lemma norm_sum_cpow_le_of_strip (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖
      ≤ 1 + ((N : ℝ) ^ (1 - s.re) - 1) / (1 - s.re) := by
  have hnorm : ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖
      ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ (-s.re)) := by
    calc ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖
        ≤ ∑ k ∈ Finset.Icc 1 N, ‖(k : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ (-s.re)) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
          simp
  exact le_trans hnorm (sum_rpow_neg_le N hN hs0 hs1)

lemma rpow_sub_one_div_le (N : ℕ) (hN : 1 ≤ N) {d : ℝ} (hδ0 : 0 < d)
    (hδ : d * Real.log N ≤ 2) :
    ((N : ℝ) ^ d - 1) / d ≤ Real.exp 2 * Real.log N := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hpow : (N:ℝ)^d = Real.exp (d * Real.log N) := by
    rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  rw [hpow]
  have hy : 0 ≤ d * Real.log N := mul_nonneg hδ0.le hlog
  have hexp : Real.exp (d * Real.log N) - 1 ≤ d * Real.log N * Real.exp (d * Real.log N) := by
    have h := Real.add_one_le_exp (-(d * Real.log N))
    have hexpy : 0 < Real.exp (d * Real.log N) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h hexpy.le
    have hsumexp : Real.exp (-(d * Real.log N)) * Real.exp (d * Real.log N) = 1 := by
      rw [← Real.exp_add]; simp
    rw [hsumexp] at hmul
    nlinarith [hmul, hexpy]
  have hle2 : Real.exp (d * Real.log N) ≤ Real.exp 2 := Real.exp_le_exp.mpr hδ
  have h1 : Real.exp (d * Real.log N) - 1 ≤ d * Real.log N * Real.exp 2 := by
    have := mul_le_mul_of_nonneg_left hle2 hy
    linarith
  rw [div_le_iff₀ hδ0]
  nlinarith [h1]

lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hpos := Real.exp_pos 1
  nlinarith [h1, h2, hpos]

lemma zeta_norm_le_of_strip_ge_exp4 {s : ℂ}
    (hstrip : 1 - 2 / Real.log (|s.im| + 2) ≤ s.re) (hsre : s.re < 1)
    (ht : Real.exp 4 ≤ |s.im| + 2) :
    ‖riemannZeta s‖ ≤ 30 * Real.log (|s.im| + 2) := by
  set t : ℝ := s.im with htdef
  set σ : ℝ := s.re with hσdef
  set ell : ℝ := Real.log (|t| + 2) with hLdef
  have hL4 : 4 ≤ ell := by
    rw [hLdef]
    exact (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < |t| + 2)).mpr ht
  have hLpos : 0 < ell := by linarith
  have hσpos : (1:ℝ)/2 ≤ σ := by
    have h2 : 2 / ell ≤ 1/2 := by
      rw [div_le_iff₀ hLpos]; linarith
    linarith [hstrip]
  have hσ0 : 0 < σ := by linarith
  have ht2 : 2 ≤ |t| := by
    have h3 : (3:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 2; linarith
    have hpos2 : 0 < Real.exp 2 := Real.exp_pos 2
    have h4 : (4:ℝ) < Real.exp 4 := by
      have he : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
        rw [show (4:ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith
    linarith
  have hsne : s ≠ 1 := by
    intro h
    rw [h] at htdef
    simp at htdef
    rw [htdef] at ht2
    norm_num at ht2
  set N : ℕ := ⌊|t|⌋₊ + 2 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNge : |t| ≤ (N:ℝ) := by
    have hfl := Nat.lt_floor_add_one |t|
    have hfl' : |t| < (⌊|t|⌋₊:ℝ) + 1 := by exact_mod_cast hfl
    have hcast : (N:ℝ) = (⌊|t|⌋₊:ℝ) + 2 := by simp [hNdef]
    linarith
  have hNle : (N:ℝ) ≤ |t| + 2 := by
    have hfl := Nat.floor_le (abs_nonneg t)
    have hcast : (N:ℝ) = (⌊|t|⌋₊:ℝ) + 2 := by simp [hNdef]
    linarith
  have hlogN : Real.log N ≤ ell := by
    rw [hLdef]
    exact Real.log_le_log hNpos hNle
  have hδpos : 0 < 1 - σ := by linarith
  have hδlogN : (1 - σ) * Real.log N ≤ 2 := by
    have h1 : 1 - σ ≤ 2 / ell := by linarith [hstrip]
    have h2 : (1 - σ) * ell ≤ (2 / ell) * ell := mul_le_mul_of_nonneg_right h1 hLpos.le
    rw [div_mul_cancel₀ _ hLpos.ne'] at h2
    have := mul_le_mul_of_nonneg_left hlogN hδpos.le
    linarith
  have hNpow_le : (N:ℝ) ^ (1 - σ) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos hNpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have habel := abel_identity_of_pos hσ0 hsne N hN1
  have hsum_le : ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖ ≤ 1 + Real.exp 2 * ell := by
    have h1 := norm_sum_cpow_le_of_strip N hN1 hσ0 hsre
    have h2 := rpow_sub_one_div_le N hN1 hδpos hδlogN
    calc ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖
        ≤ 1 + ((N : ℝ) ^ (1 - s.re) - 1) / (1 - s.re) := h1
      _ = 1 + ((N : ℝ) ^ (1 - σ) - 1) / (1 - σ) := by rw [← hσdef]
      _ ≤ 1 + Real.exp 2 * Real.log N := by linarith
      _ ≤ 1 + Real.exp 2 * ell := by
          have := mul_le_mul_of_nonneg_left hlogN (Real.exp_pos 2).le
          linarith
  have hquot_le : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ Real.exp 2 / 2 := by
    rw [norm_div]
    have hnum : ‖(N : ℂ) ^ (1 - s)‖ ≤ Real.exp 2 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
      simp only [Complex.sub_re, Complex.one_re]
      have h := hNpow_le
      rw [hσdef] at h
      exact h
    have hden : 2 ≤ ‖s - 1‖ := by
      have h1 := Complex.abs_im_le_norm (s - 1)
      have him : (s - 1).im = t := by simp [htdef]
      rw [him] at h1
      linarith
    calc ‖(N : ℂ) ^ (1 - s)‖ / ‖s - 1‖ ≤ Real.exp 2 / ‖s - 1‖ :=
          div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ Real.exp 2 / 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos 2).le (by norm_num) hden
  have hNneg : ‖(N : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    simp only [Complex.neg_re]
    have hN1' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
    calc (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (0:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
      _ = 1 := by simp
  have hint_le : ‖s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖ ≤ 4 * Real.exp 2 := by
    have hI := norm_integral_errF_le s hσ0 N hN1
    have hI2 : ‖∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖ ≤ 2 * Real.exp 2 / N := by
      have hNpow : (N:ℝ) ^ (-s.re) ≤ Real.exp 2 / N := by
        have h : (N:ℝ) ^ (-s.re) = (N:ℝ)^((-1):ℝ) * (N:ℝ)^(1 - s.re) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        rw [h, Real.rpow_neg_one (x := (N:ℝ))]
        have h1 : (N:ℝ) ^ (1 - s.re) ≤ Real.exp 2 := by
          have hh := hNpow_le; rw [hσdef] at hh; exact hh
        calc (N:ℝ)⁻¹ * (N:ℝ) ^ (1 - s.re) ≤ (N:ℝ)⁻¹ * Real.exp 2 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = Real.exp 2 / N := by ring
      have h2 : 1 / s.re ≤ 2 := by
        rw [div_le_iff₀ hσ0]; linarith
      calc ‖∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖
          ≤ (N:ℝ)^(-s.re) / s.re := hI
        _ = (N:ℝ)^(-s.re) * (1 / s.re) := by ring
        _ ≤ (Real.exp 2 / N) * 2 := mul_le_mul hNpow h2 (by positivity) (by positivity)
        _ = 2 * Real.exp 2 / N := by ring
    have hnorm_s : ‖s‖ ≤ 1 + (N:ℝ) := by
      have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      have h2 : |s.re| = s.re := abs_of_pos hσ0
      have h3 : |s.im| = |t| := by simp [htdef]
      have h4 : |t| ≤ N := hNge
      have h5 : s.re = σ := hσdef.symm
      linarith
    rw [norm_mul]
    calc ‖s‖ * ‖∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖
        ≤ (1 + (N:ℝ)) * (2 * Real.exp 2 / N) :=
          mul_le_mul hnorm_s hI2 (norm_nonneg _) (by positivity)
      _ ≤ 4 * Real.exp 2 := by
          have hN1' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
          have hratio : (1 + (N:ℝ)) / N ≤ 2 := by
            rw [div_le_iff₀ hNpos]; linarith
          have hpos : 0 ≤ 2 * Real.exp 2 := by positivity
          have heq : (1 + (N:ℝ)) * (2 * Real.exp 2 / N) = (2 * Real.exp 2) * ((1 + (N:ℝ)) / N) := by
            field_simp
          rw [heq]
          nlinarith [hratio, hpos]
  have hG : ‖riemannZeta s‖ ≤ (1 + Real.exp 2 * ell) + Real.exp 2 / 2 + 1 + 4 * Real.exp 2 := by
    rw [habel]
    have htri : ‖(∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N : ℂ) ^ (-s) + s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖
        ≤ ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖
          + ‖(N : ℂ) ^ (-s)‖
          + ‖s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t‖ := by
      have a1 := norm_add_le (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)
        + (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s))
        (s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * errF t)
      have a2 := norm_sub_le (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s)
        + (N : ℂ) ^ (1 - s) / (s - 1)) ((N : ℂ) ^ (-s))
      have a3 := norm_add_le (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s))
        ((N : ℂ) ^ (1 - s) / (s - 1))
      linarith
    exact le_trans htri (by linarith [hsum_le, hquot_le, hNneg, hint_le])
  have hexp2_le : Real.exp 2 ≤ 8 := exp_two_le_eight
  nlinarith [hG, hexp2_le, hL4]


/-- `log 4 ≥ 1`. -/
lemma log_four_ge_one : (1:ℝ) ≤ Real.log 4 := by
  have h : (0:ℝ) < 4 := by norm_num
  rw [Real.le_log_iff_exp_le h]
  have := Real.exp_one_lt_three
  linarith

/-- `exp 4 > 4`. -/
lemma four_lt_exp_four : (4:ℝ) < Real.exp 4 := by
  have h3 : (3:ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2; linarith
  have hpos2 : 0 < Real.exp 2 := Real.exp_pos 2
  have he : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [show (4:ℝ) = 2 + 2 by norm_num, Real.exp_add]
  nlinarith

/-- Z10: the strip growth bound `‖ζ(s)‖ ≤ C log(|Im s| + 2)` on
`Re s ≥ 1 - 2/log(|Im s| + 2)`, `|Im s| ≥ 2`, obtained by analytic continuation of the
Abel-summation identity (proved in `abel_identity_of_pos`) and a compactness bound on the
small-`|Im s|` region. -/
theorem exists_strip_growth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 - 2 / Real.log (|s.im| + 2) ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * Real.log (|s.im| + 2) := by
  obtain ⟨C5, hC5pos, hC5⟩ := exists_growth_bound
  set K : Set ℂ := {s : ℂ | -1 ≤ s.re ∧ s.re ≤ 1 ∧ 2 ≤ |s.im| ∧ |s.im| + 2 ≤ Real.exp 4} with hKdef
  have hKclosed : IsClosed K := by
    have h1 : IsClosed {s : ℂ | -1 ≤ s.re} :=
      isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {s : ℂ | s.re ≤ 1} :=
      isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {s : ℂ | 2 ≤ |s.im|} :=
      isClosed_le continuous_const (continuous_abs.comp Complex.continuous_im)
    have h4 : IsClosed {s : ℂ | |s.im| + 2 ≤ Real.exp 4} :=
      isClosed_le ((continuous_abs.comp Complex.continuous_im).add continuous_const) continuous_const
    have hK : K = {s : ℂ | -1 ≤ s.re} ∩ {s : ℂ | s.re ≤ 1} ∩ {s : ℂ | 2 ≤ |s.im|}
        ∩ {s : ℂ | |s.im| + 2 ≤ Real.exp 4} := by
      ext s; simp only [hKdef, Set.mem_setOf_eq, Set.mem_inter_iff]; tauto
    rw [hK]
    exact ((h1.inter h2).inter h3).inter h4
  have hKsub : K ⊆ Metric.closedBall (0:ℂ) (Real.exp 4) := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
    have h3 : |s.im| ≤ Real.exp 4 - 2 := by linarith [hs.2.2.2]
    have h4 : (4:ℝ) < Real.exp 4 := four_lt_exp_four
    linarith
  have hKcompact : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) (Real.exp 4)) hKclosed hKsub
  have hKcont : ContinuousOn riemannZeta K := by
    intro s hs
    have hne : s ≠ 1 := by
      intro h
      have h1 : (1:ℂ) ∈ K := by rwa [h] at hs
      rw [hKdef] at h1
      simp only [Set.mem_setOf_eq] at h1
      have h2 := h1.2.2.1
      norm_num at h2
    exact (differentiableAt_riemannZeta hne).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn hKcont
  set C : ℝ := max (max M C5) 30 with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 30) (le_max_right _ _)
  have hCM : M ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCC5 : C5 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC30 : (30:ℝ) ≤ C := le_max_right _ _
  refine ⟨C, hCpos, ?_⟩
  intro s hstrip ht2
  set ell : ℝ := Real.log (|s.im| + 2) with hell
  have hell1 : (1:ℝ) ≤ ell := by
    have h4 : Real.log 4 ≤ ell := by
      rw [hell]
      apply Real.log_le_log (by norm_num)
      linarith
    linarith [log_four_ge_one]
  have hell0 : 0 ≤ ell := by linarith
  by_cases hre1 : 1 ≤ s.re
  · -- Re s ≥ 1: Z5
    have := hC5 s hre1 (by linarith)
    exact le_trans this (mul_le_mul_of_nonneg_right hCC5 hell0)
  · push_neg at hre1
    by_cases hbig : Real.exp 4 ≤ |s.im| + 2
    · -- large imaginary part: Abel identity estimate
      have := zeta_norm_le_of_strip_ge_exp4 hstrip hre1 hbig
      exact le_trans this (mul_le_mul_of_nonneg_right hC30 hell0)
    · -- small imaginary part: compactness
      push_neg at hbig
      have hlog_le4 : ell ≤ 4 := by
        rw [hell]
        simpa [Real.log_exp] using Real.log_le_log (by positivity : (0:ℝ) < |s.im| + 2) (le_of_lt hbig)
      have hre_ge : -1 ≤ s.re := by
        have h2 : 2 / ell ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith
      have hsK : s ∈ K := ⟨hre_ge, le_of_lt hre1, ht2, le_of_lt hbig⟩
      have hMs : ‖riemannZeta s‖ ≤ M := hM s hsK
      have hCge : M ≤ C * ell := by
        calc M ≤ C := hCM
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * ell := mul_le_mul_of_nonneg_left hell1 hCpos.le
      exact le_trans hMs hCge

end PowerfulDensityZ10


/-!
# L6e (draft): rate form of the PNT from the log-shaped zero-free region
-/

open Finset Real Filter Topology
open scoped BigOperators

namespace Erdos950L6e

noncomputable section

def ThetaRatePow (a : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * (Real.log x) ^ a)

def ThetaRate : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * (Real.log x) ^ (1 / 10 : ℝ))

lemma thetaRate_iff : ThetaRate ↔ ThetaRatePow (1 / 10 : ℝ) := Iff.rfl

def ZeroFreeRegionPow (p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 →
    1 - c / (Real.log (|s.im| + 2)) ^ p ≤ s.re → riemannZeta s ≠ 0

def ExplicitFormulaBound : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → ∃ S : Finset ℂ,
    (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T) ∧
    (∑ ρ ∈ S, (1 : ℝ) / ‖ρ‖) ≤ B * (Real.log (T + 2)) ^ 2 ∧
    |Chebyshev.psi x - x| ≤ A * (x * (Real.log (x * T)) ^ 2 / T
      + ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖)

lemma eventually_log_le_mul_rpow {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∀ᶠ u : ℝ in atTop, Real.log u ≤ κ * u ^ a := by
  have ht : Tendsto (fun u : ℝ => Real.log u / u ^ a) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hlt := (tendsto_order.1 ht).2 κ hκ
  filter_upwards [hlt, eventually_gt_atTop (0 : ℝ)] with u hL hL0
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos hL0 a)] at hL
  exact hL.le

lemma eventually_rpow_le_mul_rpow {a b κ : ℝ} (ha : 0 < a) (hab : a < b) (hκ : 0 < κ) :
    ∀ᶠ u : ℝ in atTop, u ^ a ≤ κ * u ^ b := by
  have ht : Tendsto (fun u : ℝ => u ^ (a - b)) atTop (nhds 0) := by
    have h := tendsto_rpow_neg_atTop (y := b - a) (by linarith)
    have h' : (fun u : ℝ => u ^ (-(b - a))) = fun u : ℝ => u ^ (a - b) := by
      funext u; ring_nf
    rwa [h'] at h
  have hlt := (tendsto_order.1 ht).2 κ hκ
  filter_upwards [hlt, eventually_gt_atTop (0 : ℝ)] with u hL hL0
  have hLb : 0 < u ^ b := Real.rpow_pos_of_pos hL0 b
  have hmul : u ^ (a - b) * u ^ b < κ * u ^ b := mul_lt_mul_of_pos_right hL hLb
  have heq : u ^ (a - b) * u ^ b = u ^ a := by
    rw [← Real.rpow_add hL0]; ring_nf
  rw [heq] at hmul
  exact hmul.le

lemma eventually_pow_mul_le_exp {a d B κ : ℝ} (ha : 0 < a) (hd : 0 < d) (hκ : 0 < κ) :
    ∀ᶠ u : ℝ in atTop, B * u ^ d ≤ Real.exp (κ * u ^ a) := by
  have hlog : ∀ᶠ u : ℝ in atTop, Real.log u ≤ (κ / (2 * d)) * u ^ a :=
    eventually_log_le_mul_rpow ha (by positivity)
  have hpow : Tendsto (fun u : ℝ => u ^ a) atTop atTop := tendsto_rpow_atTop ha
  have hB : ∀ᶠ u : ℝ in atTop, Real.log B ≤ (κ / 2) * u ^ a := by
    have hge := hpow.eventually (eventually_ge_atTop (2 * Real.log B / κ))
    filter_upwards [hge, eventually_gt_atTop (0 : ℝ)] with u hL hL0
    have hLpos : 0 < u ^ a := Real.rpow_pos_of_pos hL0 a
    have h1 : (κ / 2) * (2 * Real.log B / κ) ≤ (κ / 2) * u ^ a :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have h2 : (κ / 2) * (2 * Real.log B / κ) = Real.log B := by field_simp
    linarith
  filter_upwards [hlog, hB, eventually_gt_atTop (0 : ℝ)] with u hL hBL hL0
  by_cases hBle : B ≤ 0
  · have hneg : B * u ^ d ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hBle (Real.rpow_nonneg hL0.le d)
    exact hneg.trans (Real.exp_pos _).le
  · push_neg at hBle
    rw [← Real.exp_log (mul_pos hBle (Real.rpow_pos_of_pos hL0 d))]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul hBle.ne' (Real.rpow_pos_of_pos hL0 d).ne', Real.log_rpow hL0]
    have h1 : d * Real.log u ≤ d * (κ / (2 * d) * u ^ a) :=
      mul_le_mul_of_nonneg_left hL hd.le
    have h2 : d * (κ / (2 * d) * u ^ a) = (κ / 2) * u ^ a := by field_simp
    linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_two]

lemma log_two_le_log_rpow {x a : ℝ} (hx : 2 ≤ x) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Real.log 2 ≤ (Real.log x) ^ a := by
  have hLge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLpos : 0 < Real.log x := lt_of_lt_of_le (Real.log_pos one_lt_two) hLge
  by_cases h1 : Real.log x ≤ 1
  · have := Real.self_le_rpow_of_le_one hLpos.le h1 ha1
    linarith
  · push_neg at h1
    have h2 : (1 : ℝ) ≤ (Real.log x) ^ a := Real.one_le_rpow h1.le ha0.le
    linarith [log_two_lt_one]

lemma zero_sum_bound {p c : ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (hzfr : ∀ s : ℂ, s ≠ 1 →
      1 - c / (Real.log (|s.im| + 2)) ^ p ≤ s.re → riemannZeta s ≠ 0)
    {x T : ℝ} (hx : 1 ≤ x) (hT : 2 ≤ T) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T) :
    ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖
      ≤ Real.rpow x (1 - c / (Real.log (T + 2)) ^ p) * ∑ ρ ∈ S, (1 : ℝ) / ‖ρ‖ := by
  have hlogTpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  calc ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖
      ≤ ∑ ρ ∈ S, Real.rpow x (1 - c / (Real.log (T + 2)) ^ p) * ((1:ℝ)/‖ρ‖) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hzero, hne, hrepos, him⟩ := hS ρ hρ
        have him2 : 0 < |ρ.im| + 2 := by positivity
        have hlogpos' : 0 < Real.log (|ρ.im| + 2) :=
          Real.log_pos (by linarith [abs_nonneg ρ.im])
        have hlog_le : Real.log (|ρ.im| + 2) ≤ Real.log (T + 2) :=
          Real.log_le_log him2 (by linarith)
        have hpow_le : (Real.log (|ρ.im| + 2)) ^ p ≤ (Real.log (T + 2)) ^ p :=
          Real.rpow_le_rpow hlogpos'.le hlog_le hp
        have hdiv_le : c / (Real.log (T + 2)) ^ p ≤ c / (Real.log (|ρ.im| + 2)) ^ p :=
          div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hlogpos' p) hpow_le
        have hlt : ρ.re < 1 - c / (Real.log (|ρ.im| + 2)) ^ p := by
          by_contra hcon
          push_neg at hcon
          exact hzfr ρ hne hcon hzero
        have hre_le : ρ.re ≤ 1 - c / (Real.log (T + 2)) ^ p := by linarith
        have hpow : Real.rpow x ρ.re ≤ Real.rpow x (1 - c / (Real.log (T + 2)) ^ p) :=
          Real.rpow_le_rpow_of_exponent_le hx hre_le
        have hdiv := div_le_div_of_nonneg_right hpow (norm_nonneg ρ)
        calc Real.rpow x ρ.re / ‖ρ‖
            ≤ Real.rpow x (1 - c / (Real.log (T + 2)) ^ p) / ‖ρ‖ := hdiv
          _ = Real.rpow x (1 - c / (Real.log (T + 2)) ^ p) * ((1:ℝ)/‖ρ‖) := by
              rw [div_eq_mul_one_div]
    _ = Real.rpow x (1 - c / (Real.log (T + 2)) ^ p) * ∑ ρ ∈ S, (1:ℝ)/‖ρ‖ := by
        rw [Finset.mul_sum]

lemma psi_rate_eventually
    {p a c A B : ℝ} (hp : 0 < p) (ha : 0 < a) (hpa : a * (p + 1) ≤ 1)
    (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hzfr : ∀ s : ℂ, s ≠ 1 →
      1 - c / (Real.log (|s.im| + 2)) ^ p ≤ s.re → riemannZeta s ≠ 0)
    (hexp : ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → ∃ S : Finset ℂ,
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T) ∧
      (∑ ρ ∈ S, (1 : ℝ) / ‖ρ‖) ≤ B * (Real.log (T + 2)) ^ 2 ∧
      |Chebyshev.psi x - x| ≤ A * (x * (Real.log (x * T)) ^ 2 / T
        + ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖)) :
    ∃ c1 C1 : ℝ, 0 < c1 ∧ 0 ≤ C1 ∧ ∀ᶠ x : ℝ in atTop,
      |Chebyshev.psi x - x| ≤ C1 * x * Real.exp (-c1 * (Real.log x) ^ a) := by
  have ha1 : a < 1 := by nlinarith
  have hp0 : 0 ≤ p := hp.le
  set c0 : ℝ := min (c / (2 : ℝ) ^ p) (1 / 2) with hc0def
  have hc0pos : 0 < c0 := lt_min (by positivity) (by norm_num)
  have hc0_le1 : c0 ≤ c / (2 : ℝ) ^ p := min_le_left _ _
  have hc0_le2 : c0 ≤ 1 / 2 := min_le_right _ _
  have htwo_p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  set c1 : ℝ := c0 / 2 with hc1def
  have hc1pos : 0 < c1 := by positivity
  refine ⟨c1, 2 * A, hc1pos, by positivity, ?_⟩
  have hlogT : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have h1 : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  have h2 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    hlogT.eventually (eventually_ge_atTop 1)
  have h3 : ∀ᶠ x : ℝ in atTop, Real.log x ^ a ≤ Real.log x := by
    have hh := eventually_rpow_le_mul_rpow ha ha1 (κ := 1) (by norm_num : (0:ℝ) < 1)
    filter_upwards [hlogT.eventually hh] with x hx
    simpa using hx
  have h4 : ∀ᶠ x : ℝ in atTop,
      4 * B * (Real.log x) ^ (2 * a) ≤ Real.exp ((c0 / 2) * (Real.log x) ^ a) := by
    have hh := eventually_pow_mul_le_exp (a := a) (d := 2 * a) (B := 4 * B) (κ := c0 / 2)
      ha (by positivity) (by positivity)
    filter_upwards [hlogT.eventually hh] with x hx
    exact hx
  have h5 : ∀ᶠ x : ℝ in atTop,
      4 * (Real.log x) ^ (2 : ℝ) ≤ Real.exp ((1 - c0 / 2) * (Real.log x) ^ a) := by
    have hh := eventually_pow_mul_le_exp (a := a) (d := 2) (B := 4) (κ := 1 - c0 / 2)
      ha (by norm_num) (by linarith)
    filter_upwards [hlogT.eventually hh] with x hx
    exact hx
  filter_upwards [h1, h2, h3, h4, h5] with x hx2 hL1 hLaL hpow2 htail2
  set u : ℝ := Real.log x with hLdef
  have hLpos : 0 < u := by linarith
  have hxpos : 0 < x := by linarith
  have hLa_ge : Real.log 2 ≤ u ^ a := log_two_le_log_rpow hx2 ha (by linarith)
  set T : ℝ := Real.exp (u ^ a) with hTdef
  have hT2 : 2 ≤ T := by
    rw [hTdef, ← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by simpa using hLa_ge)
  obtain ⟨S, hS, hsum, hpsi⟩ := hexp x T hx2 hT2
  have hzsum := zero_sum_bound hc hp0 hzfr (by linarith : (1:ℝ) ≤ x) hT2 S hS
  have hlogT_le : Real.log (T + 2) ≤ 2 * u ^ a := by
    have hTpos : 0 < T := Real.exp_pos _
    have hle : T + 2 ≤ 2 * T := by linarith
    have := Real.log_le_log (by linarith) hle
    rw [Real.log_mul (by norm_num) hTpos.ne', Real.log_exp] at this
    have hlog2 : Real.log 2 ≤ u ^ a := hLa_ge
    linarith
  have hlogT_pos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hdelta_lb : c / (2 : ℝ) ^ p * u ^ (-(a * p)) ≤ c / (Real.log (T + 2)) ^ p := by
    have hpow_le : (Real.log (T + 2)) ^ p ≤ ((2 : ℝ) ^ p) * u ^ (a * p) := by
      have h1' := Real.rpow_le_rpow hlogT_pos.le hlogT_le hp0
      calc (Real.log (T + 2)) ^ p ≤ (2 * u ^ a) ^ p := h1'
        _ = (2 : ℝ) ^ p * (u ^ a) ^ p := Real.mul_rpow (by norm_num) (Real.rpow_nonneg hLpos.le a)
        _ = (2 : ℝ) ^ p * u ^ (a * p) := by rw [Real.rpow_mul hLpos.le a p]
    have hposden : 0 < (Real.log (T + 2)) ^ p := Real.rpow_pos_of_pos hlogT_pos p
    calc c / (2 : ℝ) ^ p * u ^ (-(a * p))
        = c / ((2 : ℝ) ^ p * u ^ (a * p)) := by
          rw [Real.rpow_neg hLpos.le]
          field_simp
      _ ≤ c / (Real.log (T + 2)) ^ p :=
          div_le_div_of_nonneg_left hc.le hposden hpow_le
  have hdelta_nonneg : 0 ≤ c / (Real.log (T + 2)) ^ p :=
    div_nonneg hc.le (Real.rpow_nonneg hlogT_pos.le p)
  have hdeltaL : c0 * u ^ a ≤ (c / (Real.log (T + 2)) ^ p) * u := by
    have hexp_ge : u ^ a ≤ u ^ (1 - a * p) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ u)
      nlinarith
    have hprod : u ^ (1 - a * p) = u ^ (-(a * p)) * u := by
      rw [show (1 - a * p) = (-(a * p)) + 1 by ring, Real.rpow_add hLpos, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_right hdelta_lb (by linarith : 0 ≤ u)
    calc c0 * u ^ a ≤ c0 * u ^ (1 - a * p) := by
          apply mul_le_mul_of_nonneg_left hexp_ge hc0pos.le
      _ = c0 * (u ^ (-(a * p)) * u) := by rw [hprod]
      _ ≤ (c / (2 : ℝ) ^ p) * (u ^ (-(a * p)) * u) := by
          apply mul_le_mul_of_nonneg_right hc0_le1
          positivity
      _ = (c / (2 : ℝ) ^ p * u ^ (-(a * p))) * u := by ring
      _ ≤ (c / (Real.log (T + 2)) ^ p) * u := hmul
  have hxpow_le : Real.rpow x (1 - c / (Real.log (T + 2)) ^ p)
      ≤ x * Real.exp (-c0 * u ^ a) := by
    change x ^ (1 - c / (Real.log (T + 2)) ^ p) ≤ x * Real.exp (-c0 * u ^ a)
    rw [Real.rpow_def_of_pos hxpos]
    have : Real.log x * (1 - c / (Real.log (T + 2)) ^ p)
        = u - (c / (Real.log (T + 2)) ^ p) * u := by rw [hLdef]; ring
    rw [this, Real.exp_sub, Real.exp_log hxpos]
    have hneg : -c0 * u ^ a = -(c0 * u ^ a) := by ring
    rw [hneg, Real.exp_neg]
    have hE : Real.exp (c0 * u ^ a) ≤ Real.exp ((c / (Real.log (T + 2)) ^ p) * u) :=
      Real.exp_le_exp.mpr hdeltaL
    calc x / Real.exp ((c / (Real.log (T + 2)) ^ p) * u)
        ≤ x / Real.exp (c0 * u ^ a) :=
          div_le_div_of_nonneg_left hxpos.le (Real.exp_pos _) hE
      _ = x * (Real.exp (c0 * u ^ a))⁻¹ := by rw [div_eq_mul_inv]
  have hzsum_bound : ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖
      ≤ x * Real.exp (-c1 * u ^ a) := by
    calc ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖
        ≤ Real.rpow x (1 - c / (Real.log (T + 2)) ^ p) * ∑ ρ ∈ S, (1:ℝ)/‖ρ‖ := hzsum
      _ ≤ (x * Real.exp (-c0 * u ^ a)) * (B * (Real.log (T + 2)) ^ 2) := by
          apply mul_le_mul hxpow_le hsum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ ≤ (x * Real.exp (-c0 * u ^ a)) * (B * (2 * u ^ a) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hB.le
          exact pow_le_pow_left₀ hlogT_pos.le hlogT_le 2
      _ ≤ x * Real.exp (-c1 * u ^ a) := by
          have hb : (2 * u ^ a) ^ 2 = 4 * (u ^ a) ^ 2 := by ring
          have hL2a : (u ^ a) ^ 2 = u ^ (2 * a) := by
            calc (u ^ a) ^ 2 = (u ^ a) ^ (2 : ℝ) := (Real.rpow_natCast (u ^ a) 2).symm
              _ = u ^ (a * 2) := (Real.rpow_mul hLpos.le a 2).symm
              _ = u ^ (2 * a) := by congr 1; ring
          rw [hb, hL2a]
          have hxpos' : 0 ≤ x * Real.exp (-c0 * u ^ a) := by positivity
          have hle : B * (4 * u ^ (2 * a)) ≤ Real.exp ((c0 / 2) * u ^ a) := by
            calc B * (4 * u ^ (2 * a)) = 4 * B * u ^ (2 * a) := by ring
              _ ≤ Real.exp ((c0 / 2) * u ^ a) := hpow2
          calc x * Real.exp (-c0 * u ^ a) * (B * (4 * u ^ (2 * a)))
              ≤ x * Real.exp (-c0 * u ^ a) * Real.exp ((c0 / 2) * u ^ a) :=
                mul_le_mul_of_nonneg_left hle hxpos'
            _ = x * Real.exp (-c1 * u ^ a) := by
                rw [mul_assoc, ← Real.exp_add]
                congr 2
                rw [hc1def]; ring
  have htail_bound : x * (Real.log (x * T)) ^ 2 / T ≤ x * Real.exp (-c1 * u ^ a) := by
    have hlogT_eq : Real.log T = u ^ a := by rw [hTdef, Real.log_exp]
    have hlogxT : Real.log (x * T) = u + u ^ a := by
      rw [Real.log_mul hxpos.ne' (Real.exp_pos _).ne', hlogT_eq, hLdef]
    have hlogxT_le : Real.log (x * T) ≤ 2 * u := by
      rw [hlogxT]; linarith
    have hlogxT_nonneg : 0 ≤ Real.log (x * T) := by rw [hlogxT]; positivity
    have hsq : (Real.log (x * T)) ^ 2 ≤ (2 * u) ^ 2 :=
      pow_le_pow_left₀ hlogxT_nonneg hlogxT_le 2
    have hTinv : (T : ℝ)⁻¹ = Real.exp (-(u ^ a)) := by
      rw [hTdef, Real.exp_neg]
    calc x * (Real.log (x * T)) ^ 2 / T
        = x * ((Real.log (x * T)) ^ 2 / T) := by ring
      _ ≤ x * ((2 * u) ^ 2 / T) := by
          apply mul_le_mul_of_nonneg_left _ hxpos.le
          apply div_le_div_of_nonneg_right hsq (Real.exp_pos _).le
      _ = x * (4 * u ^ 2 * Real.exp (-(u ^ a))) := by
          rw [div_eq_mul_inv, hTinv]; ring
      _ ≤ x * Real.exp (-c1 * u ^ a) := by
          apply mul_le_mul_of_nonneg_left _ hxpos.le
          have htail2' : 4 * u ^ 2 ≤ Real.exp ((1 - c0 / 2) * u ^ a) := by
            simpa [Real.rpow_natCast] using htail2
          have := mul_le_mul_of_nonneg_right htail2' (Real.exp_pos (-(u ^ a))).le
          calc 4 * u ^ 2 * Real.exp (-(u ^ a))
              ≤ Real.exp ((1 - c0 / 2) * u ^ a) * Real.exp (-(u ^ a)) := this
            _ = Real.exp ((1 - c0 / 2) * u ^ a + -(u ^ a)) := by
                rw [← Real.exp_add]
            _ = Real.exp (-c1 * u ^ a) := by
                congr 1
                rw [hc1def]; ring
  calc |Chebyshev.psi x - x|
      ≤ A * (x * (Real.log (x * T)) ^ 2 / T + ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖) := hpsi
    _ ≤ A * (x * Real.exp (-c1 * u ^ a) + x * Real.exp (-c1 * u ^ a)) := by
        apply mul_le_mul_of_nonneg_left (add_le_add htail_bound hzsum_bound) hA.le
    _ = (2 * A) * x * Real.exp (-c1 * u ^ a) := by ring


lemma theta_sub_eventually_of_psi
    {a c1 C1 : ℝ} (ha : 0 < a) (ha1 : a < 1) (hc1 : 0 < c1) (hC1 : 0 ≤ C1)
    (hpsi : ∀ᶠ x : ℝ in atTop,
      |Chebyshev.psi x - x| ≤ C1 * x * Real.exp (-c1 * (Real.log x) ^ a)) :
    ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ (1 + C1) * x * Real.exp (-c1 * (Real.log x) ^ a) := by
  have hlogT : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have h1 : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  have h2 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    hlogT.eventually (eventually_ge_atTop 1)
  have h3 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ a ≤ (1 / (4 * c1)) * Real.log x := by
    have hh := eventually_rpow_le_mul_rpow ha ha1 (κ := 1 / (4 * c1)) (by positivity)
    filter_upwards [hlogT.eventually hh] with x hx
    simpa [Real.rpow_one] using hx
  have h4 : ∀ᶠ x : ℝ in atTop, 2 * Real.log x ≤ Real.exp ((1 / 4) * Real.log x) := by
    have hh := eventually_pow_mul_le_exp (a := 1) (d := 1) (B := 2) (κ := 1 / 4)
      one_pos one_pos (by norm_num)
    filter_upwards [hlogT.eventually hh] with x hx
    have hx' : 2 * (Real.log x) ^ (1 : ℝ) ≤ Real.exp ((1 / 4) * (Real.log x) ^ (1 : ℝ)) := hx
    rwa [Real.rpow_one] at hx'
  filter_upwards [h1, h2, h3, h4, hpsi] with x hx2 hL1 hLa_le h2L hpsi_x
  set u : ℝ := Real.log x with hLdef
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < u := by linarith
  have hxexp : x = Real.exp u := by rw [hLdef, Real.exp_log hxpos]
  have hsqrt : Real.sqrt x = x * Real.exp (-(u / 2)) := by
    rw [hxexp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]
    rw [← Real.exp_add]
    congr 1
    ring
  have hc1La : c1 * u ^ a ≤ u / 4 := by
    have := mul_le_mul_of_nonneg_left hLa_le hc1.le
    have hcalc : c1 * ((1 / (4 * c1)) * u) = u / 4 := by field_simp
    linarith
  have h2L_le : 2 * u * Real.exp (-(u / 2)) ≤ Real.exp (-c1 * u ^ a) := by
    have hpos1 : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h2L hpos1.le
    have hrew : Real.exp ((1 / 4) * u) * Real.exp (-(u / 2)) = Real.exp (-(u / 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrew] at hmul
    have hle : Real.exp (-(u / 4)) ≤ Real.exp (-c1 * u ^ a) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hsqrt_le : 2 * Real.sqrt x * u ≤ x * Real.exp (-c1 * u ^ a) := by
    rw [hsqrt]
    have : 2 * (x * Real.exp (-(u / 2))) * u = x * (2 * u * Real.exp (-(u / 2))) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2L_le hxpos.le
  calc |Chebyshev.theta x - x|
      ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| :=
        abs_sub_le _ _ _
    _ ≤ 2 * Real.sqrt x * u + C1 * x * Real.exp (-c1 * u ^ a) := by
        apply add_le_add
        · rw [abs_sub_comm]
          have h := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : (1:ℝ) ≤ x)
          simpa [hLdef] using h
        · exact hpsi_x
    _ ≤ x * Real.exp (-c1 * u ^ a) + C1 * x * Real.exp (-c1 * u ^ a) := by
        linarith [hsqrt_le]
    _ = (1 + C1) * x * Real.exp (-c1 * u ^ a) := by ring

theorem thetaRatePow_of_zeroFreeRegionPow
    {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (hpa : a * (p + 1) ≤ 1)
    (hzfr : ZeroFreeRegionPow p) (hexp : ExplicitFormulaBound) :
    ThetaRatePow a := by
  obtain ⟨c, hc, hzfr'⟩ := hzfr
  obtain ⟨A, B, hA, hB, hexp'⟩ := hexp
  have ha1 : a < 1 := by nlinarith
  obtain ⟨c1, C1, hc1, hC1, hpsi⟩ := psi_rate_eventually hp ha hpa hc hA hB hzfr' hexp'
  have htheta_ev := theta_sub_eventually_of_psi ha ha1 hc1 hC1 hpsi
  rw [Filter.eventually_atTop] at htheta_ev
  obtain ⟨N0, hN0⟩ := htheta_ev
  set N : ℝ := max N0 2 with hNdef
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNpos : 0 < N := by linarith
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  set C : ℝ := max (1 + C1) ((Real.log 4 + 5) * Real.exp (c1 * (Real.log N) ^ a)) with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 1 + C1) (le_max_left _ _)
  refine ⟨c1, C, hc1, hCpos.le, ?_⟩
  intro x hx2
  have hxpos : 0 < x := by linarith
  by_cases hxN : N ≤ x
  · have hN0le : N0 ≤ N := le_max_left _ _
    have h1 := hN0 x (le_trans hN0le hxN)
    have hCge : 1 + C1 ≤ C := le_max_left _ _
    calc |Chebyshev.theta x - x|
        ≤ (1 + C1) * x * Real.exp (-c1 * (Real.log x) ^ a) := h1
      _ ≤ C * x * Real.exp (-c1 * (Real.log x) ^ a) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hCge hxpos.le
  · have hxle : x ≤ N := le_of_lt (lt_of_not_ge hxN)
    have hlogx_le : Real.log x ≤ Real.log N := Real.log_le_log hxpos hxle
    have hLnonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hpow_le : (Real.log x) ^ a ≤ (Real.log N) ^ a :=
      Real.rpow_le_rpow hLnonneg hlogx_le ha.le
    have hexp_ge : 1 ≤ Real.exp (c1 * (Real.log N) ^ a) * Real.exp (-c1 * (Real.log x) ^ a) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := mul_le_mul_of_nonneg_left hpow_le hc1.le
      linarith
    have hcrude : |Chebyshev.theta x - x| ≤ (Real.log 4 + 5) * x := by
      have hθ0 : 0 ≤ Chebyshev.theta x := Chebyshev.theta_nonneg x
      have h1 : |Chebyshev.theta x - x| ≤ Chebyshev.theta x + x := by
        rw [abs_le]; constructor <;> linarith
      have h2 : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
      have h3 : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
        Chebyshev.psi_le_const_mul_self (by linarith)
      linarith
    have hCge2 : (Real.log 4 + 5) * Real.exp (c1 * (Real.log N) ^ a) ≤ C := le_max_right _ _
    have hstep : (Real.log 4 + 5) * x ≤ C * x * Real.exp (-c1 * (Real.log x) ^ a) := by
      have h1 : (Real.log 4 + 5) ≤
          (Real.log 4 + 5) * (Real.exp (c1 * (Real.log N) ^ a) * Real.exp (-c1 * (Real.log x) ^ a)) := by
        nlinarith [mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ Real.log 4 + 5)]
      have h2 : (Real.log 4 + 5) *
            (Real.exp (c1 * (Real.log N) ^ a) * Real.exp (-c1 * (Real.log x) ^ a)) * x
          = ((Real.log 4 + 5) * Real.exp (c1 * (Real.log N) ^ a)) * x
            * Real.exp (-c1 * (Real.log x) ^ a) := by ring
      calc (Real.log 4 + 5) * x
          ≤ ((Real.log 4 + 5) *
              (Real.exp (c1 * (Real.log N) ^ a) * Real.exp (-c1 * (Real.log x) ^ a))) * x :=
            mul_le_mul_of_nonneg_right h1 hxpos.le
        _ = ((Real.log 4 + 5) * Real.exp (c1 * (Real.log N) ^ a)) * x
              * Real.exp (-c1 * (Real.log x) ^ a) := h2
        _ ≤ C * x * Real.exp (-c1 * (Real.log x) ^ a) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right hCge2 hxpos.le
    exact hcrude.trans hstep

lemma thetaRatePow_mono {a b : ℝ} (hb0 : 0 < b) (hab : b ≤ a) (h : ThetaRatePow a) :
    ThetaRatePow b := by
  obtain ⟨c, C, hc, hC, hb⟩ := h
  set C' : ℝ := max C ((Real.log 4 + 5) * Real.exp c) with hC'def
  have hC'pos : 0 < C' :=
    lt_of_lt_of_le (by positivity : 0 < (Real.log 4 + 5) * Real.exp c) (le_max_right _ _)
  refine ⟨c, C', hc, hC'pos.le, ?_⟩
  intro x hx2
  have hxpos : 0 < x := by linarith
  by_cases hL1 : 1 ≤ Real.log x
  · have hpow : (Real.log x) ^ b ≤ (Real.log x) ^ a :=
      Real.rpow_le_rpow_of_exponent_le hL1 hab
    have hexp : Real.exp (-c * (Real.log x) ^ a) ≤ Real.exp (-c * (Real.log x) ^ b) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hCge : C ≤ C' := le_max_left _ _
    have h1 : C * x ≤ C' * x := mul_le_mul_of_nonneg_right hCge hxpos.le
    have hB : C * x * Real.exp (-c * (Real.log x) ^ a)
        ≤ C' * x * Real.exp (-c * (Real.log x) ^ b) :=
      le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hexp (mul_nonneg hC'pos.le hxpos.le))
    exact (hb x hx2).trans hB
  · have hcrude : |Chebyshev.theta x - x| ≤ (Real.log 4 + 5) * x := by
      have hθ0 : 0 ≤ Chebyshev.theta x := Chebyshev.theta_nonneg x
      have h1 : |Chebyshev.theta x - x| ≤ Chebyshev.theta x + x := by
        rw [abs_le]; constructor <;> linarith
      have h2 : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
      have h3 : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
        Chebyshev.psi_le_const_mul_self (by linarith)
      linarith
    have hexp_ge : 1 ≤ Real.exp c * Real.exp (-c * (Real.log x) ^ b) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hLb_le : (Real.log x) ^ b ≤ 1 := by
        have := Real.rpow_le_rpow hL0 (le_of_lt (lt_of_not_ge hL1)) hb0.le
        simpa using this
      nlinarith
    have hCge2 : (Real.log 4 + 5) * Real.exp c ≤ C' := le_max_right _ _
    have hstep : (Real.log 4 + 5) * x ≤ C' * x * Real.exp (-c * (Real.log x) ^ b) := by
      have h1 : (Real.log 4 + 5) ≤
          (Real.log 4 + 5) * (Real.exp c * Real.exp (-c * (Real.log x) ^ b)) := by
        nlinarith [mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ Real.log 4 + 5)]
      calc (Real.log 4 + 5) * x
          ≤ ((Real.log 4 + 5) * (Real.exp c * Real.exp (-c * (Real.log x) ^ b))) * x :=
            mul_le_mul_of_nonneg_right h1 hxpos.le
        _ = ((Real.log 4 + 5) * Real.exp c) * x * Real.exp (-c * (Real.log x) ^ b) := by ring
        _ ≤ C' * x * Real.exp (-c * (Real.log x) ^ b) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right hCge2 hxpos.le
    exact hcrude.trans hstep


/-! ### Corollaries -/

/-- The unconditional log-shaped zero-free region, from Z9 + Z10. -/
theorem zeroFreeRegion_pow10 : ZeroFreeRegionPow 10 := by
  obtain ⟨c, hc, h⟩ :=
    PowerfulDensityZ9.exists_zero_free_region_of_strip_growth
      PowerfulDensityZ10.exists_strip_growth_bound
  refine ⟨c, hc, ?_⟩
  intro s hs hre
  have h' : 1 - c / (Real.log (|s.im| + 2)) ^ 10 ≤ s.re := by
    simpa [Real.rpow_natCast] using hre
  exact h s hs h'

/-- Rate `x exp(-c (log x)^{1/11})` from the exponent-10 zero-free region and the
truncated explicit formula. -/
theorem thetaRatePow_inv11 (hexp : ExplicitFormulaBound) :
    ThetaRatePow (1 / 11 : ℝ) :=
  thetaRatePow_of_zeroFreeRegionPow (p := 10) (a := (1 / 11 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) zeroFreeRegion_pow10 hexp

/-- Weaker rate `x exp(-c (log x)^{1/20})`, immediate from `1/11`. -/
theorem thetaRatePow_inv20 (hexp : ExplicitFormulaBound) :
    ThetaRatePow (1 / 20 : ℝ) :=
  thetaRatePow_mono (by norm_num) (by norm_num) (thetaRatePow_inv11 hexp)

/-- If the zero-free region is improved to exponent `9`, the exact `L6d` rate
`x exp(-c (log x)^{1/10})` follows (still assuming the truncated explicit formula). -/
theorem thetaRate_of_zeroFreeRegionPow9
    (hzfr9 : ZeroFreeRegionPow 9) (hexp : ExplicitFormulaBound) : ThetaRate :=
  thetaRate_iff.mpr
    (thetaRatePow_of_zeroFreeRegionPow (p := 9) (a := (1 / 10 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hzfr9 hexp)

end

end Erdos950L6e
