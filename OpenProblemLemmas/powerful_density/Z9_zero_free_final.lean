module

public import Mathlib

@[expose] public section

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
