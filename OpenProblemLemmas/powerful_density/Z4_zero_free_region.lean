module

public import Mathlib

@[expose] public section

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
