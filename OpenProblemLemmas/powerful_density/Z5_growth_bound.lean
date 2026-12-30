module

public import Mathlib

@[expose] public section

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
