module

public import Mathlib

@[expose] public section

/-!
# Z7 (partial): logarithmic derivative bound for `ζ` on `Re s > 1`

The full quantitative zero-free region needs the uniform bound
`|ζ'(s)/ζ(s)| ≤ C * log(|Im s| + 2)^2` on `Re s ≥ 1 - c / log(|Im s| + 2)`.
This file proves the Euler-product / von Mangoldt half of that estimate: the
logarithmic derivative is bounded by `4 / (Re s - 1)^2` on the half-plane
`Re s > 1`.

The proof uses Mathlib's identity
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div : L ↗Λ s = - ζ'(s)/ζ(s)` for
`Re s > 1`, the pointwise bound `Λ n ≤ log n`, and the elementary estimate
`log n ≤ n^(δ/2) / (δ/2)` together with the integral test for the resulting
`p`-series.
-/

open Complex Filter Topology MeasureTheory
open scoped LSeries.notation ArithmeticFunction

set_option maxHeartbeats 800000

namespace PowerfulDensityZ7

noncomputable section

/-- Tail bound for the `p`-series starting at `n = 2`:
`∑_{n ≥ 2} n^{-p} ≤ 1 / (p - 1)` for `p > 1`. -/
theorem pSeries_tail_le {p : ℝ} (hp : 1 < p) :
    ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (-p)) ≤ 1 / (p - 1) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    refine (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -p ≤ 0)).mono ?_
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by simpa using Set.mem_Ici.mp hx
    exact lt_of_lt_of_le zero_lt_one hx1
  have hintegrable : IntegrableOn (fun x : ℝ => x ^ (-p)) (Set.Ioi ((1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1)
      (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ))
  have hnonneg : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ t ^ (-p) := by
    intro t ht
    exact Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  have h := AntitoneOn.tsum_comp_add_le_integral (N := 1)
    (f := fun x : ℝ => x ^ (-p)) hanti hintegrable hnonneg
  have hintval : ∫ x in Set.Ioi ((1 : ℕ) : ℝ), x ^ (-p) = 1 / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -p < -1)
      (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ))]
    have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1, Real.one_rpow]
    have hp1 : p - 1 ≠ 0 := by linarith
    have h1p : 1 - p ≠ 0 := by linarith
    have hsub : (-p + 1 : ℝ) = 1 - p := by ring
    rw [hsub, div_eq_div_iff h1p hp1]
    ring
  have hsum_eq : ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (-p))
      = ∑' n : ℕ, (((n + 1 + 1 : ℕ) : ℝ) ^ (-p)) := by
    apply tsum_congr
    intro n
    have hn : n + 2 = n + 1 + 1 := by omega
    rw [hn]
  rw [hsum_eq]
  exact h.trans (le_of_eq hintval)

/-- **Logarithmic derivative bound on `Re s > 1`.**
For `s` with `1 < Re s`,
`‖ζ'(s) / ζ(s)‖ ≤ 4 / (Re s - 1)^2`. -/
theorem norm_log_deriv_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 4 / (s.re - 1) ^ 2 := by
  set d : ℝ := s.re - 1 with hddef
  have hd : 0 < d := by rw [hddef]; linarith
  have hdne : d ≠ 0 := ne_of_gt hd
  set p : ℝ := 1 + d / 2 with hpdef
  have hp : 1 < p := by rw [hpdef]; linarith
  have hdhalf : 0 < d / 2 := by linarith
  -- rewrite the logarithmic derivative as the von Mangoldt L-series
  have hlogderiv : deriv riemannZeta s / riemannZeta s = - L ↗Λ s := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    rw [h]
    ring
  rw [hlogderiv, norm_neg]
  -- the comparison sequence on ℕ
  set g : ℕ → ℝ := fun n => Real.log (n : ℝ) / ((n : ℝ) ^ s.re) with hgdef
  -- pointwise estimate against the p-series
  have hg_bound : ∀ n : ℕ, g n ≤ (2 / d) * ((n : ℝ) ^ (-p)) := by
    intro n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · have h0 : (0 : ℝ) ^ (-p) = 0 := Real.zero_rpow (by linarith : -p ≠ 0)
        simp [g, h0]
      · simp [g]
        positivity
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (d / 2) / (d / 2) :=
        Real.log_le_rpow_div (le_of_lt hnpos) hdhalf
      have hsplit : (n : ℝ) ^ s.re = (n : ℝ) ^ (d / 2) * (n : ℝ) ^ p := by
        rw [← Real.rpow_add hnpos]
        congr 1
        rw [hpdef, hddef]
        ring
      have hstep : g n ≤ ((n : ℝ) ^ (d / 2) / (d / 2)) /
          ((n : ℝ) ^ (d / 2) * (n : ℝ) ^ p) := by
        unfold g
        rw [hsplit]
        exact div_le_div_of_nonneg_right hlog (by positivity)
      have hrw : ((n : ℝ) ^ (-p)) = ((n : ℝ) ^ p)⁻¹ := Real.rpow_neg (le_of_lt hnpos) p
      rw [hrw]
      calc g n ≤ ((n : ℝ) ^ (d / 2) / (d / 2)) /
            ((n : ℝ) ^ (d / 2) * (n : ℝ) ^ p) := hstep
        _ = (2 / d) * ((n : ℝ) ^ p)⁻¹ := by
            have hpos1 : (n : ℝ) ^ (d / 2) ≠ 0 := by positivity
            have hpos2 : (n : ℝ) ^ p ≠ 0 := by positivity
            have hd2 : d / 2 ≠ 0 := by positivity
            field_simp
  -- summability of the comparison p-series
  have hpSeries_summable : Summable (fun n : ℕ => ((n : ℝ) ^ (-p))) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ p) :=
      Real.summable_one_div_nat_rpow.mpr hp
    refine h1.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hR_summable : Summable (fun n : ℕ => (2 / d) * ((n : ℝ) ^ (-p))) :=
    hpSeries_summable.mul_left (2 / d)
  have hg_summable : Summable g := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => hg_bound n) hR_summable
    unfold g
    by_cases hn : n = 0
    · subst n; simp
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact div_nonneg (Real.log_nonneg h1) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- summability of the norm terms
  have hΛ_summable : LSeriesSummable (↗Λ) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hnorm_summable : Summable (fun n : ℕ => ‖LSeries.term (↗Λ) s n‖) :=
    summable_norm_iff.mpr hΛ_summable
  -- termwise comparison with g
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (↗Λ) s n‖ ≤ g n := by
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn, g]
    · simp only [hn, if_false]
      have hΛ : ‖(↗Λ : ℕ → ℂ) n‖ = ArithmeticFunction.vonMangoldt n := by
        simp [ArithmeticFunction.vonMangoldt_nonneg]
      rw [hΛ]
      have hle : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- drop the first two terms (both zero)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hg_shift : ∑' n : ℕ, g n = ∑' n : ℕ, g (n + 2) := by
    have hg_succ : Summable (fun n : ℕ => g (n + 1)) :=
      (summable_nat_add_iff 1).mpr hg_summable
    rw [hg_summable.tsum_eq_zero_add, hg0, zero_add, hg_succ.tsum_eq_zero_add]
    have h1 : g (0 + 1) = 0 := by simpa using hg1
    rw [h1, zero_add]
  -- the shifted comparison sum
  have hshift_summable : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-p)) :=
    (summable_nat_add_iff 2).mpr hpSeries_summable
  have hR_shift_summable : Summable (fun n : ℕ => (2 / d) * (((n + 2 : ℕ) : ℝ) ^ (-p))) :=
    hshift_summable.mul_left (2 / d)
  have hg_shift_le : ∀ n : ℕ, g (n + 2) ≤ (2 / d) * (((n + 2 : ℕ) : ℝ) ^ (-p)) := by
    intro n
    exact hg_bound (n + 2)
  have htsum_le : ∑' n : ℕ, g n ≤ (2 / d) * ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (-p)) := by
    rw [hg_shift]
    have h1 : ∑' n : ℕ, g (n + 2)
        ≤ ∑' n : ℕ, (2 / d) * (((n + 2 : ℕ) : ℝ) ^ (-p)) :=
      ((summable_nat_add_iff 2).mpr hg_summable).tsum_le_tsum hg_shift_le hR_shift_summable
    rw [tsum_mul_left] at h1
    exact h1
  have htail := pSeries_tail_le hp
  have hpsum_eq : 1 / (p - 1) = 2 / d := by
    rw [hpdef]
    have hp1 : (1 + d / 2 - 1) ≠ 0 := by linarith
    field_simp [hp1, hdne]
    ring
  rw [hpsum_eq] at htail
  -- combine
  calc ‖L ↗Λ s‖ ≤ ∑' n : ℕ, ‖LSeries.term (↗Λ) s n‖ :=
        norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ ∑' n : ℕ, g n := hnorm_summable.tsum_le_tsum hterm_le hg_summable
    _ ≤ (2 / d) * ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (-p)) := htsum_le
    _ ≤ (2 / d) * (2 / d) := by
        exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 4 / d ^ 2 := by field_simp [hdne]; ring

/-- Uniform form: there is a constant `C > 0` with
`‖ζ'(s)/ζ(s)‖ ≤ C / (Re s - 1)^2` for all `Re s > 1`. -/
theorem exists_log_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 < s.re →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C / (s.re - 1) ^ 2 :=
  ⟨4, by norm_num, fun s hs => norm_log_deriv_riemannZeta_le hs⟩

end

end PowerfulDensityZ7
