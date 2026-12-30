module

public import Mathlib

@[expose] public section

/-!
# L6h: short-interval prime error (partial results)

The target from `L6f_inner_replacement.lean` is

```
ShortIntervalPrimeError :
  ∃ C ≥ 0, ∀ q ≥ 32, ∀ t, 1 ≤ t → t ≤ q - 2 →
    |(π (q - 1) - π (q - 1 - t)) - ∫_{q-1-t}^{q-1} ds / log s| ≤ C * (1 + log t).
```

This file does **not** prove the logarithmic-in-`t` bound.  It proves the
best elementary unconditional partial results of the `C * t` type:

* `shortIntervalPrimeError_sum_linear`: with the interval integral replaced
  by the Riemann sum `∑_{k = q-t}^{q-1} 1 / log k`,
  ```
  |(π (q-1) - π (q-1-t)) - ∑_{k=q-t}^{q-1} 1 / log k| ≤ 2 * t
  ```
  for all `q ≥ 32` and `1 ≤ t ≤ q - 2`.
* `shortIntervalPrimeError_integral_linear`: for the genuine interval
  integral (restricted to `t ≤ q - 3`, so that the lower endpoint
  `q - 1 - t ≥ 2` avoids the non-integrable singularity of `1 / log s` at
  `s = 1`),
  ```
  |(π (q-1) - π (q-1-t)) - ∫_{q-1-t}^{q-1} ds / log s| ≤ 2 * t
  ```
  for all `q ≥ 32` and `1 ≤ t ≤ q - 3`.

Both follow from the completely elementary estimate that an interval of
length `t` contains at most `t` primes (`π (q-1) - π (q-1-t) ≤ t`), together
with `1 / log k ≤ 1 / log 2 ≤ 2` on the interval (since `q - t ≥ 2` and
`log 2 ≥ 1/2`).

## Missing step (named)

Upgrading `C * t` to `C * (1 + log t)` is the genuine missing step
`ShortIntervalPrimeError`.  The trivial count bound is far too lossy when
`t` is large (for `t = q - 2`, `t` is of size `q` while `log t` is only
`log q`, whereas both sides are `~ q / log q`).  Closing it needs a
prime-number-theorem error with strong cancellation in short intervals
(e.g. a zero-free-region estimate `π(y) - li(y) = O(y exp(-c (log y)^{1/10}))`
does not by itself give a bound uniform in `t` after taking absolute
values; one needs the oscillating-error version, or RH-quality
short-interval information).  We state the definition but do not prove it.
-/

open Finset Real Filter MeasureTheory intervalIntegral
open scoped BigOperators Nat.Prime Topology

namespace Erdos950L6h

noncomputable section

/-- The original target statement, recorded for reference (not proved here). -/
def ShortIntervalPrimeError : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 32 ≤ q → ∀ t : ℕ, 1 ≤ t → t ≤ q - 2 →
    |((Nat.primeCounting (q - 1) : ℝ) - (Nat.primeCounting (q - 1 - t) : ℝ))
        - ∫ s in (((q - 1 - t : ℕ) : ℝ))..(((q - 1 : ℕ) : ℝ)), 1 / Real.log s|
      ≤ C * (1 + Real.log (t : ℝ))

/-- The sum-over-`k` version of the target statement. -/
def ShortIntervalPrimeErrorSum : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 32 ≤ q → ∀ t : ℕ, 1 ≤ t → t ≤ q - 2 →
    |((Nat.primeCounting (q - 1) : ℝ) - (Nat.primeCounting (q - 1 - t) : ℝ))
        - ∑ k ∈ Finset.Icc (q - t) (q - 1), (1 : ℝ) / Real.log (k : ℝ)|
      ≤ C * (1 + Real.log (t : ℝ))

/-! ### Elementary estimates -/

lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h : Real.log ((1 : ℝ) / 2) ≤ (1 : ℝ) / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [show ((1 : ℝ) / 2) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith

lemma log_two_pos' : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

lemma inv_log_two_le_two : (1 : ℝ) / Real.log 2 ≤ 2 := by
  have h := log_two_ge_half
  have hpos := log_two_pos'
  have h' : (1 : ℝ) / Real.log 2 ≤ 1 / ((1 : ℝ) / 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  norm_num at h'
  simpa [one_div] using h'

/-- An interval `(a, a+t]` of length `t` contains at most `t` primes. -/
lemma primeCounting_diff_le_nat (a t : ℕ) :
    Nat.primeCounting (a + t) - Nat.primeCounting a ≤ t := by
  have hBA : Nat.primesLE a ⊆ Nat.primesLE (a + t) :=
    Nat.primesLE_mono (Nat.le_add_right a t)
  have hcard : #(Nat.primesLE (a + t) \ Nat.primesLE a)
      = Nat.primeCounting (a + t) - Nat.primeCounting a := by
    rw [Finset.card_sdiff_of_subset hBA]
    simp
  have hsub : Nat.primesLE (a + t) \ Nat.primesLE a ⊆ Finset.Ioc a (a + t) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpA, hpB⟩ := hp
    rw [Nat.mem_primesLE] at hpA hpB
    have hpa : ¬p ≤ a := fun h => hpB ⟨h, hpA.2⟩
    rw [Finset.mem_Ioc]
    exact ⟨Nat.lt_of_not_le hpa, hpA.1⟩
  have hle : #(Nat.primesLE (a + t) \ Nat.primesLE a)
      ≤ #(Finset.Ioc a (a + t)) := Finset.card_le_card hsub
  simp only [Nat.card_Ioc] at hle
  have hsub' : (a + t) - a = t := Nat.add_sub_cancel_left a t
  rw [hsub'] at hle
  rwa [hcard] at hle

lemma primeCounting_diff_nonneg (a t : ℕ) :
    0 ≤ (Nat.primeCounting (a + t) : ℝ) - (Nat.primeCounting a : ℝ) := by
  have hmono : Nat.primeCounting a ≤ Nat.primeCounting (a + t) :=
    Nat.monotone_primeCounting (Nat.le_add_right a t)
  exact sub_nonneg.mpr (by exact_mod_cast hmono)

lemma primeCounting_diff_le (a t : ℕ) :
    (Nat.primeCounting (a + t) : ℝ) - (Nat.primeCounting a : ℝ) ≤ (t : ℝ) := by
  have hnat := primeCounting_diff_le_nat a t
  have hmono : Nat.primeCounting a ≤ Nat.primeCounting (a + t) :=
    Nat.monotone_primeCounting (Nat.le_add_right a t)
  have hcast : ((Nat.primeCounting (a + t) - Nat.primeCounting a : ℕ) : ℝ)
      = (Nat.primeCounting (a + t) : ℝ) - (Nat.primeCounting a : ℝ) :=
    Nat.cast_sub hmono
  rw [← hcast]
  exact_mod_cast hnat

/-- Each term of the Riemann sum is at most `2`, since `k ≥ 2` and
`log 2 ≥ 1/2`. -/
lemma sum_inv_log_nonneg (q t : ℕ) (hq : 2 ≤ q) (ht : t ≤ q - 2) :
    0 ≤ ∑ k ∈ Finset.Icc (q - t) (q - 1), (1 : ℝ) / Real.log (k : ℝ) := by
  apply Finset.sum_nonneg
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
    have : 2 ≤ k := by omega
    exact_mod_cast this
  exact div_nonneg zero_le_one (Real.log_pos (by linarith)).le

lemma sum_inv_log_le (q t : ℕ) (hq : 2 ≤ q) (ht1 : 1 ≤ t) (ht : t ≤ q - 2) :
    (∑ k ∈ Finset.Icc (q - t) (q - 1), (1 : ℝ) / Real.log (k : ℝ))
      ≤ 2 * (t : ℝ) := by
  have hterm : ∀ k ∈ Finset.Icc (q - t) (q - 1),
      (1 : ℝ) / Real.log (k : ℝ) ≤ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      have : 2 ≤ k := by omega
      exact_mod_cast this
    have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (k : ℝ) := by
      have hlog2 : Real.log 2 ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by norm_num) hk2
      linarith [log_two_ge_half]
    have h' : (1 : ℝ) / Real.log (k : ℝ) ≤ 1 / ((1 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_ge
    norm_num at h'
    simpa [one_div] using h'
  have hsum := Finset.sum_le_sum hterm
  have hcard : (Finset.Icc (q - t) (q - 1)).card = t := by
    simp only [Nat.card_Icc]
    omega
  calc (∑ k ∈ Finset.Icc (q - t) (q - 1), (1 : ℝ) / Real.log (k : ℝ))
      ≤ ∑ _k ∈ Finset.Icc (q - t) (q - 1), (2 : ℝ) := hsum
    _ = ((Finset.Icc (q - t) (q - 1)).card : ℝ) * 2 := by simp
    _ = 2 * (t : ℝ) := by rw [hcard]; ring

/-- On `[q-1-t, q-1]` (with `t ≤ q - 3`), `1 / log s ≤ 1 / log 2 ≤ 2`. -/
lemma integral_inv_log_nonneg (q t : ℕ) (hq : 3 ≤ q) (ht : t ≤ q - 3) :
    0 ≤ ∫ s in (((q - 1 - t : ℕ) : ℝ))..(((q - 1 : ℕ) : ℝ)),
      (1 : ℝ) / Real.log s := by
  apply intervalIntegral.integral_nonneg
  · exact_mod_cast (by omega : q - 1 - t ≤ q - 1)
  · intro s hs
    have hs2 : (2 : ℝ) ≤ s := by
      have h2 : (2 : ℝ) ≤ ((q - 1 - t : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ q - 1 - t)
      linarith [hs.1]
    exact div_nonneg zero_le_one (Real.log_pos (by linarith)).le

lemma integral_inv_log_le (q t : ℕ) (hq : 3 ≤ q) (ht : t ≤ q - 3) :
    (∫ s in (((q - 1 - t : ℕ) : ℝ))..(((q - 1 : ℕ) : ℝ)),
      (1 : ℝ) / Real.log s) ≤ 2 * (t : ℝ) := by
  have hab : ((q - 1 - t : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : q - 1 - t ≤ q - 1)
  have ha2 : (2 : ℝ) ≤ ((q - 1 - t : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ q - 1 - t)
  have hcont : ContinuousOn (fun s : ℝ => (1 : ℝ) / Real.log s)
      (Set.uIcc (((q - 1 - t : ℕ) : ℝ)) (((q - 1 : ℕ) : ℝ))) := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs2 : (2 : ℝ) ≤ s := le_trans ha2 hs.1
    have hsne : s ≠ 0 := by linarith
    have hlogne : Real.log s ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    exact (continuousAt_const.div (Real.continuousAt_log hsne) hlogne).continuousWithinAt
  have hint : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / Real.log s) volume
      (((q - 1 - t : ℕ) : ℝ)) (((q - 1 : ℕ) : ℝ)) := hcont.intervalIntegrable
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / Real.log 2) volume
      (((q - 1 - t : ℕ) : ℝ)) (((q - 1 : ℕ) : ℝ)) := intervalIntegrable_const
  have hle : ∀ s ∈ Set.Icc (((q - 1 - t : ℕ) : ℝ)) (((q - 1 : ℕ) : ℝ)),
      (1 : ℝ) / Real.log s ≤ 1 / Real.log 2 := by
    intro s hs
    have hs2 : (2 : ℝ) ≤ s := le_trans ha2 hs.1
    have hlogge : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) hs2
    exact div_le_div_of_nonneg_left (by norm_num) log_two_pos' hlogge
  have hmono := intervalIntegral.integral_mono_on hab hint hconst hle
  have hdiff : (((q - 1 : ℕ) : ℝ) - ((q - 1 - t : ℕ) : ℝ)) = (t : ℝ) := by
    have h1 : q - 1 - t ≤ q - 1 := by omega
    have hcast : ((q - 1 - (q - 1 - t) : ℕ) : ℝ)
        = ((q - 1 : ℕ) : ℝ) - ((q - 1 - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub h1]
    have hsub : q - 1 - (q - 1 - t) = t := by omega
    rw [hsub] at hcast
    exact hcast.symm
  have hval : ∫ _s in (((q - 1 - t : ℕ) : ℝ))..(((q - 1 : ℕ) : ℝ)),
      ((1 : ℝ) / Real.log 2)
      = (t : ℝ) * (1 / Real.log 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hdiff]
  calc (∫ s in (((q - 1 - t : ℕ) : ℝ))..(((q - 1 : ℕ) : ℝ)),
        (1 : ℝ) / Real.log s)
      ≤ ∫ _s in (((q - 1 - t : ℕ) : ℝ))..(((q - 1 : ℕ) : ℝ)),
          ((1 : ℝ) / Real.log 2) := hmono
    _ = (t : ℝ) * (1 / Real.log 2) := hval
    _ ≤ (t : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left inv_log_two_le_two (Nat.cast_nonneg t)
    _ = 2 * (t : ℝ) := by ring

/-! ### Main partial theorems -/

/-- The Riemann-sum replacement version of the short-interval error, with
the elementary linear bound `2 * t`. -/
theorem shortIntervalPrimeError_sum_linear :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 32 ≤ q → ∀ t : ℕ, 1 ≤ t → t ≤ q - 2 →
      |((Nat.primeCounting (q - 1) : ℝ) - (Nat.primeCounting (q - 1 - t) : ℝ))
          - ∑ k ∈ Finset.Icc (q - t) (q - 1), (1 : ℝ) / Real.log (k : ℝ)|
        ≤ C * (t : ℝ) := by
  refine ⟨2, by norm_num, ?_⟩
  intro q _hq t _ht1 ht2
  have haq : q - 1 - t + t = q - 1 := by omega
  have hdiff_nonneg : 0 ≤ (Nat.primeCounting (q - 1) : ℝ)
      - (Nat.primeCounting (q - 1 - t) : ℝ) := by
    have h := primeCounting_diff_nonneg (q - 1 - t) t
    rwa [haq] at h
  have hdiff_le : (Nat.primeCounting (q - 1) : ℝ)
      - (Nat.primeCounting (q - 1 - t) : ℝ) ≤ (t : ℝ) := by
    have h := primeCounting_diff_le (q - 1 - t) t
    rwa [haq] at h
  have hq2 : 2 ≤ q := by omega
  have hsum_nonneg := sum_inv_log_nonneg q t hq2 ht2
  have hsum_le := sum_inv_log_le q t hq2 _ht1 ht2
  rw [abs_le]
  constructor <;> linarith

/-- The genuine interval-integral version of the short-interval error, with
the elementary linear bound `2 * t` (valid for `t ≤ q - 3`, keeping the lower
endpoint at least `2`). -/
theorem shortIntervalPrimeError_integral_linear :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 32 ≤ q → ∀ t : ℕ, 1 ≤ t → t ≤ q - 3 →
      |((Nat.primeCounting (q - 1) : ℝ) - (Nat.primeCounting (q - 1 - t) : ℝ))
          - ∫ s in (((q - 1 - t : ℕ) : ℝ))..(((q - 1 : ℕ) : ℝ)),
              (1 : ℝ) / Real.log s|
        ≤ C * (t : ℝ) := by
  refine ⟨2, by norm_num, ?_⟩
  intro q _hq t _ht1 ht3
  have ht2 : t ≤ q - 2 := by omega
  have haq : q - 1 - t + t = q - 1 := by omega
  have hdiff_nonneg : 0 ≤ (Nat.primeCounting (q - 1) : ℝ)
      - (Nat.primeCounting (q - 1 - t) : ℝ) := by
    have h := primeCounting_diff_nonneg (q - 1 - t) t
    rwa [haq] at h
  have hdiff_le : (Nat.primeCounting (q - 1) : ℝ)
      - (Nat.primeCounting (q - 1 - t) : ℝ) ≤ (t : ℝ) := by
    have h := primeCounting_diff_le (q - 1 - t) t
    rwa [haq] at h
  have hq3 : 3 ≤ q := by omega
  have hint_nonneg := integral_inv_log_nonneg q t hq3 ht3
  have hint_le := integral_inv_log_le q t hq3 ht3
  rw [abs_le]
  constructor <;> linarith

end

end Erdos950L6h
