module

public import Mathlib

@[expose] public section

/-!
# L6f: the inner replacement `InnerSum q ≈ J q`

We study the one-variable prime-to-integral replacement for fixed `q`:
```
InnerSum q = ∑_{p < q, p prime} log(q-p)/(q-p)
J q        = ∫_2^{q-1} log(q-u)/((q-u) log u) du
```
and the target statement (`InnerReplacement` in `L6d_pnt_replacement.lean`)
```
∃ C ≥ 0, ∀ q ≥ 32, |InnerSum q - J q| ≤ C.
```

## What is proved here (unconditionally)

`inner_replacement_log_sq`:
```
∃ C ≥ 0, ∀ q : ℕ, 32 ≤ q →
  |InnerSum q - J (q : ℝ)| ≤ C * (Real.log q)^2.
```
This is an elementary bound, with `C = 2 + 1/(2 log 2)`:
* `InnerSum q ≤ ∑_{d=1}^{q-2} log q / d ≤ log q * (1 + log q) ≤ 2 (log q)^2`
  (every prime term is bounded by `log q / d`, and the reciprocal sum is at
  most the harmonic number `H_{q-1} ≤ 1 + log q`);
* `0 ≤ J q ≤ (log(q-2))^2 / (2 log 2)` (replace `1/log u` by `1/log 2` and
  integrate `log v / v` exactly);
* hence `|InnerSum q - J q| ≤ InnerSum q + J q ≤ C (log q)^2`.

We also record the equivalent `d`-variable form
`J_eq_integral : J t = ∫_1^{t-2} gfun d / log(t-d) dd`.

## The missing step (named)

`InnerReplacement` itself (a uniform bound `O(1)`, rather than `O((log q)^2)`)
is **not proved here**.  Write `a_d = 1_{q-d prime}`, `g(d) = log d / d`,
`A(t) = ∑_{d ≤ t} a_d` and `E_q(t) = A(t) - ∫_1^t ds/log(q-s)`.
Summation by parts (the "minor details" of Gorodetsky's Lemma 3) gives
```
InnerSum q - J q = E_q(q-2) g(q-2) - ∫_1^{q-2} E_q(t) g'(t) dt,
```
and, with `e(y) = π(y) - li(y)`, the boundary terms cancel and this is
```
InnerSum q - J q = ∫_1^{q-2} e(q-1-t) g'(t) dt.
```
Because `g'(t) = (1 - log t)/t^2` has bounded total variation
(`∫_1^∞ |g'| = 2/e`), a uniform `O(1)` bound follows from a uniform bound
`|E_q(t)| ≤ C (1 + log t)` on the **short-interval prime-counting error**
`E_q(t) = (π(q-1) - π(q-1-t)) - (li(q-1) - li(q-1-t))`.
Equivalently it suffices to have the oscillating error `e(y) = π(y) - li(y)`
controlled with square-root-type cancellation (RH-quality short-interval
information), not merely the pointwise rate `e(y) = O(y exp(-c (log y)^{1/10}))`
that follows from `ThetaRate` (which after crude absolute values only yields
`O(q exp(-c (log q)^{1/10}))`, weaker than `O((log q)^2)`).
The named missing input is therefore:

`ShortIntervalPrimeError` : there is `C ≥ 0` such that for all `q ≥ 32` and all
`1 ≤ t ≤ q-2`,
`|(π(q-1) - π(q-1-t)) - (li(q-1) - li(q-1-t))| ≤ C * (1 + log t)`.

(`li` is the logarithmic integral; in integral form the comparison density is
`1/log(q-s)` on `[q-1-t, q-1]`.)  With this input the partial-summation
identity above gives `InnerReplacement` with a constant proportional to `C`.
-/

open Finset Real Filter MeasureTheory intervalIntegral
open scoped BigOperators Nat.Prime Topology

namespace Erdos950L6f

noncomputable section

/-- `log u / u`, the kernel of Lemma 3. -/
def gfun (u : ℝ) : ℝ := Real.log u / u

@[simp] lemma gfun_one : gfun 1 = 0 := by simp [gfun]

lemma gfun_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ gfun u := by
  have h1 : (0 : ℝ) < u := by linarith
  exact div_nonneg (Real.log_nonneg hu) h1.le

lemma gfun_le_one {u : ℝ} (hu : 1 ≤ u) : gfun u ≤ 1 := by
  have h1 : (0 : ℝ) < u := by linarith
  have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos h1
  have h3 : Real.log u ≤ u := by linarith
  rw [gfun, div_le_one h1]
  exact h3

lemma continuousAt_gfun {v : ℝ} (hv : v ≠ 0) : ContinuousAt gfun v := by
  unfold gfun
  exact (Real.continuousAt_log hv).div continuousAt_id hv

lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num : (1 : ℝ) < 2)

/-- The inner integral of the L6 asymptotic: `∫_2^{t-1} log(t-u)/((t-u) log u) du`. -/
def J (t : ℝ) : ℝ := ∫ u in (2:ℝ)..(t-1), gfun (t-u) / Real.log u

/-- The inner prime sum for fixed `q`: `∑_{p<q prime} log(q-p)/(q-p)`. -/
def InnerSum (q : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesBelow q, gfun (((q - p : ℕ) : ℝ))

/-- The target statement: a uniform bounded error for the one-variable
prime-to-integral replacement. -/
def InnerReplacement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 32 ≤ q → |InnerSum q - J (q : ℝ)| ≤ C

/-- The named missing step: a uniform `1 + log t` bound for the error of
counting primes in a short interval of length `t` ending at `q - 1`, against
the logarithmic-integral comparison `∫_{q-1-t}^{q-1} ds / log s`.
With this hypothesis, summation by parts gives `InnerReplacement`. -/
def ShortIntervalPrimeError : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 32 ≤ q → ∀ t : ℕ, 1 ≤ t → t ≤ q - 2 →
    |((Nat.primeCounting (q - 1) : ℝ) - (Nat.primeCounting (q - 1 - t) : ℝ))
        - ∫ s in ((q - 1 - t : ℕ) : ℝ)..((q - 1 : ℕ) : ℝ), 1 / Real.log s|
      ≤ C * (1 + Real.log (t : ℝ))

/-! ### Integral of `gfun` -/

lemma integral_gfun_one {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ v in (1:ℝ)..Y, gfun v = (Real.log Y)^2 / 2 := by
  have hderiv : ∀ v ∈ Set.uIcc (1:ℝ) Y,
      HasDerivAt (fun v : ℝ => (Real.log v) * (Real.log v) / 2) (gfun v) v := by
    intro v hv
    rw [Set.uIcc_of_le hY] at hv
    have hv1 : (1:ℝ) ≤ v := hv.1
    have hvne : v ≠ 0 := by linarith
    have h1 : HasDerivAt (fun v : ℝ => Real.log v) v⁻¹ v := Real.hasDerivAt_log hvne
    have h2 := h1.mul h1
    have h3 : HasDerivAt (fun v : ℝ => (Real.log v) * (Real.log v) / 2)
        ((v⁻¹ * Real.log v + Real.log v * v⁻¹)/2) v := h2.div_const 2
    have heq : (v⁻¹ * Real.log v + Real.log v * v⁻¹)/2 = gfun v := by
      rw [gfun]; field_simp; ring
    rw [← heq]
    exact h3
  have hint : IntervalIntegrable gfun volume (1:ℝ) Y := by
    apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [Set.uIcc_of_le hY] at hv
    exact (continuousAt_gfun (by linarith [hv.1] : v ≠ 0)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.log_one]
  ring

/-- `d`-variable form of `J`: `J t = ∫_1^{t-2} log d/(d log(t-d)) dd`. -/
lemma J_eq_integral {t : ℝ} (_ht : 3 ≤ t) :
    J t = ∫ d in (1:ℝ)..(t-2), gfun d / Real.log (t-d) := by
  have heq : J t = ∫ u in (2:ℝ)..(t-1),
      (fun v : ℝ => gfun v / Real.log (t-v)) (t-u) := by
    simp only [J]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    have : t - (t - u) = u := by ring
    rw [this]
  rw [heq, intervalIntegral.integral_comp_sub_left
      (f := fun v : ℝ => gfun v / Real.log (t-v)) (d := t)]
  have h1 : t - (t-1) = (1:ℝ) := by ring
  rw [h1]

/-! ### Bounds for `J` -/

lemma J_nonneg {t : ℝ} (ht : 3 ≤ t) : 0 ≤ J t := by
  unfold J
  apply intervalIntegral.integral_nonneg (by linarith : (2:ℝ) ≤ t-1)
  intro u hu
  rw [Set.mem_Icc] at hu
  have htu : (1:ℝ) ≤ t - u := by linarith [hu.2]
  have hlogu : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
  exact div_nonneg (gfun_nonneg htu) hlogu.le

lemma J_le {t : ℝ} (ht : 3 ≤ t) :
    J t ≤ (Real.log (t - 2))^2 / (2 * Real.log 2) := by
  have hab : (2:ℝ) ≤ t - 1 := by linarith
  have hcont1 : ContinuousOn (fun u : ℝ => gfun (t-u) / Real.log u) (Set.uIcc 2 (t-1)) := by
    rw [Set.uIcc_of_le hab]
    intro u hu
    rw [Set.mem_Icc] at hu
    have htu : (1:ℝ) ≤ t - u := by linarith [hu.2]
    have htu_ne : t - u ≠ 0 := by linarith
    have hu_ne : u ≠ 0 := by linarith [hu.1]
    have hlog_ne : Real.log u ≠ 0 := by
      have : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
      linarith
    have h1 : ContinuousAt (fun u : ℝ => gfun (t-u)) u :=
      (continuousAt_gfun htu_ne).comp (continuousAt_const.sub continuousAt_id)
    exact (h1.div (Real.continuousAt_log hu_ne) hlog_ne).continuousWithinAt
  have hcont2 : ContinuousOn (fun u : ℝ => gfun (t-u) / Real.log 2) (Set.uIcc 2 (t-1)) := by
    rw [Set.uIcc_of_le hab]
    intro u hu
    rw [Set.mem_Icc] at hu
    have htu : (1:ℝ) ≤ t - u := by linarith [hu.2]
    have htu_ne : t - u ≠ 0 := by linarith
    have h1 : ContinuousAt (fun u : ℝ => gfun (t-u)) u :=
      (continuousAt_gfun htu_ne).comp (continuousAt_const.sub continuousAt_id)
    exact (h1.div continuousAt_const (ne_of_gt log_two_pos)).continuousWithinAt
  have hint1 : IntervalIntegrable (fun u : ℝ => gfun (t-u) / Real.log u) volume 2 (t-1) :=
    hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable (fun u : ℝ => gfun (t-u) / Real.log 2) volume 2 (t-1) :=
    hcont2.intervalIntegrable
  have hle : ∀ u ∈ Set.Icc (2:ℝ) (t-1),
      gfun (t-u) / Real.log u ≤ gfun (t-u) / Real.log 2 := by
    intro u hu
    rw [Set.mem_Icc] at hu
    have htu : (1:ℝ) ≤ t - u := by linarith [hu.2]
    have hg : 0 ≤ gfun (t-u) := gfun_nonneg htu
    have hlogu_ge : Real.log 2 ≤ Real.log u :=
      Real.log_le_log (by norm_num : (0:ℝ) < 2) hu.1
    exact div_le_div_of_nonneg_left hg log_two_pos hlogu_ge
  have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 hle
  have hsecond : ∫ u in (2:ℝ)..(t-1), gfun (t-u) / Real.log 2
      = (1 / Real.log 2) * ∫ u in (2:ℝ)..(t-1), gfun (t-u) := by
    have hrew : (fun u : ℝ => gfun (t-u) / Real.log 2)
        = fun u : ℝ => (1 / Real.log 2) * gfun (t-u) := by
      funext u; rw [div_eq_mul_one_div]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
  have hsub : ∫ u in (2:ℝ)..(t-1), gfun (t-u) = ∫ v in (1:ℝ)..(t-2), gfun v := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := gfun) (a := (2:ℝ)) (b := t-1) (d := t)
    have h1 : t - (t-1) = (1:ℝ) := by ring
    rw [h1] at h
    exact h
  have hintg : ∫ v in (1:ℝ)..(t-2), gfun v = (Real.log (t-2))^2 / 2 :=
    integral_gfun_one (by linarith : (1:ℝ) ≤ t-2)
  calc J t ≤ ∫ u in (2:ℝ)..(t-1), gfun (t-u) / Real.log 2 := hmono
    _ = (1 / Real.log 2) * ∫ u in (2:ℝ)..(t-1), gfun (t-u) := hsecond
    _ = (1 / Real.log 2) * ∫ v in (1:ℝ)..(t-2), gfun v := by rw [hsub]
    _ = (1 / Real.log 2) * ((Real.log (t-2))^2 / 2) := by rw [hintg]
    _ = (Real.log (t-2))^2 / (2 * Real.log 2) := by
        have h2 := ne_of_gt log_two_pos
        field_simp [h2]

/-! ### Bounds for `InnerSum` -/

lemma innerSum_nonneg (q : ℕ) : 0 ≤ InnerSum q := by
  unfold InnerSum
  apply Finset.sum_nonneg
  intro p hp
  have hpq : p < q := (Nat.mem_primesBelow.mp hp).1
  have h1 : (1:ℝ) ≤ ((q - p : ℕ) : ℝ) := by
    have : 1 ≤ q - p := by omega
    exact_mod_cast this
  exact gfun_nonneg h1

lemma one_le_log_of_32_le {q : ℕ} (hq : 32 ≤ q) :
    (1:ℝ) ≤ Real.log (q:ℝ) := by
  have hle : (32:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hlog : Real.log 32 ≤ Real.log (q:ℝ) :=
    Real.log_le_log (by norm_num : (0:ℝ) < 32) hle
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.69:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have : (1:ℝ) < Real.log 32 := by rw [hlog32]; linarith
  linarith

lemma innerSum_le (q : ℕ) (hq : 32 ≤ q) :
    InnerSum q ≤ 2 * (Real.log (q:ℝ))^2 := by
  have hterm : ∀ p ∈ Nat.primesBelow q,
      gfun (((q - p : ℕ) : ℝ)) ≤ Real.log (q:ℝ) / ((q - p : ℕ) : ℝ) := by
    intro p hp
    have hpq : p < q := (Nat.mem_primesBelow.mp hp).1
    have hdpos : (0:ℝ) < ((q - p : ℕ) : ℝ) := by
      have : 0 < q - p := by omega
      exact_mod_cast this
    have hdle : ((q - p : ℕ) : ℝ) ≤ (q:ℝ) := by
      have : q - p ≤ q := Nat.sub_le q p
      exact_mod_cast this
    have hlog_le : Real.log ((q - p : ℕ) : ℝ) ≤ Real.log (q:ℝ) :=
      Real.log_le_log hdpos hdle
    unfold gfun
    exact div_le_div_of_nonneg_right hlog_le hdpos.le
  have hsum1 : InnerSum q ≤ Real.log (q:ℝ) *
      ∑ p ∈ Nat.primesBelow q, (1:ℝ) / ((q - p : ℕ) : ℝ) := by
    calc InnerSum q
        ≤ ∑ p ∈ Nat.primesBelow q, Real.log (q:ℝ) / ((q - p : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = Real.log (q:ℝ) * ∑ p ∈ Nat.primesBelow q, (1:ℝ) / ((q - p : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          rw [div_eq_mul_one_div]
  have hrec : ∑ p ∈ Nat.primesBelow q, (1:ℝ) / ((q - p : ℕ) : ℝ)
      ≤ (harmonic (q-1) : ℝ) := by
    have hinj : Set.InjOn (fun p : ℕ => q - p) ↑(Nat.primesBelow q) := by
      intro a ha b hb hab
      have haq : a < q := (Nat.mem_primesBelow.mp ha).1
      have hbq : b < q := (Nat.mem_primesBelow.mp hb).1
      dsimp at hab
      omega
    have himg : ∑ d ∈ (Nat.primesBelow q).image (fun p => q - p), (1:ℝ)/(d:ℝ)
        = ∑ p ∈ Nat.primesBelow q, (1:ℝ)/((q-p:ℕ):ℝ) := by
      rw [Finset.sum_image hinj]
    rw [← himg]
    have hsub : (Nat.primesBelow q).image (fun p => q - p) ⊆ Finset.Icc 1 (q-1) := by
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨p, hp, rfl⟩ := hd
      have hpq : p < q := (Nat.mem_primesBelow.mp hp).1
      have hpprime : p.Prime := (Nat.mem_primesBelow.mp hp).2
      have hp2 : 2 ≤ p := hpprime.two_le
      simp only [Finset.mem_Icc]
      omega
    have hharm : (∑ d ∈ Finset.Icc 1 (q-1), (1:ℝ)/(d:ℝ)) = (harmonic (q-1) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      apply Finset.sum_congr rfl
      intro d hd
      rw [one_div]
    calc ∑ d ∈ (Nat.primesBelow q).image (fun p => q - p), (1:ℝ)/(d:ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 (q-1), (1:ℝ)/(d:ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d hd1 hd2
          rw [Finset.mem_Icc] at hd1
          have hdpos : (0:ℝ) < d := by exact_mod_cast hd1.1
          positivity
      _ = (harmonic (q-1) : ℝ) := hharm
  have hq1pos : (0:ℝ) < ((q-1 : ℕ) : ℝ) := by
    have : 0 < q - 1 := by omega
    exact_mod_cast this
  have hq1le : ((q-1 : ℕ) : ℝ) ≤ (q:ℝ) := by
    have : q - 1 ≤ q := Nat.sub_le q 1
    exact_mod_cast this
  have hlogq1 : Real.log ((q-1 : ℕ) : ℝ) ≤ Real.log (q:ℝ) :=
    Real.log_le_log hq1pos hq1le
  have hharm_le : (harmonic (q-1) : ℝ) ≤ 1 + Real.log (q:ℝ) :=
    (harmonic_le_one_add_log (q-1)).trans (by linarith)
  have hsum2 : ∑ p ∈ Nat.primesBelow q, (1:ℝ) / ((q - p : ℕ) : ℝ)
      ≤ 1 + Real.log (q:ℝ) := hrec.trans hharm_le
  have hlogq_nonneg : 0 ≤ Real.log (q:ℝ) := by
    linarith [one_le_log_of_32_le hq]
  have hsum3 : InnerSum q ≤ Real.log (q:ℝ) * (1 + Real.log (q:ℝ)) := by
    calc InnerSum q
        ≤ Real.log (q:ℝ) * ∑ p ∈ Nat.primesBelow q, (1:ℝ) / ((q - p : ℕ) : ℝ) := hsum1
      _ ≤ Real.log (q:ℝ) * (1 + Real.log (q:ℝ)) :=
          mul_le_mul_of_nonneg_left hsum2 hlogq_nonneg
  have hlogq_ge1 : (1:ℝ) ≤ Real.log (q:ℝ) := one_le_log_of_32_le hq
  calc InnerSum q ≤ Real.log (q:ℝ) * (1 + Real.log (q:ℝ)) := hsum3
    _ ≤ Real.log (q:ℝ) * (2 * Real.log (q:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hlogq_nonneg
        linarith
    _ = 2 * (Real.log (q:ℝ))^2 := by ring

/-! ### Main theorem: the unconditional `O((log q)^2)` bound -/

theorem inner_replacement_log_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 32 ≤ q →
      |InnerSum q - J (q : ℝ)| ≤ C * (Real.log (q:ℝ))^2 := by
  refine ⟨2 + 1 / (2 * Real.log 2), ?_, ?_⟩
  · have h := log_two_pos
    positivity
  · intro q hq
    have hI := innerSum_le q hq
    have hq3 : (3:ℝ) ≤ (q:ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
    have hJnn : 0 ≤ J (q:ℝ) := J_nonneg hq3
    have hJ := J_le (t := (q:ℝ)) hq3
    have hlog_ge : Real.log ((q:ℝ) - 2) ≤ Real.log (q:ℝ) := by
      apply Real.log_le_log
      · have : (0:ℝ) < q - 2 := by
          have : (32:ℝ) ≤ q := by exact_mod_cast hq
          linarith
        linarith
      · linarith
    have hlog_nn : 0 ≤ Real.log ((q:ℝ) - 2) := by
      apply Real.log_nonneg
      have : (32:ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have hsq_le : (Real.log ((q:ℝ) - 2))^2 ≤ (Real.log (q:ℝ))^2 :=
      pow_le_pow_left₀ hlog_nn hlog_ge 2
    have hJsq : J (q:ℝ) ≤ (Real.log (q:ℝ))^2 / (2 * Real.log 2) := by
      calc J (q:ℝ) ≤ (Real.log ((q:ℝ) - 2))^2 / (2 * Real.log 2) := hJ
        _ ≤ (Real.log (q:ℝ))^2 / (2 * Real.log 2) := by
            apply div_le_div_of_nonneg_right hsq_le
            positivity
    have hInn := innerSum_nonneg q
    have htri : |InnerSum q - J (q:ℝ)| ≤ InnerSum q + J (q:ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have hlogq : 0 < Real.log (q:ℝ) := by
      linarith [one_le_log_of_32_le hq]
    calc |InnerSum q - J (q:ℝ)| ≤ InnerSum q + J (q:ℝ) := htri
      _ ≤ 2 * (Real.log (q:ℝ))^2 + (Real.log (q:ℝ))^2 / (2 * Real.log 2) :=
          add_le_add hI hJsq
      _ = (2 + 1 / (2 * Real.log 2)) * (Real.log (q:ℝ))^2 := by
          field_simp [ne_of_gt log_two_pos]

/-- Restatement in terms of the `d`-variable integral form of `J`. -/
theorem inner_replacement_log_sq_integral :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 32 ≤ q →
      |InnerSum q - ∫ d in (1:ℝ)..((q:ℝ) - 2), gfun d / Real.log ((q:ℝ) - d)|
        ≤ C * (Real.log (q:ℝ))^2 := by
  obtain ⟨C, hC0, hC⟩ := inner_replacement_log_sq
  refine ⟨C, hC0, ?_⟩
  intro q hq
  have hq3 : (3:ℝ) ≤ (q:ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
  rw [← J_eq_integral hq3]
  exact hC q hq

end

end Erdos950L6f
