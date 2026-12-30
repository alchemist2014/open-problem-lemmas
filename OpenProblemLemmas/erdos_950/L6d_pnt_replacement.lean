module

public import Mathlib

@[expose] public section

/-!
# L6 (Lemma 3 of the Erdos950 blueprint): the asymptotic `∑_{p<q<x} log(q-p)/(q-p) ~ x/2`

What is proved here (unconditionally):

* `I_bound`: for `x ≥ 33`,
  `|I x - x/2| ≤ 4000 + 200 * x / log x`, where
  `I x = ∫_3^{x-1} J t / log t dt` and `J t = ∫_2^{t-1} log(t-u)/((t-u) log u) du`.
  This is the double integral left after the two prime-to-integral replacements of
  Gorodetsky's Lemma 3 (MathOverflow 508499), and proving it makes rigorous the two
  "log-replacement" steps that the source only sketches (`log(t+p) ≈ log x` and
  `log(x-t) ≈ log x`).  In particular `I_tendsto : I x / x → 1/2`.
* `L6_asymptotic_of_PNTReplacement`: assuming `PNTReplacement`, namely
  `L6Sum x - I x = o(x)` (the `dπ → dt/log t` step, stated with the PNT and with the
  partial-summation "minor details" omitted in the source), we get
  `Tendsto (fun x : ℕ => L6Sum x / x) atTop (nhds (1/2))`.
* `L6_epsilon_form`: the same in the epsilon form
  `∀ eps > 0, ∀ᶠ x, |L6Sum x - x/2| ≤ eps * x`.

The missing step is the prime-to-integral replacement `PNTReplacement`
(equivalently the Abel-summation/PNT step replacing the two prime sums by integrals
with an `o(x)` error); it would be proved from `theta_asymptotic : θ ~ id` in
`L6pnt_theta.lean`.  It is not proved here and is taken as an explicit hypothesis.
-/

open Finset Real Filter MeasureTheory intervalIntegral
open scoped BigOperators Nat.Prime Topology

namespace Erdos950L6c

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

lemma abs_gfun_le_one {u : ℝ} (hu : 1 ≤ u) : |gfun u| ≤ 1 := by
  rw [abs_of_nonneg (gfun_nonneg hu)]
  exact gfun_le_one hu

lemma continuousAt_gfun {v : ℝ} (hv : v ≠ 0) : ContinuousAt gfun v := by
  unfold gfun
  exact (Real.continuousAt_log hv).div continuousAt_id hv

lemma gfun_continuousOn : ContinuousOn gfun (Set.Ici 1) := by
  intro v hv
  exact (continuousAt_gfun (by linarith [Set.mem_Ici.mp hv] : v ≠ 0)).continuousWithinAt

/-- The inner integral of the L6 asymptotic: `∫_2^{t-1} log(t-u)/((t-u) log u) du`. -/
def J (t : ℝ) : ℝ := ∫ u in (2:ℝ)..(t-1), gfun (t-u) / Real.log u

/-- The double integral obtained from `L6Sum` after the two prime-to-integral
replacements of Gorodetsky's Lemma 3 (the `dπ → dt/log t` steps). -/
def I (x : ℝ) : ℝ := ∫ t in (3:ℝ)..(x-1), J t / Real.log t

lemma J_sub {t : ℝ} (_ht : 3 ≤ t) :
    J t = ∫ v in (1:ℝ)..(t-2), gfun v / Real.log (t-v) := by
  have heq : J t = ∫ u in (2:ℝ)..(t-1), (fun v : ℝ => gfun v / Real.log (t-v)) (t-u) := by
    simp only [J]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    have : t - (t - u) = u := by ring
    rw [this]
  rw [heq, intervalIntegral.integral_comp_sub_left (f := fun v : ℝ => gfun v / Real.log (t-v)) (d := t)]
  have h1 : t - (t-1) = (1:ℝ) := by ring
  rw [h1]

/-! ### Elementary log bounds -/

lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx (by norm_num : (0:ℝ) < 1/2)
  have h2 : x ^ (1/2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  rw [h2] at h
  have h3 : Real.sqrt x / (1/2 : ℝ) = 2 * Real.sqrt x := by field_simp
  linarith

lemma log_two_gt_half : (1/2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num) (by norm_num : (1/2:ℝ) ≠ 1)
  have h1 : Real.log (1/2 : ℝ) = - Real.log 2 := by
    rw [show (1/2 : ℝ) = 1 / 2 by norm_num, Real.log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),
      Real.log_one]
    ring
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith

lemma log_two_pos : (0:ℝ) < Real.log 2 := by linarith [log_two_gt_half]

lemma log_sixteen : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
  norm_num

/-! ### The pure integral asymptotic -/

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

lemma intervalIntegrable_one_div_log {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun w : ℝ => 1 / Real.log w) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro w hw
  rw [Set.uIcc_of_le hab] at hw
  have hw2 : (2:ℝ) ≤ w := le_trans ha hw.1
  have hlog : Real.log w ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith)) hlog).continuousWithinAt

lemma integral_one_div_log_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ w in a..b, 1 / Real.log w ≤ (b - a) / Real.log a := by
  have hmono : ∀ w ∈ Set.Icc a b, 1 / Real.log w ≤ 1 / Real.log a := by
    intro w hw
    have h1 : (0:ℝ) < Real.log a := Real.log_pos (by linarith [hw.1, ha])
    have h2 : Real.log a ≤ Real.log w := Real.log_le_log (by linarith [hw.1]) hw.1
    exact one_div_le_one_div_of_le h1 h2
  calc ∫ w in a..b, 1 / Real.log w ≤ ∫ w in a..b, (1 / Real.log a) :=
        intervalIntegral.integral_mono_on hab (intervalIntegrable_one_div_log ha hab)
          intervalIntegrable_const hmono
    _ = (b - a) * (1 / Real.log a) := by simp
    _ = (b - a) / Real.log a := by ring

lemma integral_one_div_log_le_sqrt {Y : ℝ} (hY : 16 ≤ Y) :
    ∫ w in (2:ℝ)..Y, 1 / Real.log w ≤ 6 * Y / Real.log Y := by
  have hY2 : (2:ℝ) ≤ Y := by linarith
  have hsqrt2 : (2:ℝ) ≤ Real.sqrt Y := by
    rw [le_sqrt (by norm_num) (by linarith)]; nlinarith
  have hsqrt_le : Real.sqrt Y ≤ Y := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlog2pos : 0 < Real.log 2 := log_two_pos
  have hsplit : ∫ w in (2:ℝ)..Y, 1 / Real.log w
      = (∫ w in (2:ℝ)..Real.sqrt Y, 1 / Real.log w)
        + (∫ w in Real.sqrt Y..Y, 1 / Real.log w) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div_log (by norm_num : (2:ℝ) ≤ 2) hsqrt2)
      (intervalIntegrable_one_div_log hsqrt2 hsqrt_le)
  rw [hsplit]
  have hA : ∫ w in (2:ℝ)..Real.sqrt Y, 1 / Real.log w ≤ (Real.sqrt Y - 2) / Real.log 2 :=
    integral_one_div_log_le (by norm_num) hsqrt2
  have hB : ∫ w in Real.sqrt Y..Y, 1 / Real.log w ≤ (Y - Real.sqrt Y) / Real.log (Real.sqrt Y) :=
    integral_one_div_log_le hsqrt2 hsqrt_le
  have hlogsqrt : Real.log (Real.sqrt Y) = Real.log Y / 2 := Real.log_sqrt (by linarith)
  have hlogYle : Real.log Y ≤ 2 * Real.sqrt Y := log_le_two_sqrt (by linarith)
  have hsqrtsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (by linarith)
  have hsqrt_bound : Real.sqrt Y ≤ 2 * Y / Real.log Y := by
    rw [le_div_iff₀ hlogY]; nlinarith
  have hA1 : (Real.sqrt Y - 2) / Real.log 2 ≤ Real.sqrt Y / Real.log 2 := by
    gcongr; linarith
  have hA2 : Real.sqrt Y / Real.log 2 ≤ 2 * Real.sqrt Y := by
    rw [div_le_iff₀ hlog2pos]
    nlinarith [log_two_gt_half, Real.sqrt_nonneg Y, hsqrt2]
  have hA3 : 2 * Real.sqrt Y ≤ 4 * Y / Real.log Y := by
    rw [le_div_iff₀ hlogY]; nlinarith [hsqrt_bound, hlogY, hsqrtsq]
  have hA' : (Real.sqrt Y - 2) / Real.log 2 ≤ 4 * Y / Real.log Y := le_trans hA1 (le_trans hA2 hA3)
  have hB' : (Y - Real.sqrt Y) / Real.log (Real.sqrt Y) ≤ 2 * Y / Real.log Y := by
    rw [hlogsqrt]
    have heq : (Y - Real.sqrt Y) / (Real.log Y / 2) = 2 * (Y - Real.sqrt Y) / Real.log Y := by
      field_simp
    rw [heq]
    have hnum : 2 * (Y - Real.sqrt Y) ≤ 2 * Y := by linarith
    exact div_le_div_of_nonneg_right hnum hlogY.le
  have hA'' : ∫ w in (2:ℝ)..Real.sqrt Y, 1 / Real.log w ≤ 4 * Y / Real.log Y := le_trans hA hA'
  have hB'' : ∫ w in Real.sqrt Y..Y, 1 / Real.log w ≤ 2 * Y / Real.log Y := le_trans hB hB'
  calc (∫ w in (2:ℝ)..Real.sqrt Y, 1 / Real.log w)
        + (∫ w in Real.sqrt Y..Y, 1 / Real.log w)
      ≤ 4 * Y / Real.log Y + 2 * Y / Real.log Y := add_le_add hA'' hB''
    _ = 6 * Y / Real.log Y := by ring


/-! ### Bounds on `J` -/

lemma intervalIntegrable_Jsub {t a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ t - 2) (hab : a ≤ b) :
    IntervalIntegrable (fun v : ℝ => gfun v / Real.log (t-v)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro v hv
  rw [Set.uIcc_of_le hab] at hv
  have hv1 : 1 ≤ v := le_trans ha hv.1
  have hvb : v ≤ t - 2 := le_trans hv.2 hb
  have hvne : v ≠ 0 := by linarith
  have htv : (2:ℝ) ≤ t - v := by linarith
  have htvne : t - v ≠ 0 := by linarith
  have hlog : Real.log (t - v) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have hc1 : ContinuousAt (fun v : ℝ => gfun v) v := continuousAt_gfun hvne
  have hc2 : ContinuousAt (fun v : ℝ => Real.log (t - v)) v := by
    have hcomp : ContinuousAt (fun v : ℝ => t - v) v := continuousAt_const.sub continuousAt_id
    exact (Real.continuousAt_log htvne).comp hcomp
  exact (hc1.div hc2 hlog).continuousWithinAt

lemma intervalIntegrable_Jsub_abs {t a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ t - 2) (hab : a ≤ b) :
    IntervalIntegrable (fun v : ℝ => |gfun v / Real.log (t-v)|) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro v hv
  rw [Set.uIcc_of_le hab] at hv
  have hv1 : 1 ≤ v := le_trans ha hv.1
  have hvb : v ≤ t - 2 := le_trans hv.2 hb
  have hvne : v ≠ 0 := by linarith
  have htv : (2:ℝ) ≤ t - v := by linarith
  have htvne : t - v ≠ 0 := by linarith
  have hlog : Real.log (t - v) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have hc1 : ContinuousAt (fun v : ℝ => gfun v) v := continuousAt_gfun hvne
  have hc2 : ContinuousAt (fun v : ℝ => Real.log (t - v)) v := by
    have hcomp : ContinuousAt (fun v : ℝ => t - v) v := continuousAt_const.sub continuousAt_id
    exact (Real.continuousAt_log htvne).comp hcomp
  exact ((hc1.div hc2 hlog).abs).continuousWithinAt

lemma integral_Jsub_first {t : ℝ} (ht : 32 ≤ t) :
    |(∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v)) - (1/2) * Real.log t| ≤ 3 := by
  have ht3 : (3:ℝ) ≤ t := by linarith
  have h1le : (1:ℝ) ≤ t/2 := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogt_ge : 4 * Real.log 2 ≤ Real.log t := by
    rw [← log_sixteen]; exact Real.log_le_log (by norm_num) (by linarith)
  have hlog2pos := log_two_pos
  have hlog2le := log_two_le_one
  have hintA : IntervalIntegrable (fun v : ℝ => gfun v / Real.log (t-v)) volume 1 (t/2) :=
    intervalIntegrable_Jsub (by norm_num) (by linarith) h1le
  have hintB : IntervalIntegrable (fun v : ℝ => gfun v / Real.log t) volume 1 (t/2) := by
    apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [Set.uIcc_of_le h1le] at hv
    have hvne : v ≠ 0 := by linarith [hv.1]
    exact ((continuousAt_gfun hvne).div continuousAt_const (ne_of_gt hlogt_pos)).continuousWithinAt
  have hdiffeq : (∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v)) - ∫ v in (1:ℝ)..(t/2), gfun v / Real.log t
      = ∫ v in (1:ℝ)..(t/2), gfun v * (1/Real.log (t-v) - 1/Real.log t) := by
    rw [← intervalIntegral.integral_sub hintA hintB]
    apply intervalIntegral.integral_congr
    intro v _
    field_simp
  have hpt : ∀ v ∈ Set.Icc (1:ℝ) (t/2),
      |gfun v * (1/Real.log (t-v) - 1/Real.log t)| ≤ gfun v * (2 / (Real.log t)^2) := by
    intro v hv
    have hv1 : 1 ≤ v := hv.1
    have hv2 : v ≤ t/2 := hv.2
    have htv_ge : t/2 ≤ t - v := by linarith
    have htv_pos : 0 < t - v := by linarith
    have hlogtv_pos : 0 < Real.log (t-v) := Real.log_pos (by linarith)
    have hlogtv_ge : (3/4) * Real.log t ≤ Real.log (t-v) := by
      have h : Real.log (t/2) ≤ Real.log (t-v) := Real.log_le_log (by linarith) htv_ge
      have h2 : Real.log (t/2) = Real.log t - Real.log 2 := by
        rw [Real.log_div (by linarith) (by norm_num)]
      have h3 : Real.log 2 ≤ (1/4) * Real.log t := by nlinarith [hlogt_ge, hlog2pos]
      linarith
    have hlogdiff : |Real.log t - Real.log (t - v)| ≤ Real.log 2 := by
      have h : Real.log t - Real.log (t-v) = Real.log (t/(t-v)) := by
        rw [Real.log_div (by linarith) htv_pos.ne']
      rw [h]
      have hratio : t / (t - v) ≤ 2 := by
        rw [div_le_iff₀ htv_pos]; linarith
      have hge : 1 ≤ t/(t-v) := (one_le_div htv_pos).mpr (by linarith)
      rw [abs_of_nonneg (Real.log_nonneg hge)]
      exact Real.log_le_log (by positivity) hratio
    have habs : |1/Real.log (t-v) - 1/Real.log t| ≤ 2 / (Real.log t)^2 := by
      have heq : 1/Real.log (t-v) - 1/Real.log t
          = (Real.log t - Real.log (t-v))/(Real.log (t-v) * Real.log t) := by
        field_simp
      rw [heq, abs_div, abs_of_pos (mul_pos hlogtv_pos hlogt_pos)]
      have hnum := hlogdiff
      have hden : (3/4) * Real.log t * Real.log t ≤ Real.log (t-v) * Real.log t := by
        nlinarith [hlogtv_ge, hlogt_pos]
      calc |Real.log t - Real.log (t-v)| / (Real.log (t-v) * Real.log t)
          ≤ Real.log 2 / ((3/4) * Real.log t * Real.log t) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ ≤ 2 / (Real.log t)^2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hlogt_pos, hlog2le]
    calc |gfun v * (1/Real.log (t-v) - 1/Real.log t)|
        = |gfun v| * |1/Real.log (t-v) - 1/Real.log t| := abs_mul _ _
      _ ≤ gfun v * (2 / (Real.log t)^2) := by
          rw [abs_of_nonneg (gfun_nonneg hv1)]
          exact mul_le_mul_of_nonneg_left habs (gfun_nonneg hv1)
  have hdiff_bound : |∫ v in (1:ℝ)..(t/2), gfun v * (1/Real.log (t-v) - 1/Real.log t)| ≤ 1 := by
    have hint_abs : IntervalIntegrable (fun v : ℝ => |gfun v * (1/Real.log (t-v) - 1/Real.log t)|)
        volume 1 (t/2) := by
      apply ContinuousOn.intervalIntegrable
      intro v hv
      rw [Set.uIcc_of_le h1le] at hv
      have hv1 : 1 ≤ v := hv.1
      have hvb : v ≤ t/2 := hv.2
      have hvne : v ≠ 0 := by linarith
      have htvne : t - v ≠ 0 := by linarith
      have hlog : Real.log (t - v) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
      have hc1 : ContinuousAt (fun v : ℝ => gfun v) v := continuousAt_gfun hvne
      have hc2 : ContinuousAt (fun v : ℝ => Real.log (t - v)) v := by
        have hcomp : ContinuousAt (fun v : ℝ => t - v) v := continuousAt_const.sub continuousAt_id
        exact (Real.continuousAt_log htvne).comp hcomp
      exact (((hc1.mul ((continuousAt_const.div hc2 hlog).sub
        (continuousAt_const.div continuousAt_const (ne_of_gt hlogt_pos))))).abs).continuousWithinAt
    have hint_rhs : IntervalIntegrable (fun v : ℝ => gfun v * (2 / (Real.log t)^2))
        volume 1 (t/2) := by
      apply ContinuousOn.intervalIntegrable
      intro v hv
      rw [Set.uIcc_of_le h1le] at hv
      have hvne : v ≠ 0 := by linarith [hv.1]
      exact ((continuousAt_gfun hvne).mul continuousAt_const).continuousWithinAt
    calc |∫ v in (1:ℝ)..(t/2), gfun v * (1/Real.log (t-v) - 1/Real.log t)|
        ≤ ∫ v in (1:ℝ)..(t/2), |gfun v * (1/Real.log (t-v) - 1/Real.log t)| :=
          intervalIntegral.abs_integral_le_integral_abs h1le
      _ ≤ ∫ v in (1:ℝ)..(t/2), gfun v * (2 / (Real.log t)^2) :=
          intervalIntegral.integral_mono_on h1le hint_abs hint_rhs hpt
      _ = (2 / (Real.log t)^2) * ∫ v in (1:ℝ)..(t/2), gfun v := by
          rw [intervalIntegral.integral_mul_const]
          ring
      _ = (2 / (Real.log t)^2) * ((Real.log (t/2))^2 / 2) := by
          rw [integral_gfun_one h1le]
      _ ≤ 1 := by
          have hlt : Real.log (t/2) ≤ Real.log t := Real.log_le_log (by linarith) (by linarith)
          have hpos : 0 ≤ Real.log (t/2) := Real.log_nonneg (by linarith)
          have hsq : (Real.log (t/2))^2 ≤ (Real.log t)^2 := by nlinarith [hpos, hlogt_pos, hlt]
          have heq : (2 / (Real.log t)^2) * ((Real.log (t/2))^2 / 2)
              = (Real.log (t/2))^2 / (Real.log t)^2 := by field_simp
          rw [heq, div_le_one (by positivity)]
          exact hsq
  have hBeq : ∫ v in (1:ℝ)..(t/2), gfun v / Real.log t
      = (Real.log (t/2))^2 / (2 * Real.log t) := by
    rw [intervalIntegral.integral_div, integral_gfun_one h1le]
    field_simp
  have hBbound : |(∫ v in (1:ℝ)..(t/2), gfun v / Real.log t) - (1/2) * Real.log t| ≤ 2 := by
    rw [hBeq]
    have hloghalf : Real.log (t/2) = Real.log t - Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num)]
    have hval : (Real.log (t/2))^2 / (2 * Real.log t) - (1/2) * Real.log t
        = - Real.log 2 + (Real.log 2)^2 / (2 * Real.log t) := by
      rw [hloghalf]
      field_simp
      ring
    rw [hval]
    have h1 : |(Real.log 2)^2 / (2 * Real.log t)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith [hlog2le, hlog2pos, hlogt_pos, hlogt_ge]
    calc |- Real.log 2 + (Real.log 2)^2 / (2 * Real.log t)|
        ≤ |- Real.log 2| + |(Real.log 2)^2 / (2 * Real.log t)| := abs_add_le _ _
      _ = Real.log 2 + |(Real.log 2)^2 / (2 * Real.log t)| := by
          rw [abs_neg, abs_of_pos hlog2pos]
      _ ≤ 2 := by linarith [hlog2le]
  have h1 : |(∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v)) - (1/2) * Real.log t|
      ≤ |(∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v))
          - ∫ v in (1:ℝ)..(t/2), gfun v / Real.log t|
        + |(∫ v in (1:ℝ)..(t/2), gfun v / Real.log t) - (1/2) * Real.log t| := by
    have := abs_add_le ((∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v))
        - ∫ v in (1:ℝ)..(t/2), gfun v / Real.log t)
      ((∫ v in (1:ℝ)..(t/2), gfun v / Real.log t) - (1/2) * Real.log t)
    have heq : ((∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v))
        - ∫ v in (1:ℝ)..(t/2), gfun v / Real.log t)
      + ((∫ v in (1:ℝ)..(t/2), gfun v / Real.log t) - (1/2) * Real.log t)
      = (∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v)) - (1/2) * Real.log t := by ring
    rwa [heq] at this
  have h2 : |(∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v))
      - ∫ v in (1:ℝ)..(t/2), gfun v / Real.log t| ≤ 1 := by
    rw [hdiffeq]
    exact hdiff_bound
  linarith

lemma integral_Jsub_second {t : ℝ} (ht : 32 ≤ t) :
    |∫ v in (t/2)..(t-2), gfun v / Real.log (t-v)| ≤ 12 := by
  have h2le : t/2 ≤ t - 2 := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogt_ge : 4 * Real.log 2 ≤ Real.log t := by
    rw [← log_sixteen]; exact Real.log_le_log (by norm_num) (by linarith)
  have hlog2pos := log_two_pos
  have hintA : IntervalIntegrable (fun v : ℝ => gfun v / Real.log (t-v)) volume (t/2) (t-2) :=
    intervalIntegrable_Jsub (by linarith) (by linarith) h2le
  have hnonneg : ∀ v ∈ Set.Icc (t/2) (t-2), 0 ≤ gfun v / Real.log (t-v) := by
    intro v hv
    have hv1 : 1 ≤ v := by linarith [hv.1]
    exact div_nonneg (gfun_nonneg hv1) (Real.log_pos (by linarith [hv.2])).le
  have hpt : ∀ v ∈ Set.Icc (t/2) (t-2),
      gfun v / Real.log (t-v) ≤ (2 * Real.log t / t) / Real.log (t-v) := by
    intro v hv
    have hv1 : 1 ≤ v := by linarith [hv.1]
    have hv2 : v ≤ t - 2 := hv.2
    have hlogtv_pos : 0 < Real.log (t-v) := Real.log_pos (by linarith)
    apply div_le_div_of_nonneg_right _ hlogtv_pos.le
    have hlogv : Real.log v ≤ Real.log t := Real.log_le_log (by linarith) (by linarith)
    rw [gfun, div_le_iff₀ (by linarith)]
    have h3 : Real.log t ≤ (2 * Real.log t / t) * v := by
      have hle : t/2 ≤ v := hv.1
      have hc : (0:ℝ) ≤ 2 * Real.log t / t := by positivity
      have hmul := mul_le_mul_of_nonneg_left hle hc
      have heq : (2 * Real.log t / t) * (t/2) = Real.log t := by field_simp
      linarith
    linarith
  have hintB : IntervalIntegrable (fun v : ℝ => (2 * Real.log t / t) / Real.log (t-v))
      volume (t/2) (t-2) := by
    apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [Set.uIcc_of_le h2le] at hv
    have htvne : t - v ≠ 0 := by linarith [hv.2]
    have hlog : Real.log (t-v) ≠ 0 := ne_of_gt (Real.log_pos (by linarith [hv.2]))
    have hc2 : ContinuousAt (fun v : ℝ => Real.log (t - v)) v := by
      have hcomp : ContinuousAt (fun v : ℝ => t - v) v := continuousAt_const.sub continuousAt_id
      exact (Real.continuousAt_log htvne).comp hcomp
    exact ((continuousAt_const.div hc2 hlog)).continuousWithinAt
  have hmono : ∫ v in (t/2)..(t-2), gfun v / Real.log (t-v)
      ≤ ∫ v in (t/2)..(t-2), (2 * Real.log t / t) / Real.log (t-v) :=
    intervalIntegral.integral_mono_on h2le hintA hintB hpt
  have hnonneg_int : 0 ≤ ∫ v in (t/2)..(t-2), gfun v / Real.log (t-v) :=
    intervalIntegral.integral_nonneg h2le hnonneg
  have hval : ∫ v in (t/2)..(t-2), (2 * Real.log t / t) / Real.log (t-v)
      = (2 * Real.log t / t) * ∫ v in (t/2)..(t-2), 1 / Real.log (t-v) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v _
    ring
  have hsub : ∫ v in (t/2)..(t-2), 1 / Real.log (t-v)
      = ∫ w in (2:ℝ)..(t/2), 1 / Real.log w := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun w : ℝ => 1 / Real.log w) (d := t) (a := t/2) (b := t-2)
    have e1 : t - (t-2) = (2:ℝ) := by ring
    have e2 : t - t/2 = t/2 := by ring
    rw [e1, e2] at h
    exact h
  have hloghalf : Real.log (t/2) = Real.log t - Real.log 2 := by
    rw [Real.log_div (by linarith) (by norm_num)]
  have hloghalf_ge : (3/4) * Real.log t ≤ Real.log (t/2) := by
    have h3 : Real.log 2 ≤ (1/4) * Real.log t := by nlinarith [hlogt_ge, hlog2pos]
    linarith
  have hbound : ∫ w in (2:ℝ)..(t/2), 1 / Real.log w ≤ 6 * (t/2) / Real.log (t/2) :=
    integral_one_div_log_le_sqrt (by linarith)
  have hposhalf : 0 < Real.log (t/2) := by linarith [hloghalf_ge, hlogt_pos]
  have hfinal : (2 * Real.log t / t) * (6 * (t/2) / Real.log (t/2)) ≤ 12 := by
    have heq : (2 * Real.log t / t) * (6 * (t/2) / Real.log (t/2))
        = 6 * Real.log t / Real.log (t/2) := by field_simp
    rw [heq, div_le_iff₀ hposhalf]
    nlinarith [hloghalf_ge, hlogt_pos]
  have hle2 : ∫ v in (t/2)..(t-2), gfun v / Real.log (t-v) ≤ 12 := by
    calc ∫ v in (t/2)..(t-2), gfun v / Real.log (t-v)
        ≤ ∫ v in (t/2)..(t-2), (2 * Real.log t / t) / Real.log (t-v) := hmono
      _ = (2 * Real.log t / t) * ∫ v in (t/2)..(t-2), 1 / Real.log (t-v) := hval
      _ = (2 * Real.log t / t) * ∫ w in (2:ℝ)..(t/2), 1 / Real.log w := by rw [hsub]
      _ ≤ (2 * Real.log t / t) * (6 * (t/2) / Real.log (t/2)) := by
          apply mul_le_mul_of_nonneg_left hbound; positivity
      _ ≤ 12 := hfinal
  rw [abs_of_nonneg hnonneg_int]
  exact hle2

lemma J_bound {t : ℝ} (ht : 32 ≤ t) : |J t - (1/2) * Real.log t| ≤ 16 := by
  have ht3 : (3:ℝ) ≤ t := by linarith
  rw [J_sub ht3]
  have h1le : (1:ℝ) ≤ t/2 := by linarith
  have h2le : t/2 ≤ t - 2 := by linarith
  have hsplit : ∫ v in (1:ℝ)..(t-2), gfun v / Real.log (t-v)
      = (∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v))
        + (∫ v in (t/2)..(t-2), gfun v / Real.log (t-v)) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_Jsub (by norm_num) h2le h1le)
      (intervalIntegrable_Jsub (by linarith) (by linarith) h2le)
  rw [hsplit]
  have h1 := integral_Jsub_first ht
  have h2 := integral_Jsub_second ht
  have := abs_add_le ((∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v)) - (1/2) * Real.log t)
    (∫ v in (t/2)..(t-2), gfun v / Real.log (t-v))
  have heq : ((∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v)) - (1/2) * Real.log t)
      + (∫ v in (t/2)..(t-2), gfun v / Real.log (t-v))
      = ((∫ v in (1:ℝ)..(t/2), gfun v / Real.log (t-v))
        + (∫ v in (t/2)..(t-2), gfun v / Real.log (t-v))) - (1/2) * Real.log t := by ring
  rw [heq] at this
  linarith

lemma J_small {t : ℝ} (ht1 : 3 ≤ t) (ht2 : t ≤ 32) : |J t| ≤ 60 := by
  rw [J_sub ht1]
  have h1le : (1:ℝ) ≤ t - 2 := by linarith
  have hpt : ∀ v ∈ Set.Icc (1:ℝ) (t-2), |gfun v / Real.log (t-v)| ≤ 1 / Real.log 2 := by
    intro v hv
    have hv1 : 1 ≤ v := hv.1
    have hv2 : v ≤ t - 2 := hv.2
    have htv : (2:ℝ) ≤ t - v := by linarith
    have hlogtv : Real.log 2 ≤ Real.log (t-v) := Real.log_le_log (by norm_num) htv
    have hpos : 0 < Real.log (t-v) := Real.log_pos (by linarith)
    have hlog2pos := log_two_pos
    rw [abs_div, abs_of_pos hpos, abs_of_nonneg (gfun_nonneg hv1)]
    calc gfun v / Real.log (t-v) ≤ 1 / Real.log (t-v) :=
          div_le_div_of_nonneg_right (gfun_le_one hv1) hpos.le
      _ ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hlog2pos hlogtv
  have hintA : IntervalIntegrable (fun v : ℝ => |gfun v / Real.log (t-v)|) volume 1 (t-2) :=
    intervalIntegrable_Jsub_abs (by norm_num) (by linarith) h1le
  calc |∫ v in (1:ℝ)..(t-2), gfun v / Real.log (t-v)|
      ≤ ∫ v in (1:ℝ)..(t-2), |gfun v / Real.log (t-v)| :=
        intervalIntegral.abs_integral_le_integral_abs h1le
    _ ≤ ∫ v in (1:ℝ)..(t-2), (1 / Real.log 2) :=
        intervalIntegral.integral_mono_on h1le hintA intervalIntegrable_const hpt
    _ = (t - 2 - 1) * (1 / Real.log 2) := by simp
    _ ≤ 60 := by
        have hlog2pos := log_two_pos
        have h1 : (t - 2 - 1) * (1 / Real.log 2) = (t-3)/Real.log 2 := by ring
        rw [h1]
        rw [div_le_iff₀ hlog2pos]
        nlinarith [log_two_gt_half]

/-! ### Continuity of `J` and the asymptotic of the double integral -/

/-- A globally continuous extension of the integrand of `J`. -/
def F (t u : ℝ) : ℝ := gfun (max (t-u) 1) / Real.log (max u 2)

lemma continuous_F : Continuous (Function.uncurry F) := by
  change Continuous (fun p : ℝ × ℝ => gfun (max (p.1 - p.2) 1) / Real.log (max p.2 2))
  have hnum : Continuous (fun p : ℝ × ℝ => gfun (max (p.1 - p.2) 1)) := by
    have hmax : Continuous (fun p : ℝ × ℝ => max (p.1 - p.2) 1) := by fun_prop
    exact gfun_continuousOn.comp_continuous hmax (fun p => by simp)
  have hden : Continuous (fun p : ℝ × ℝ => Real.log (max p.2 2)) := by
    have hmax : Continuous (fun p : ℝ × ℝ => max p.2 2) := by fun_prop
    exact Real.continuousOn_log.comp_continuous hmax (fun p => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have := le_max_right p.2 2
      linarith)
  have hne : ∀ p : ℝ × ℝ, Real.log (max p.2 2) ≠ 0 := by
    intro p
    have := le_max_right p.2 2
    exact ne_of_gt (Real.log_pos (by linarith))
  exact hnum.div hden hne

lemma J_eq_F {t : ℝ} (ht : 3 ≤ t) : J t = ∫ u in (2:ℝ)..(t-1), F t u := by
  simp only [J, F]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by linarith : (2:ℝ) ≤ t - 1)] at hu
  have hu2 : 2 ≤ u := hu.1
  have hut : u ≤ t - 1 := hu.2
  have h1 : max (t - u) 1 = t - u := max_eq_left (by linarith)
  have h2 : max u 2 = u := max_eq_left hu2
  simp only [h1, h2]

lemma continuous_J_tilde : Continuous (fun t : ℝ => ∫ u in (2:ℝ)..(t-1), F t u) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := F) (μ := volume) (a₀ := 2) continuous_F (s := fun t : ℝ => t - 1)
    (continuous_id.sub continuous_const)

lemma continuousOn_J : ContinuousOn J (Set.Ici 3) := by
  have h : ContinuousOn (fun t : ℝ => ∫ u in (2:ℝ)..(t-1), F t u) (Set.Ici 3) :=
    continuous_J_tilde.continuousOn.mono (fun x _ => Set.mem_univ x)
  refine h.congr ?_
  intro t ht
  exact J_eq_F (by simpa using ht)

lemma intervalIntegrable_J_div_log {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => J t / Real.log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have ht' : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
  have ht3 : 3 ≤ t := le_trans ha ht'.1
  have hsub : Set.uIcc a b ⊆ Set.Ici 3 := by
    rw [Set.uIcc_of_le hab]; intro x hx; exact le_trans ha hx.1
  have hJ : ContinuousWithinAt J (Set.uIcc a b) t := (continuousOn_J.mono hsub) t ht
  have hlog : ContinuousWithinAt (fun t : ℝ => Real.log t) (Set.uIcc a b) t :=
    (Real.continuousAt_log (by linarith : t ≠ 0)).continuousWithinAt
  exact hJ.div hlog (ne_of_gt (Real.log_pos (by linarith)))

lemma intervalIntegrable_Jsub_log {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (J t - (1/2) * Real.log t) / Real.log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have ht' : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
  have ht3 : 3 ≤ t := le_trans ha ht'.1
  have hsub : Set.uIcc a b ⊆ Set.Ici 3 := by
    rw [Set.uIcc_of_le hab]; intro x hx; exact le_trans ha hx.1
  have hJ : ContinuousWithinAt J (Set.uIcc a b) t := (continuousOn_J.mono hsub) t ht
  have hlog : ContinuousWithinAt (fun t : ℝ => Real.log t) (Set.uIcc a b) t :=
    (Real.continuousAt_log (by linarith : t ≠ 0)).continuousWithinAt
  have hnum : ContinuousWithinAt (fun t : ℝ => J t - (1/2) * Real.log t) (Set.uIcc a b) t :=
    hJ.sub (hlog.const_mul (1/2))
  exact hnum.div hlog (ne_of_gt (Real.log_pos (by linarith)))

lemma intervalIntegrable_Jsub_log_abs {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => |(J t - (1/2) * Real.log t) / Real.log t|) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have ht' : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at ht
  have ht3 : 3 ≤ t := le_trans ha ht'.1
  have hsub : Set.uIcc a b ⊆ Set.Ici 3 := by
    rw [Set.uIcc_of_le hab]; intro x hx; exact le_trans ha hx.1
  have hJ : ContinuousWithinAt J (Set.uIcc a b) t := (continuousOn_J.mono hsub) t ht
  have hlog : ContinuousWithinAt (fun t : ℝ => Real.log t) (Set.uIcc a b) t :=
    (Real.continuousAt_log (by linarith : t ≠ 0)).continuousWithinAt
  have hnum : ContinuousWithinAt (fun t : ℝ => J t - (1/2) * Real.log t) (Set.uIcc a b) t :=
    hJ.sub (hlog.const_mul (1/2))
  exact (hnum.div hlog (ne_of_gt (Real.log_pos (by linarith)))).abs

lemma log_three_gt_half : (1/2 : ℝ) < Real.log 3 := by
  have h : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith [log_two_gt_half]

lemma I_bound {x : ℝ} (hx : 33 ≤ x) : |I x - x / 2| ≤ 4000 + 200 * x / Real.log x := by
  have hx1 : (32:ℝ) ≤ x - 1 := by linarith
  have hx3 : (3:ℝ) ≤ x - 1 := by linarith
  have hI : I x = (∫ t in (3:ℝ)..(x-1), (J t - (1/2) * Real.log t) / Real.log t) + (x-4)/2 := by
    unfold I
    have hc : ∀ t ∈ Set.uIcc (3:ℝ) (x-1),
        J t / Real.log t = (1/2) + (J t - (1/2) * Real.log t) / Real.log t := by
      intro t ht
      rw [Set.uIcc_of_le hx3] at ht
      have hlog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      field_simp
      ring
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    · exact intervalIntegrable_const
    · exact intervalIntegrable_Jsub_log (by norm_num) hx3
  rw [hI]
  have hsplit : ∫ t in (3:ℝ)..(x-1), (J t - (1/2) * Real.log t) / Real.log t
      = (∫ t in (3:ℝ)..32, (J t - (1/2) * Real.log t) / Real.log t)
        + (∫ t in (32:ℝ)..(x-1), (J t - (1/2) * Real.log t) / Real.log t) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_Jsub_log (by norm_num) (by norm_num))
      (intervalIntegrable_Jsub_log (by norm_num) hx1)
  have hsmall : |∫ t in (3:ℝ)..32, (J t - (1/2) * Real.log t) / Real.log t| ≤ 3800 := by
    have hpt : ∀ t ∈ Set.Icc (3:ℝ) 32,
        |(J t - (1/2) * Real.log t) / Real.log t| ≤ 130 := by
      intro t ht
      have ht1 : 3 ≤ t := ht.1
      have ht2 : t ≤ 32 := ht.2
      have hlogt : (1/2 : ℝ) ≤ Real.log t := le_trans (le_of_lt log_three_gt_half)
        (Real.log_le_log (by norm_num) ht1)
      have hlogpos : 0 < Real.log t := by linarith
      have hJ : |J t| ≤ 60 := J_small ht1 ht2
      have hlog32 : Real.log t ≤ 5 := by
        have h1 : Real.log t ≤ Real.log 32 := Real.log_le_log (by linarith) ht2
        have h32 : Real.log 32 = 5 * Real.log 2 := by
          rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]; norm_num
        rw [h32] at h1
        linarith [log_two_le_one]
      rw [abs_div, abs_of_pos hlogpos]
      have habs2 : |(1/2) * Real.log t| = (1/2) * Real.log t :=
        abs_of_nonneg (by linarith [hlogpos])
      calc |J t - (1/2) * Real.log t| / Real.log t
          ≤ (|J t| + |(1/2) * Real.log t|) / Real.log t := by
            apply div_le_div_of_nonneg_right _ hlogpos.le
            exact (abs_sub _ _)
        _ ≤ (60 + 5/2) / (1/2) := by
            apply div_le_div₀ (by positivity) _ (by norm_num) hlogt
            rw [habs2]; linarith
        _ = 125 := by norm_num
        _ ≤ 130 := by norm_num
    calc |∫ t in (3:ℝ)..32, (J t - (1/2) * Real.log t) / Real.log t|
        ≤ ∫ t in (3:ℝ)..32, |(J t - (1/2) * Real.log t) / Real.log t| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (3:ℝ)..32, (130:ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (intervalIntegrable_Jsub_log_abs (by norm_num) (by norm_num))
            intervalIntegrable_const hpt
      _ = 29 * 130 := by
          rw [intervalIntegral.integral_const]; norm_num
      _ ≤ 3800 := by norm_num
  have hbig : |∫ t in (32:ℝ)..(x-1), (J t - (1/2) * Real.log t) / Real.log t|
      ≤ 200 * x / Real.log x := by
    have hpt : ∀ t ∈ Set.Icc (32:ℝ) (x-1),
        |(J t - (1/2) * Real.log t) / Real.log t| ≤ 16 / Real.log t := by
      intro t ht
      have ht32 : 32 ≤ t := ht.1
      have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
      rw [abs_div, abs_of_pos hlogpos]
      exact div_le_div_of_nonneg_right (J_bound ht32) hlogpos.le
    have hint_abs : IntervalIntegrable
        (fun t : ℝ => |(J t - (1/2) * Real.log t) / Real.log t|) volume 32 (x-1) :=
      intervalIntegrable_Jsub_log_abs (by norm_num) hx1
    have hint_rhs : IntervalIntegrable (fun t : ℝ => 16 / Real.log t) volume 32 (x-1) := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have ht' : t ∈ Set.Icc (32:ℝ) (x-1) := by rwa [Set.uIcc_of_le hx1] at ht
      have hlog : ContinuousWithinAt (fun t : ℝ => Real.log t) (Set.uIcc (32:ℝ) (x-1)) t :=
        (Real.continuousAt_log (by linarith [ht'.1] : t ≠ 0)).continuousWithinAt
      exact (continuousWithinAt_const.div hlog (ne_of_gt (Real.log_pos (by linarith [ht'.1]))))
    calc |∫ t in (32:ℝ)..(x-1), (J t - (1/2) * Real.log t) / Real.log t|
        ≤ ∫ t in (32:ℝ)..(x-1), |(J t - (1/2) * Real.log t) / Real.log t| :=
          intervalIntegral.abs_integral_le_integral_abs hx1
      _ ≤ ∫ t in (32:ℝ)..(x-1), 16 / Real.log t :=
          intervalIntegral.integral_mono_on hx1 hint_abs hint_rhs hpt
      _ = 16 * ∫ t in (32:ℝ)..(x-1), 1 / Real.log t := by
          have heq : (fun t : ℝ => 16 / Real.log t) = (fun t : ℝ => 16 * (1 / Real.log t)) := by
            ext t; ring
          rw [heq, intervalIntegral.integral_const_mul]
      _ ≤ 16 * (6 * (x-1) / Real.log (x-1)) := by
          have hsplit2 : ∫ t in (2:ℝ)..(x-1), 1 / Real.log t
              = (∫ t in (2:ℝ)..32, 1 / Real.log t) + (∫ t in (32:ℝ)..(x-1), 1 / Real.log t) := by
            symm
            exact intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_one_div_log (by norm_num) (by norm_num))
              (intervalIntegrable_one_div_log (by norm_num) hx1)
          have hnonneg : 0 ≤ ∫ t in (2:ℝ)..32, 1 / Real.log t :=
            intervalIntegral.integral_nonneg (by norm_num)
              (fun t ht => div_nonneg zero_le_one (Real.log_pos (by linarith [ht.1])).le)
          have hb : ∫ t in (32:ℝ)..(x-1), 1 / Real.log t ≤ 6 * (x-1) / Real.log (x-1) := by
            have h := integral_one_div_log_le_sqrt (Y := x-1) (by linarith : (16:ℝ) ≤ x-1)
            rw [hsplit2] at h
            linarith
          exact mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 16)
      _ ≤ 200 * x / Real.log x := by
          have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
          have hlogxm1 : 0 < Real.log (x-1) := Real.log_pos (by linarith)
          have hrel : Real.log x ≤ 2 * Real.log (x-1) := by
            have h1 : Real.log x - Real.log (x-1) = Real.log (x/(x-1)) := by
              rw [Real.log_div (by linarith) (by linarith)]
            have h2 : Real.log (x/(x-1)) ≤ x/(x-1) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
            have h3 : x/(x-1) - 1 = 1/(x-1) := by field_simp; ring
            have h4 : 1/(x-1) ≤ 1/32 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have h5 : (1/2:ℝ) ≤ Real.log (x-1) := by
              have h4' : Real.log 3 ≤ Real.log (x-1) :=
                Real.log_le_log (by norm_num) (by linarith)
              linarith [log_three_gt_half]
            linarith
          have hstep1 : 16 * (6 * (x-1) / Real.log (x-1)) = 96 * (x-1) / Real.log (x-1) := by ring
          rw [hstep1]
          have hstep2 : 96 * (x-1) / Real.log (x-1) ≤ 96 * x / Real.log (x-1) :=
            div_le_div_of_nonneg_right (by linarith) hlogxm1.le
          have hstep3 : 96 * x / Real.log (x-1) ≤ 200 * x / Real.log x := by
            rw [div_le_div_iff₀ hlogxm1 hlogx]
            nlinarith [hrel, hlogx, hlogxm1, hx]
          linarith
  have hshift : (∫ t in (3:ℝ)..(x-1), (J t - (1/2) * Real.log t) / Real.log t) + (x-4)/2 - x/2
      = (∫ t in (3:ℝ)..(x-1), (J t - (1/2) * Real.log t) / Real.log t) - 2 := by ring
  rw [hshift, hsplit]
  set A : ℝ := (∫ t in (3:ℝ)..32, (J t - (1/2) * Real.log t) / Real.log t)
      + (∫ t in (32:ℝ)..(x-1), (J t - (1/2) * Real.log t) / Real.log t) with hAdef
  have hA : |A| ≤ 3800 + 200 * x / Real.log x := by
    have := abs_add_le (∫ t in (3:ℝ)..32, (J t - (1/2) * Real.log t) / Real.log t)
      (∫ t in (32:ℝ)..(x-1), (J t - (1/2) * Real.log t) / Real.log t)
    rw [hAdef]
    linarith
  have hB : |A - 2| ≤ |A| + 2 := by
    have := abs_add_le A (-2)
    simpa [sub_eq_add_neg] using this
  linarith

lemma I_tendsto : Tendsto (fun x : ℕ => I (x:ℝ) / (x:ℝ)) atTop (nhds (1/2)) := by
  have hg : Tendsto (fun x : ℕ => (4000 : ℝ) / (x:ℝ) + 200 / Real.log (x:ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℕ => (4000 : ℝ) / (x:ℝ)) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := (4000:ℝ))).div_atTop tendsto_natCast_atTop_atTop
      simpa using this
    have h2 : Tendsto (fun x : ℕ => (200 : ℝ) / Real.log (x:ℝ)) atTop (nhds 0) := by
      have hlog : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have := (tendsto_const_nhds (x := (200:ℝ))).div_atTop hlog
      simpa using this
    simpa using h1.add h2
  have hbound : ∀ᶠ x : ℕ in atTop,
      |I (x:ℝ) / (x:ℝ) - 1/2| ≤ (4000 : ℝ) / (x:ℝ) + 200 / Real.log (x:ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (33:ℕ)] with x hx
    have hx33 : (33:ℝ) ≤ x := by exact_mod_cast hx
    have hxpos : (0:ℝ) < x := by linarith
    have hlogpos : 0 < Real.log (x:ℝ) := Real.log_pos (by linarith)
    have hI := I_bound hx33
    have heq : I (x:ℝ) / (x:ℝ) - 1/2 = (I (x:ℝ) - (x:ℝ)/2) / (x:ℝ) := by
      field_simp
    rw [heq, abs_div, abs_of_pos hxpos]
    calc |I (x:ℝ) - (x:ℝ)/2| / (x:ℝ)
        ≤ (4000 + 200 * (x:ℝ) / Real.log (x:ℝ)) / (x:ℝ) :=
          div_le_div_of_nonneg_right hI hxpos.le
      _ = (4000 : ℝ) / (x:ℝ) + 200 / Real.log (x:ℝ) := by
          field_simp
  have h0 : Tendsto (fun x : ℕ => |I (x:ℝ) / (x:ℝ) - 1/2|) atTop (nhds 0) := by
    refine squeeze_zero' ?_ hbound hg
    filter_upwards with x
    exact abs_nonneg _
  have hzero : Tendsto (fun x : ℕ => (I (x:ℝ) - (x:ℝ)/2) / (x:ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℕ => |(I (x:ℝ) - (x:ℝ)/2) / (x:ℝ)|) atTop (nhds 0) := by
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with x hx
      have hxpos : (0:ℝ) < x := by exact_mod_cast hx
      congr 1
      field_simp
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h1)
  have h2 : Tendsto (fun x : ℕ => (I (x:ℝ) - (x:ℝ)/2) / (x:ℝ) + 1/2) atTop (nhds (0 + 1/2)) :=
    hzero.add tendsto_const_nhds
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with x hx
  have hxpos : (0:ℝ) < x := by exact_mod_cast hx
  field_simp
  ring

/-- The L6 double sum of Lemma 3 (same definition as in `L6_lemma3.lean`). -/
def L6Sum (x : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesBelow x,
    ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
      Real.log (((q - p : ℕ) : ℝ)) / (((q - p : ℕ) : ℝ))

/-- The prime-to-integral replacement (the `dπ → dt/log t` step of Gorodetsky's Lemma 3,
used twice, once for each prime variable): the double sum over primes differs from the
double integral `I` by `o(x)`.  This is the step that the source states with the PNT
("minor details" omitted); it is taken as an explicit hypothesis here. -/
def PNTReplacement : Prop :=
  (fun x : ℕ => L6Sum x - I (x : ℝ)) =o[atTop] (fun x : ℕ => (x : ℝ))

/-- L6 asymptotic, conditional on the prime-to-integral replacement. -/
theorem L6_asymptotic_of_PNTReplacement (h : PNTReplacement) :
    Tendsto (fun x : ℕ => L6Sum x / (x : ℝ)) atTop (nhds (1/2)) := by
  have hI : Tendsto (fun x : ℕ => I (x : ℝ) / (x : ℝ)) atTop (nhds (1/2)) := I_tendsto
  have herr : Tendsto (fun x : ℕ => (L6Sum x - I (x : ℝ)) / (x : ℝ)) atTop (nhds 0) :=
    h.tendsto_div_nhds_zero
  have hsum := hI.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with x hx
  have hxpos : (0:ℝ) < x := by exact_mod_cast hx
  field_simp
  ring

/-- Epsilon form of the L6 asymptotic. -/
theorem L6_epsilon_form (h : PNTReplacement) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ x : ℕ in atTop, |L6Sum x - (x:ℝ)/2| ≤ eps * x := by
  have hmain := L6_asymptotic_of_PNTReplacement h
  have hsub : Tendsto (fun x : ℕ => L6Sum x / (x:ℝ) - 1/2) atTop (nhds 0) := by
    have hc : Tendsto (fun _ : ℕ => (1/2 : ℝ)) atTop (nhds (1/2)) := tendsto_const_nhds
    have := hmain.sub hc
    simpa using this
  have hev : ∀ᶠ x : ℕ in atTop, |L6Sum x / (x:ℝ) - 1/2| ≤ eps := by
    rcases Metric.tendsto_atTop.mp hsub eps heps with ⟨N, hN⟩
    filter_upwards [Filter.eventually_ge_atTop N] with x hx
    have := hN x hx
    rw [Real.dist_eq, sub_zero] at this
    exact le_of_lt this
  filter_upwards [hev, Filter.eventually_ge_atTop (1:ℕ)] with x hx1 hx2
  have hxpos : (0:ℝ) < x := by exact_mod_cast hx2
  have heq : L6Sum x - (x:ℝ)/2 = (x:ℝ) * (L6Sum x / (x:ℝ) - 1/2) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hxpos]
  have h3 := mul_le_mul_of_nonneg_left hx1 hxpos.le
  linarith


/-! ### Reduction of `PNTReplacement` to the one-variable inner replacement -/

/-- The inner prime sum for fixed `q`: `∑_{p<q prime} log(q-p)/(q-p)`. -/
def InnerSum (q : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesBelow q, gfun (((q - p : ℕ) : ℝ))

lemma L6Sum_eq_sum_InnerSum (x : ℕ) :
    L6Sum x = ∑ q ∈ Nat.primesBelow x, InnerSum q := by
  unfold L6Sum InnerSum
  rw [Finset.sum_comm' (t := fun p => (Nat.primesBelow x).filter (fun q => p < q))
      (s' := fun q => (Nat.primesBelow x).filter (fun p => p < q)) (t' := Nat.primesBelow x)
      (by intro p q; simp only [Finset.mem_filter]; tauto)]
  apply Finset.sum_congr rfl
  intro q hq
  have hqx : q < x := Nat.lt_of_mem_primesBelow hq
  have hfilter : (Nat.primesBelow x).filter (fun p => p < q) = Nat.primesBelow q := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hpx, hpp⟩, hpq⟩
      exact ⟨by omega, hpp⟩
    · rintro ⟨hpq, hpp⟩
      exact ⟨⟨by omega, hpp⟩, hpq⟩
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro p hp
  simp [gfun]

/-- The one-variable prime-to-integral replacement: for every large `q`, the sum over
primes `p<q` differs from the integral `J q` by a bounded amount. -/
def InnerReplacement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 32 ≤ q → |InnerSum q - J (q : ℝ)| ≤ C

/-! ### Elementary Chebyshev-type bound for `π` -/

def C0 : ℝ := 2 * Real.log 4 + 2

lemma C0_pos : 0 < C0 := by
  rw [C0]
  have h : 0 < Real.log 4 := Real.log_pos (by norm_num)
  positivity

lemma primeCounting_le (n : ℕ) (hn : 16 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ C0 * n / Real.log n := by
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) < n := by linarith
  have hpi := Chebyshev.pi_le_log4_mul_div (x := (n : ℝ)) hn1
  have hfloor : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [hfloor] at hpi
  have hlogpos : 0 < Real.log n := Real.log_pos hn1
  have hsqrtpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hlog_sqrt : Real.log (Real.sqrt n) = Real.log n / 2 := Real.log_sqrt hnpos.le
  have hlog_le : Real.log n ≤ 2 * Real.sqrt n := by
    have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 :=
      Real.log_le_sub_one_of_pos hsqrtpos
    have h2 : Real.log n = 2 * Real.log (Real.sqrt n) := by
      rw [hlog_sqrt]; ring
    nlinarith [hsqrtpos]
  have hsqrt_le : Real.sqrt n ≤ 2 * n / Real.log n := by
    rw [le_div_iff₀ hlogpos]
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    nlinarith [hsqrtpos]
  have hfirst : Real.log 4 * n / Real.log (Real.sqrt n) = 2 * Real.log 4 * n / Real.log n := by
    rw [hlog_sqrt]
    field_simp [ne_of_gt hlogpos]
  calc (Nat.primeCounting n : ℝ)
      ≤ Real.log 4 * n / Real.log (Real.sqrt n) + Real.sqrt n := hpi
    _ = 2 * Real.log 4 * n / Real.log n + Real.sqrt n := by rw [hfirst]
    _ ≤ 2 * Real.log 4 * n / Real.log n + 2 * n / Real.log n := by gcongr
    _ = C0 * n / Real.log n := by rw [C0]; ring

lemma card_primesBelow_le (m : ℕ) (hm : 16 ≤ m) :
    ((Nat.primesBelow m).card : ℝ) ≤ C0 * m / Real.log m := by
  have h1 : ((Nat.primesBelow m).card : ℝ) ≤ (Nat.primeCounting m : ℝ) := by
    rw [Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ]
    exact_mod_cast (Nat.monotone_primeCounting' (Nat.le_succ m))
  exact h1.trans (primeCounting_le m hm)

/-! ### Little-o helpers -/

lemma isLittleO_of_tendsto_div {f : ℕ → ℝ}
    (h : Tendsto (fun x : ℕ => f x / (x : ℝ)) atTop (nhds 0)) :
    f =o[atTop] (fun x : ℕ => (x : ℝ)) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr h
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with x hx hg
  exfalso
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  exact (ne_of_gt hxpos) hg

lemma tendsto_div_zero_of_abs_le {f : ℕ → ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (nhds 0))
    (h : ∀ᶠ x : ℕ in atTop, |f x| ≤ b x * (x : ℝ)) :
    Tendsto (fun x : ℕ => f x / (x : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℕ => |f x / (x : ℝ)|) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards with x
      exact abs_nonneg _
    · filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with x hx hx1
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      rw [abs_div, abs_of_pos hxpos]
      exact (div_le_iff₀ hxpos).mpr hx
  have h2 : Tendsto (fun x : ℕ => ‖f x / (x : ℝ)‖) atTop (nhds 0) := by
    simpa only [Real.norm_eq_abs] using h1
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h2

open Asymptotics

/-! ### Theta partial-summation pieces -/

lemma sum_log_primesBelow_eq_theta (x : ℕ) :
    ∑ q ∈ Nat.primesBelow x, Real.log (q : ℝ) = Chebyshev.theta ((x - 1 : ℕ) : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log (x - 1)]
  rw [← Nat.primesBelow_eq_primesLE_sub_one x]

lemma theta_pred_div_tendsto
    (htheta : Chebyshev.theta ~[atTop] (fun x : ℝ => x)) :
    Tendsto (fun x : ℕ => Chebyshev.theta ((x - 1 : ℕ) : ℝ) / (x : ℝ)) atTop (nhds 1) := by
  have hθ : Tendsto (fun y : ℝ => Chebyshev.theta y / y) atTop (nhds 1) :=
    (isEquivalent_iff_tendsto_one (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
      exact hy.ne')).mp htheta
  have hshift : Tendsto (fun x : ℕ => ((x - 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
  have hcomp : Tendsto (fun x : ℕ => Chebyshev.theta ((x - 1 : ℕ) : ℝ) / ((x - 1 : ℕ) : ℝ))
      atTop (nhds 1) := hθ.comp hshift
  have hratio : Tendsto (fun x : ℕ => ((x - 1 : ℕ) : ℝ) / (x : ℝ)) atTop (nhds 1) := by
    have hsub : Tendsto (fun x : ℕ => (1 : ℝ) - 1 / (x : ℝ)) atTop (nhds 1) := by
      have hx : Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hx
      simpa using this
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub hx]
      norm_num
    rw [hcast]
    field_simp
  have hmul := hcomp.mul hratio
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with x hx
  have hsubpos : ((x - 1 : ℕ) : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by
      have : (0 : ℕ) < x - 1 := by omega
      exact_mod_cast this
    exact ne_of_gt h1
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  field_simp [hsubpos, ne_of_gt hxpos]

lemma I_sub_half_div_tendsto :
    Tendsto (fun x : ℕ => (I (x : ℝ) - (x : ℝ) / 2) / (x : ℝ)) atTop (nhds 0) := by
  have h := I_tendsto.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with x hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  field_simp

/-! ### Reduction theorem -/

/-- `PNTReplacement` follows from the one-variable inner replacement, using the
already-receipted PNT `θ ~ id` and the outer integral estimates of `L6c`. -/
theorem PNTReplacement_of_inner
    (hInner : InnerReplacement)
    (htheta : Chebyshev.theta ~[atTop] (fun x : ℝ => x)) :
    PNTReplacement := by
  obtain ⟨C, hC0, hC⟩ := hInner
  let CsmallA : ℝ := ∑ q ∈ Nat.primesBelow 32, |InnerSum q - J (q : ℝ)|
  let CsmallB : ℝ := ∑ q ∈ Nat.primesBelow 32, |J (q : ℝ) - (1 / 2) * Real.log (q : ℝ)|
  have hCsmallA0 : 0 ≤ CsmallA := Finset.sum_nonneg (fun q _ => abs_nonneg _)
  have hCsmallB0 : 0 ≤ CsmallB := Finset.sum_nonneg (fun q _ => abs_nonneg _)
  -- Bound on the inner-error sum
  have hA : Tendsto
      (fun x : ℕ => (∑ q ∈ Nat.primesBelow x, (InnerSum q - J (q : ℝ))) / (x : ℝ))
      atTop (nhds 0) := by
    apply tendsto_div_zero_of_abs_le
    · have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hb := (tendsto_const_nhds (x := (CsmallA + C * C0 : ℝ))).div_atTop hlog
      simpa using hb
    · filter_upwards [Filter.eventually_ge_atTop (32 : ℕ)] with x hx
      have hsplit : ∑ q ∈ Nat.primesBelow x, (InnerSum q - J (q : ℝ))
          = ∑ q ∈ (Nat.primesBelow x).filter (fun q => q < 32), (InnerSum q - J (q : ℝ))
            + ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), (InnerSum q - J (q : ℝ)) := by
        exact (Finset.sum_filter_add_sum_filter_not (Nat.primesBelow x) (fun q => q < 32)
          (fun q => InnerSum q - J (q : ℝ))).symm
      have hA_small :
          |∑ q ∈ (Nat.primesBelow x).filter (fun q => q < 32), (InnerSum q - J (q : ℝ))|
            ≤ CsmallA := by
        have hsub : (Nat.primesBelow x).filter (fun q => q < 32) ⊆ Nat.primesBelow 32 := by
          intro q hq
          simp only [Finset.mem_filter, Nat.mem_primesBelow] at hq ⊢
          exact ⟨hq.2, hq.1.2⟩
        calc |∑ q ∈ (Nat.primesBelow x).filter (fun q => q < 32), (InnerSum q - J (q : ℝ))|
            ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => q < 32), |InnerSum q - J (q : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q ∈ Nat.primesBelow 32, |InnerSum q - J (q : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => abs_nonneg _)
      have hA_large :
          |∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), (InnerSum q - J (q : ℝ))|
            ≤ C * (C0 * (x : ℝ) / Real.log (x : ℝ)) := by
        have h1 : |∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), (InnerSum q - J (q : ℝ))|
            ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), |InnerSum q - J (q : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), |InnerSum q - J (q : ℝ)|
            ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), C := by
          apply Finset.sum_le_sum
          intro q hq
          have hq32 : 32 ≤ q := by
            simp only [Finset.mem_filter, not_lt] at hq
            exact hq.2
          exact hC q hq32
        have h3 : ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), C
            = C * (((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
        have h4 : (((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card : ℝ)
            ≤ C0 * (x : ℝ) / Real.log (x : ℝ) := by
          have hle : ((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card
              ≤ (Nat.primesBelow x).card := Finset.card_filter_le _ _
          have hle' : (((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card : ℝ)
              ≤ ((Nat.primesBelow x).card : ℝ) := by exact_mod_cast hle
          exact hle'.trans (card_primesBelow_le x (by omega))
        calc |∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), (InnerSum q - J (q : ℝ))|
            ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), |InnerSum q - J (q : ℝ)| := h1
          _ ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), C := h2
          _ = C * (((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card : ℝ) := h3
          _ ≤ C * (C0 * (x : ℝ) / Real.log (x : ℝ)) := by
              apply mul_le_mul_of_nonneg_left h4 hC0
      have hA_bound :
          |∑ q ∈ Nat.primesBelow x, (InnerSum q - J (q : ℝ))|
            ≤ CsmallA + C * (C0 * (x : ℝ) / Real.log (x : ℝ)) := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add hA_small hA_large)
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlogpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
      have hxlog_ge1 : 1 ≤ (x : ℝ) / Real.log (x : ℝ) := by
        rw [le_div_iff₀ hlogpos]
        have hle : Real.log (x : ℝ) ≤ (x : ℝ) - 1 := Real.log_le_sub_one_of_pos hxpos
        linarith
      calc |∑ q ∈ Nat.primesBelow x, (InnerSum q - J (q : ℝ))|
          ≤ CsmallA + C * (C0 * (x : ℝ) / Real.log (x : ℝ)) := hA_bound
        _ ≤ CsmallA * ((x : ℝ) / Real.log (x : ℝ))
              + (C * C0) * ((x : ℝ) / Real.log (x : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hxlog_ge1 hCsmallA0
            have h2 : C * (C0 * (x : ℝ) / Real.log (x : ℝ))
                = (C * C0) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
            rw [h2]
            linarith
        _ = (CsmallA + C * C0) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
        _ = ((CsmallA + C * C0) / Real.log (x : ℝ)) * (x : ℝ) := by field_simp
  -- Bound on the `J - (1/2) log` correction
  have hBcorr : Tendsto
      (fun x : ℕ => (∑ q ∈ Nat.primesBelow x, (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ)))
        / (x : ℝ)) atTop (nhds 0) := by
    apply tendsto_div_zero_of_abs_le
    · have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hb := (tendsto_const_nhds (x := (CsmallB + (16 : ℝ) * C0 : ℝ))).div_atTop hlog
      simpa using hb
    · filter_upwards [Filter.eventually_ge_atTop (32 : ℕ)] with x hx
      have hsplit : ∑ q ∈ Nat.primesBelow x, (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))
          = ∑ q ∈ (Nat.primesBelow x).filter (fun q => q < 32),
              (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))
            + ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32),
              (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ)) := by
        exact (Finset.sum_filter_add_sum_filter_not (Nat.primesBelow x) (fun q => q < 32)
          (fun q => J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))).symm
      have hB_small :
          |∑ q ∈ (Nat.primesBelow x).filter (fun q => q < 32),
              (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))| ≤ CsmallB := by
        have hsub : (Nat.primesBelow x).filter (fun q => q < 32) ⊆ Nat.primesBelow 32 := by
          intro q hq
          simp only [Finset.mem_filter, Nat.mem_primesBelow] at hq ⊢
          exact ⟨hq.2, hq.1.2⟩
        calc |∑ q ∈ (Nat.primesBelow x).filter (fun q => q < 32),
                (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))|
            ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => q < 32),
                |J (q : ℝ) - (1 / 2) * Real.log (q : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q ∈ Nat.primesBelow 32, |J (q : ℝ) - (1 / 2) * Real.log (q : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => abs_nonneg _)
      have hB_large :
          |∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32),
              (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))|
            ≤ (16 : ℝ) * (C0 * (x : ℝ) / Real.log (x : ℝ)) := by
        have h1 : |∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32),
                (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))|
            ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32),
                |J (q : ℝ) - (1 / 2) * Real.log (q : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32),
                |J (q : ℝ) - (1 / 2) * Real.log (q : ℝ)|
            ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), (16 : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq32 : 32 ≤ q := by
            simp only [Finset.mem_filter, not_lt] at hq
            exact hq.2
          exact J_bound (by exact_mod_cast hq32)
        have h3 : ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), (16 : ℝ)
            = (16 : ℝ) * (((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
        have h4 : (((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card : ℝ)
            ≤ C0 * (x : ℝ) / Real.log (x : ℝ) := by
          have hle : ((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card
              ≤ (Nat.primesBelow x).card := Finset.card_filter_le _ _
          have hle' : (((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card : ℝ)
              ≤ ((Nat.primesBelow x).card : ℝ) := by exact_mod_cast hle
          exact hle'.trans (card_primesBelow_le x (by omega))
        calc |∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32),
                (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))|
            ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32),
                |J (q : ℝ) - (1 / 2) * Real.log (q : ℝ)| := h1
          _ ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ q < 32), (16 : ℝ) := h2
          _ = (16 : ℝ) * (((Nat.primesBelow x).filter (fun q => ¬ q < 32)).card : ℝ) := h3
          _ ≤ (16 : ℝ) * (C0 * (x : ℝ) / Real.log (x : ℝ)) := by
              apply mul_le_mul_of_nonneg_left h4 (by norm_num)
      have hB_bound :
          |∑ q ∈ Nat.primesBelow x, (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))|
            ≤ CsmallB + (16 : ℝ) * (C0 * (x : ℝ) / Real.log (x : ℝ)) := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add hB_small hB_large)
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlogpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
      have hxlog_ge1 : 1 ≤ (x : ℝ) / Real.log (x : ℝ) := by
        rw [le_div_iff₀ hlogpos]
        have hle : Real.log (x : ℝ) ≤ (x : ℝ) - 1 := Real.log_le_sub_one_of_pos hxpos
        linarith
      calc |∑ q ∈ Nat.primesBelow x, (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ))|
          ≤ CsmallB + (16 : ℝ) * (C0 * (x : ℝ) / Real.log (x : ℝ)) := hB_bound
        _ ≤ CsmallB * ((x : ℝ) / Real.log (x : ℝ))
              + ((16 : ℝ) * C0) * ((x : ℝ) / Real.log (x : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hxlog_ge1 hCsmallB0
            have h2 : (16 : ℝ) * (C0 * (x : ℝ) / Real.log (x : ℝ))
                = ((16 : ℝ) * C0) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
            rw [h2]
            linarith
        _ = (CsmallB + (16 : ℝ) * C0) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
        _ = ((CsmallB + (16 : ℝ) * C0) / Real.log (x : ℝ)) * (x : ℝ) := by field_simp
  -- Theta term
  have htheta_pred := theta_pred_div_tendsto htheta
  have hTheta : Tendsto
      (fun x : ℕ => (Chebyshev.theta ((x - 1 : ℕ) : ℝ) - (x : ℝ)) / (x : ℝ))
      atTop (nhds 0) := by
    have h := htheta_pred.sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    field_simp
  have hT : Tendsto
      (fun x : ℕ => ((∑ q ∈ Nat.primesBelow x, J (q : ℝ)) - (x : ℝ) / 2) / (x : ℝ))
      atTop (nhds 0) := by
    have h := (hTheta.const_mul (1 / 2 : ℝ)).add hBcorr
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hlog : ∑ q ∈ Nat.primesBelow x, Real.log (q : ℝ) = Chebyshev.theta ((x - 1 : ℕ) : ℝ) :=
      sum_log_primesBelow_eq_theta x
    have hsplit : ∑ q ∈ Nat.primesBelow x, J (q : ℝ)
        = ∑ q ∈ Nat.primesBelow x, (1 / 2 : ℝ) * Real.log (q : ℝ)
          + ∑ q ∈ Nat.primesBelow x, (J (q : ℝ) - (1 / 2) * Real.log (q : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    have hhalf : ∑ q ∈ Nat.primesBelow x, (1 / 2 : ℝ) * Real.log (q : ℝ)
        = (1 / 2 : ℝ) * Chebyshev.theta ((x - 1 : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, hlog]
    rw [hsplit, hhalf]
    field_simp
    ring
  have hI := I_sub_half_div_tendsto
  have hFinal : Tendsto (fun x : ℕ => (L6Sum x - I (x : ℝ)) / (x : ℝ)) atTop (nhds 0) := by
    have h := (hA.add hT).sub hI
    rw [add_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hsum2 : ∑ q ∈ Nat.primesBelow x, InnerSum q
        = (∑ q ∈ Nat.primesBelow x, (InnerSum q - J (q : ℝ)))
          + ∑ q ∈ Nat.primesBelow x, J (q : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    rw [L6Sum_eq_sum_InnerSum, hsum2]
    field_simp
    ring
  exact isLittleO_of_tendsto_div hFinal

/-! ### The rate form of the PNT from the zero-free region -/

/-- The quantitative PNT with the classical de la Vallée Poussin rate
`θ(x) = x + O(x exp(-c (log x)^{1/10}))`, which follows from the log-shaped
zero-free region `1 - c' / (log(|Im s|+2))^10` (Z9/Z10 in the `powerfuldensity`
project). -/
def ThetaRate : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * (Real.log x) ^ (1 / 10 : ℝ))

lemma tendsto_exp_neg_rpow_log_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-c * (Real.log x) ^ (1 / 10 : ℝ))) atTop (nhds 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have hpow : Tendsto (fun x : ℝ => (Real.log x) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hlog
  have hneg : Tendsto (fun x : ℝ => -c * (Real.log x) ^ (1 / 10 : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by linarith : -c < 0)).mpr hpow
  exact Real.tendsto_exp_atBot.comp hneg

lemma theta_asymptotic_of_ThetaRate (h : ThetaRate) :
    Chebyshev.theta ~[atTop] (fun x : ℝ => x) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := h
  have herr_abs : Tendsto (fun x : ℝ => |(Chebyshev.theta x - x) / x|) atTop (nhds 0) := by
    have hb := (tendsto_const_nhds (x := C)).mul (tendsto_exp_neg_rpow_log_zero hc)
    rw [mul_zero] at hb
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      exact abs_nonneg _
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hxpos : (0 : ℝ) < x := by linarith
      calc |(Chebyshev.theta x - x) / x|
          = |Chebyshev.theta x - x| / x := by rw [abs_div, abs_of_pos hxpos]
        _ ≤ (C * x * Real.exp (-c * (Real.log x) ^ (1 / 10 : ℝ))) / x :=
              div_le_div_of_nonneg_right (hbound x hx) hxpos.le
        _ = C * Real.exp (-c * (Real.log x) ^ (1 / 10 : ℝ)) := by field_simp
  have herr : Tendsto (fun x : ℝ => (Chebyshev.theta x - x) / x) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using herr_abs)
  have hlim : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) := by
    have h := herr.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hxpos : (0 : ℝ) < x := by linarith
    field_simp
    ring
  exact (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact hx.ne')).mpr hlim

theorem PNTReplacement_of_inner_of_ThetaRate
    (hInner : InnerReplacement) (hRate : ThetaRate) : PNTReplacement :=
  PNTReplacement_of_inner hInner (theta_asymptotic_of_ThetaRate hRate)

end

end Erdos950L6c
