module

public import Mathlib

@[expose] public section

set_option maxHeartbeats 1000000

open Finset Filter
open scoped BigOperators

/-!
# Erdos950, Lemma L4 (Gorodetsky Lemma 2) — the `o(x)` upgrade

Blueprint target:
`∑_{p < q < x} 1/(q - p) = o(x)`.

This file proves the unconditional `o(x)` bound by an elementary Brun–Titchmarsh
interval estimate obtained from Mathlib's `Nat.primeCounting_add_le` (sieve by the
primorial) and a lower Mertens bound `∑_{p<y} 1/p ≥ 0.6 log log y - C` derived from
`Chebyshev.pi_ge`.

Key steps:
* `mertens_lower`: lower bound for `∑_{p<y} 1/p` with coefficient `0.6 > 1/2`.
* `prod_bound`: `∏_{p ≤ y} (1 - 1/p) ≤ C (log y)^(-0.6)`.
* `interval_bound_eventually`: for every `p`, the number of primes in `(p, p+H]`
  is at most `C H / (log log H)^0.6`.
* dyadic shell summation over gaps `q-p` then gives
  `S(x) ≤ C x / (log log x)^0.6 = o(x)`.

No Selberg sieve or PNT is required.
-/

namespace Erdos950L4b

noncomputable section

/-! ## Chebyshev-type upper bound for `π` (reused from L4) -/

/-- Constant in the explicit Chebyshev-type bound for `π`. -/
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

/-! ## Summation by parts identity for prime reciprocal sums -/

lemma primeCounting'_succ (n : ℕ) :
    (Nat.primeCounting' (n + 1) : ℝ) = (Nat.primeCounting' n : ℝ) + (if n.Prime then 1 else 0) := by
  unfold Nat.primeCounting'
  rw [Nat.count_succ]
  split_ifs <;> simp

lemma primesBelow_succ_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesBelow (N + 1), f p
      = ∑ p ∈ Nat.primesBelow N, f p + (if N.Prime then f N else 0) := by
  rw [Nat.primesBelow_succ]
  by_cases h : N.Prime
  · rw [if_pos h, if_pos h, Finset.sum_insert (Nat.notMem_primesBelow N), add_comm]
  · rw [if_neg h, if_neg h, add_zero]

lemma sum_primesBelow_inv_eq (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / p
      = (Nat.primeCounting' N : ℝ) / ((N : ℝ) - 1)
        + ∑ m ∈ Finset.Icc 2 (N - 1),
            (Nat.primeCounting' m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
      have hpb : Nat.primesBelow 2 = ∅ := by decide
      rw [hpb]
      have hpc2 : Nat.primeCounting' 2 = 0 := by decide
      rw [hpc2]
      simp
  | succ N hN ih =>
      have hN2 : 2 ≤ N := hN
      have hrec := primesBelow_succ_sum N (fun p => (1 : ℝ) / p)
      rw [hrec, ih]
      have hpc := primeCounting'_succ N
      have hIcc : Finset.Icc 2 ((N + 1) - 1) = insert N (Finset.Icc 2 (N - 1)) := by
        have hsub : (N + 1) - 1 = N := by omega
        rw [hsub]
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert]
      · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
          linarith
        split_ifs with hp
        · rw [hpc]; simp only [hp, if_true]
          push_cast
          field_simp [hNpos.ne', hNm1.ne']
          ring
        · rw [hpc]; simp only [hp, if_false]
          push_cast
          field_simp [hNpos.ne', hNm1.ne']
          ring
      · simp only [Finset.mem_Icc]
        omega

/-! ## Lower Mertens bound with coefficient `0.6 > 1/2` -/

lemma pi'_ge_six_tenths (m : ℕ) (hm : 1024 ≤ m) :
    (0.6 : ℝ) * ((m : ℝ) - 1) / Real.log m ≤ (Nat.primeCounting' m : ℝ) := by
  have hm1024 : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) < m := by linarith
  have hlogm : 0 < Real.log m := Real.log_pos hm1
  have hlogm1 : 0 < Real.log ((m : ℝ) - 1) := by
    apply Real.log_pos; linarith
  have hpi := Chebyshev.pi_ge (m - 1)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have h1 : 1 ≤ m := by omega
    rw [Nat.cast_sub h1]; norm_num
  have hb : (Nat.primeCounting' m : ℝ) = (Nat.primeCounting (m - 1) : ℝ) := by
    rw [Nat.primeCounting_sub_one m]
  rw [hcast] at hpi
  have hcast2 : ((m : ℝ) - 1 + 1) = (m : ℝ) := by ring
  rw [hcast2] at hpi
  rw [← hb] at hpi
  have hlog_le : Real.log ((m : ℝ) - 1) ≤ Real.log m := by
    apply Real.log_le_log <;> linarith
  have hlog_bound : Real.log m ≤ 2 * Real.sqrt m := by
    have hsqrtpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
    have h1 : Real.log (Real.sqrt m) ≤ Real.sqrt m - 1 :=
      Real.log_le_sub_one_of_pos hsqrtpos
    have h2 : Real.log m = 2 * Real.log (Real.sqrt m) := by
      rw [Real.log_sqrt hmpos.le]; ring
    nlinarith [hsqrtpos]
  have hsqrt_ge : (32 : ℝ) ≤ Real.sqrt m := by
    have h32 : (32 : ℝ) ^ 2 ≤ (m : ℝ) := by
      have : (32 : ℝ) ^ 2 = 1024 := by norm_num
      linarith
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr h32
  have hsq : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
  have hnum_ge : Real.log m ≤ (0.09 : ℝ) * ((m : ℝ) - 1) := by
    nlinarith [hsqrt_ge, hsq, hlog_bound]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hnum_nonneg : 0 ≤ ((m : ℝ) - 1) * Real.log 2 - Real.log m := by
    nlinarith [hnum_ge, hlog2, hm1024]
  have hpi' : ((m : ℝ) - 1) * Real.log 2 - Real.log m ≤
      (Nat.primeCounting' m : ℝ) * Real.log ((m : ℝ) - 1) := by
    have := (div_le_iff₀ hlogm1).mp hpi
    linarith
  have hstep1 : (((m : ℝ) - 1) * Real.log 2 - Real.log m) / Real.log m
      ≤ (((m : ℝ) - 1) * Real.log 2 - Real.log m) / Real.log ((m : ℝ) - 1) := by
    exact div_le_div_of_nonneg_left hnum_nonneg hlogm1 hlog_le
  have hstep2 : (0.6 : ℝ) * ((m : ℝ) - 1) / Real.log m
      ≤ (((m : ℝ) - 1) * Real.log 2 - Real.log m) / Real.log m := by
    rw [div_le_div_iff_of_pos_right hlogm]
    nlinarith [hnum_ge, hlog2, hm1024]
  have hstep3 : (((m : ℝ) - 1) * Real.log 2 - Real.log m) / Real.log ((m : ℝ) - 1)
      ≤ (Nat.primeCounting' m : ℝ) := by
    rw [div_le_iff₀ hlogm1]
    linarith
  linarith

lemma loglog_step (m : ℕ) (hm : 3 ≤ m) :
    Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log m)
      ≤ 1 / ((m : ℝ) * Real.log m) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hlogm : 0 < Real.log m := Real.log_pos (by linarith)
  have hlogm1 : 0 < Real.log ((m + 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ m := hm3
    push_cast; linarith
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hlog_ratio : Real.log ((m : ℝ) + 1) / Real.log m
      ≤ 1 + 1 / ((m : ℝ) * Real.log m) := by
    rw [div_le_iff₀ hlogm]
    have hlog_le : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / (m : ℝ) := by
      have h1 : Real.log ((m : ℝ) + 1) - Real.log m = Real.log (((m : ℝ) + 1) / m) := by
        rw [Real.log_div (by linarith) hmpos.ne']
      rw [h1]
      have h2 : ((m : ℝ) + 1) / m = 1 + 1 / (m : ℝ) := by field_simp
      rw [h2]
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1/(m:ℝ) by positivity)
      linarith
    have h4 : Real.log ((m : ℝ) + 1) = Real.log m + (Real.log ((m : ℝ) + 1) - Real.log m) := by
      ring
    rw [h4]
    have hmul : (Real.log m + (Real.log ((m : ℝ) + 1) - Real.log m)) ≤ Real.log m + 1/(m:ℝ) := by
      linarith
    have h5 : (1 + 1 / ((m : ℝ) * Real.log m)) * Real.log m = Real.log m + 1/(m:ℝ) := by
      field_simp [hmpos.ne', hlogm.ne']
    linarith
  have hlogm1' : 0 < Real.log ((m : ℝ) + 1) := by rw [← hcast]; exact hlogm1
  have hpos_ratio : 0 < Real.log ((m : ℝ) + 1) / Real.log m := by
    exact div_pos hlogm1' hlogm
  have hlog_le2 : Real.log (Real.log ((m : ℝ) + 1) / Real.log m)
      ≤ Real.log ((m : ℝ) + 1) / Real.log m - 1 :=
    Real.log_le_sub_one_of_pos hpos_ratio
  have hlog_div : Real.log (Real.log ((m : ℝ) + 1)) - Real.log (Real.log m)
      = Real.log (Real.log ((m : ℝ) + 1) / Real.log m) := by
    rw [Real.log_div hlogm1'.ne' hlogm.ne']
  rw [hlog_div]
  calc Real.log (Real.log ((m : ℝ) + 1) / Real.log m)
      ≤ Real.log ((m : ℝ) + 1) / Real.log m - 1 := hlog_le2
    _ ≤ (1 + 1 / ((m : ℝ) * Real.log m)) - 1 := by linarith
    _ = 1 / ((m : ℝ) * Real.log m) := by ring

lemma mertens_lower (N : ℕ) (hN : 1024 ≤ N) :
    (0.6 : ℝ) * (Real.log (Real.log N) - Real.log (Real.log 1024))
      ≤ ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / p := by
  have hN2 : 2 ≤ N := by omega
  rw [sum_primesBelow_inv_eq N hN2]
  have hNreal : (1024 : ℝ) ≤ N := by exact_mod_cast hN
  have hNm1pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hfirst_nonneg : 0 ≤ (Nat.primeCounting' N : ℝ) / ((N : ℝ) - 1) := by
    apply div_nonneg
    · exact_mod_cast Nat.zero_le _
    · linarith
  have hIccIco : Finset.Icc 1024 (N - 1) = Finset.Ico 1024 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsub : Finset.Icc 1024 (N - 1) ⊆ Finset.Icc 2 (N - 1) := by
    intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  have hterm_nonneg : ∀ m ∈ Finset.Icc 2 (N - 1),
      0 ≤ (Nat.primeCounting' m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
    apply div_nonneg
    · exact_mod_cast Nat.zero_le _
    · apply mul_nonneg <;> linarith
  have hsplit : ∑ m ∈ Finset.Icc 1024 (N - 1),
        (Nat.primeCounting' m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
      ≤ ∑ m ∈ Finset.Icc 2 (N - 1),
          (Nat.primeCounting' m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro x hx1 hx2
    exact hterm_nonneg x hx1
  have hlower : (0.6 : ℝ) * ∑ m ∈ Finset.Icc 1024 (N - 1), 1 / ((m : ℝ) * Real.log m)
      ≤ ∑ m ∈ Finset.Icc 1024 (N - 1),
          (Nat.primeCounting' m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm1024 : 1024 ≤ m := hm.1
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
    have hmlog : 0 < Real.log m := Real.log_pos (by linarith)
    have hmpos : (0 : ℝ) < m := by linarith
    have hb := pi'_ge_six_tenths m hm1024
    have hden : 0 < (m : ℝ) * ((m : ℝ) - 1) := by
      apply mul_pos <;> linarith
    have hdiv : (0.6 : ℝ) * ((m : ℝ) - 1) / Real.log m / ((m : ℝ) * ((m : ℝ) - 1))
        = 0.6 / ((m : ℝ) * Real.log m) := by
      have hm1ne : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hmlog.ne', hmpos.ne', hm1ne]
    calc (0.6 : ℝ) * (1 / ((m : ℝ) * Real.log m))
        = (0.6 : ℝ) * ((m : ℝ) - 1) / Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
            rw [hdiv, mul_one_div]
      _ ≤ (Nat.primeCounting' m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
            apply div_le_div_of_nonneg_right hb (le_of_lt hden)
  have htele : Real.log (Real.log N) - Real.log (Real.log 1024)
      ≤ ∑ m ∈ Finset.Icc 1024 (N - 1), 1 / ((m : ℝ) * Real.log m) := by
    have hsum : ∑ m ∈ Finset.Icc 1024 (N - 1),
        (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log m))
        ≤ ∑ m ∈ Finset.Icc 1024 (N - 1), 1 / ((m : ℝ) * Real.log m) := by
      apply Finset.sum_le_sum
      intro m hm
      simp only [Finset.mem_Icc] at hm
      exact loglog_step m (by omega)
    have heq : ∑ m ∈ Finset.Icc 1024 (N - 1),
        (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log m))
        = Real.log (Real.log N) - Real.log (Real.log 1024) := by
      rw [hIccIco]
      have := Finset.sum_Ico_sub (fun m : ℕ => Real.log (Real.log (m : ℝ)))
        (m := 1024) (n := N) (by omega)
      simpa using this
    rw [← heq]
    exact hsum
  have h1 := mul_le_mul_of_nonneg_left htele (by norm_num : (0 : ℝ) ≤ 0.6)
  have h2 := hlower.trans hsplit
  linarith [hfirst_nonneg, h1, h2]

/-! ## Product bound from the lower Mertens estimate -/

lemma prod_bound (y : ℕ) (hy : 1024 ≤ y) :
    ∏ p ∈ Nat.primesLE y, (1 - 1/(p:ℝ))
      ≤ Real.exp ((0.6 : ℝ) * Real.log (Real.log 1024))
          * (Real.log y) ^ (-(0.6 : ℝ)) := by
  have hyreal : (1024 : ℝ) ≤ y := by exact_mod_cast hy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hloglogy : 0 < Real.log (Real.log y) := by
    apply Real.log_pos
    have h1024 : (1 : ℝ) < Real.log 1024 := by
      have h2 : (2 : ℝ) < Real.log 1024 := by
        have : (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        rw [this, Real.log_pow]; norm_num
        linarith [Real.log_two_gt_d9]
      linarith
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 1024) hyreal
    linarith
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE y, (1 - 1/(p:ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have : (1 : ℝ)/(p:ℝ) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlog_prod : Real.log (∏ p ∈ Nat.primesLE y, (1 - 1/(p:ℝ)))
      = ∑ p ∈ Nat.primesLE y, Real.log (1 - 1/(p:ℝ)) := by
    apply Real.log_prod
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have : (1 : ℝ)/(p:ℝ) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hle_each : ∀ p ∈ Nat.primesLE y, Real.log (1 - 1/(p:ℝ)) ≤ -(1/(p:ℝ)) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hpos : 0 < 1 - 1/(p:ℝ) := by
      have : (1 : ℝ)/(p:ℝ) ≤ 1/2 := by
        apply one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hsum_le : Real.log (∏ p ∈ Nat.primesLE y, (1 - 1/(p:ℝ)))
      ≤ - ∑ p ∈ Nat.primesLE y, (1:ℝ)/p := by
    rw [hlog_prod, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro p hp
    exact hle_each p hp
  have hmer := mertens_lower (y + 1) (by omega)
  have hmer' : (0.6 : ℝ) * (Real.log (Real.log ((y:ℝ)+1)) - Real.log (Real.log 1024))
      ≤ ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p := by
    have h := hmer
    push_cast at h
    exact h
  have hsum_le2 : - ∑ p ∈ Nat.primesLE y, (1:ℝ)/p
      ≤ -(0.6 * (Real.log (Real.log (y+1)) - Real.log (Real.log 1024))) := by
    linarith
  have hlog_mono : Real.log (y:ℝ) ≤ Real.log ((y:ℝ)+1) := by
    apply Real.log_le_log (by linarith : (0:ℝ) < y)
    linarith
  have hloglog_mono : Real.log (Real.log y) ≤ Real.log (Real.log (y+1)) := by
    exact Real.log_le_log hlogy hlog_mono
  have hexp : Real.log (∏ p ∈ Nat.primesLE y, (1 - 1/(p:ℝ)))
      ≤ (0.6 : ℝ) * Real.log (Real.log 1024) + (-(0.6 : ℝ)) * Real.log (Real.log y) := by
    have hb : -(0.6 * (Real.log (Real.log (y+1)) - Real.log (Real.log 1024)))
        = 0.6 * Real.log (Real.log 1024) - 0.6 * Real.log (Real.log (y+1)) := by ring
    have hc : 0.6 * Real.log (Real.log 1024) - 0.6 * Real.log (Real.log (y+1))
        ≤ 0.6 * Real.log (Real.log 1024) - 0.6 * Real.log (Real.log y) := by
      nlinarith [hloglog_mono]
    linarith [hsum_le, hsum_le2, hb, hc]
  have hexp2 : Real.exp (Real.log (∏ p ∈ Nat.primesLE y, (1 - 1/(p:ℝ))))
      ≤ Real.exp ((0.6 : ℝ) * Real.log (Real.log 1024) + (-(0.6 : ℝ)) * Real.log (Real.log y)) := by
    exact Real.exp_le_exp.mpr hexp
  rw [Real.exp_log hprod_pos] at hexp2
  have hrewrite : Real.exp ((0.6 : ℝ) * Real.log (Real.log 1024) + (-(0.6 : ℝ)) * Real.log (Real.log y))
      = Real.exp ((0.6 : ℝ) * Real.log (Real.log 1024)) * (Real.log y) ^ (-(0.6 : ℝ)) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hlogy]
    congr 1
    ring
  rwa [hrewrite] at hexp2

/-! ## Totients of primorials -/

lemma totient_primorial_ratio (y : ℕ) :
    (Nat.totient (primorial y) : ℝ) / (primorial y : ℝ)
      = ∏ p ∈ Nat.primesLE y, (1 - 1/(p:ℝ)) := by
  have hn : primorial y ≠ 0 := primorial_ne_zero y
  have hprod : ∏ p ∈ Nat.primesLE y, p = primorial y := (primorial_eq_prod_primesLE y).symm
  have htot := Nat.totient_eq_div_primeFactors_mul (primorial y)
  rw [primeFactors_primorial, hprod] at htot
  have hnn : primorial y / primorial y = 1 := Nat.div_self (primorial_pos y)
  rw [hnn, one_mul] at htot
  have htot' : Nat.totient (primorial y) = ∏ p ∈ Nat.primesLE y, (p - 1) := htot
  rw [htot']
  have hcast : ((∏ p ∈ Nat.primesLE y, (p - 1) : ℕ) : ℝ)
      = ∏ p ∈ Nat.primesLE y, ((p:ℝ) - 1) := by
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primesLE hp).one_lt.le
    rw [Nat.cast_sub hp1]
    norm_num
  rw [hcast]
  have hprodR : (primorial y : ℝ) = ∏ p ∈ Nat.primesLE y, (p:ℝ) := by
    rw [← hprod]; push_cast; rfl
  rw [hprodR, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero
  field_simp

/-! ## Eventual logarithmic comparisons -/

lemma eventually_log_le_rpow (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hxr : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) r
  have hx' : |Real.log x| ≤ 1 * |x ^ r| := by simpa using hx
  rw [abs_of_nonneg hlog, abs_of_nonneg hxr] at hx'
  linarith

lemma eventually_loglog_le_rpow (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ x ^ r := by
  have hs : (0:ℝ) < r/2 := by linarith
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (r/2) := eventually_log_le_rpow (r/2) hs
  have h2 : ∀ᶠ x : ℝ in atTop, (r/2) ≤ x ^ (r/2) := by
    have ht : Tendsto (fun x : ℝ => x ^ (r/2)) atTop atTop := tendsto_rpow_atTop hs
    exact (Filter.tendsto_atTop.mp ht) (r/2)
  have h3 : ∀ᶠ x : ℝ in atTop, (1:ℝ) ≤ x := Filter.eventually_ge_atTop 1
  have h4 : ∀ᶠ x : ℝ in atTop, (2:ℝ) ≤ x := Filter.eventually_ge_atTop 2
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hxlog_pos : 0 < x ^ (r/2) := Real.rpow_pos_of_pos (by linarith) _
  have hlog_le : Real.log (Real.log x) ≤ Real.log (x ^ (r/2)) := by
    apply Real.log_le_log hlogx hx1
  rw [Real.log_rpow (by linarith)] at hlog_le
  have hmul : (r/2) * Real.log x ≤ (r/2) * x ^ (r/2) := by
    apply mul_le_mul_of_nonneg_left hx1 (le_of_lt hs)
  have hbound : (r/2) * x ^ (r/2) ≤ x ^ r := by
    have hxhalf : x ^ (r/2) * x ^ (r/2) = x ^ r := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    nlinarith [hxhalf, hx2, hxlog_pos]
  linarith

lemma eventually_nat_log_ge (A : ℝ) : ∀ᶠ H : ℕ in atTop, A ≤ Real.log (H:ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (Filter.tendsto_atTop.mp ht) A

lemma eventually_nat_loglog_ge (A : ℝ) :
    ∀ᶠ H : ℕ in atTop, A ≤ Real.log (Real.log (H:ℝ)) := by
  have hlog_ge : ∀ᶠ H : ℕ in atTop, Real.exp A ≤ Real.log (H:ℝ) :=
    eventually_nat_log_ge (Real.exp A)
  filter_upwards [hlog_ge] with H hH
  have := Real.log_le_log (Real.exp_pos A) hH
  rwa [Real.log_exp] at this

/-! ## Interval bound from `Nat.primeCounting_add_le` -/

lemma interval_bound_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ p : ℕ,
      ((Nat.primeCounting (p + H) : ℝ) - Nat.primeCounting p)
        ≤ C * (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6:ℝ) := by
  let C_prod : ℝ := Real.exp ((0.6 : ℝ) * Real.log (Real.log 1024))
  let C : ℝ := 8 * C0 + 8 * C_prod + 8
  have hC_prod_pos : 0 < C_prod := Real.exp_pos _
  have hCpos : 0 < C := by
    have h0 : 0 < C0 := C0_pos
    positivity
  refine ⟨C, hCpos, ?_⟩
  have hloglog_big : ∀ᶠ H : ℕ in atTop, (200 : ℝ) ≤ Real.log (Real.log (H:ℝ)) :=
    eventually_nat_loglog_ge 200
  have hlog_big : ∀ᶠ H : ℕ in atTop,
      (2000 * (20 * Real.log 4) + 100 : ℝ) ≤ Real.log (H:ℝ) :=
    eventually_nat_log_ge _
  have hll_ev : ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ x ^ (1/40 : ℝ) :=
    eventually_loglog_le_rpow (1/40) (by norm_num)
  have hloglog_le_rpow : ∀ᶠ H : ℕ in atTop,
      Real.log (Real.log (H:ℝ)) ≤ (H:ℝ) ^ (1/40 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually hll_ev
  filter_upwards [hloglog_big, hlog_big, hloglog_le_rpow,
      Filter.eventually_ge_atTop (16 : ℕ)] with H hll_big hlog_big hll_le hH16
  intro p
  have hHreal : (16 : ℝ) ≤ H := by exact_mod_cast hH16
  have hHpos : (0 : ℝ) < H := by linarith
  have hlogHpos : 0 < Real.log (H:ℝ) := Real.log_pos (by linarith)
  have hll_pos : 0 < Real.log (Real.log (H:ℝ)) := by linarith
  let y : ℕ := Nat.floor (Real.log (H:ℝ) / (20 * Real.log 4))
  have hden4 : (0 : ℝ) < 20 * Real.log 4 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 4)
    positivity
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hy_le : (y : ℝ) ≤ Real.log (H:ℝ) / (20 * Real.log 4) :=
    Nat.floor_le (by positivity)
  have hy_ge_1024 : 1024 ≤ y := by
    apply Nat.le_floor
    rw [le_div_iff₀ hden4]
    have hconst_lt : (1024 : ℝ) * (20 * Real.log 4) ≤ 2000 * (20 * Real.log 4) + 100 := by
      nlinarith [hden4]
    exact le_trans hconst_lt hlog_big
  have hy_ge_half : Real.log (H:ℝ) / (40 * Real.log 4) ≤ (y : ℝ) := by
    have ha2 : (2 : ℝ) ≤ Real.log (H:ℝ) / (20 * Real.log 4) := by
      rw [le_div_iff₀ hden4]; nlinarith
    have hlt := Nat.lt_floor_add_one (Real.log (H:ℝ) / (20 * Real.log 4))
    have : Real.log (H:ℝ) / (20 * Real.log 4) - 1 ≤ (y : ℝ) := by linarith
    have hhalf : Real.log (H:ℝ) / (40 * Real.log 4)
        = (Real.log (H:ℝ) / (20 * Real.log 4)) / 2 := by ring
    rw [hhalf]
    linarith
  have hlogy_ge : (0.5 : ℝ) * Real.log (Real.log (H:ℝ)) ≤ Real.log (y:ℝ) := by
    have hargpos : (0 : ℝ) < Real.log (H:ℝ) / (40 * Real.log 4) := by positivity
    have hle := Real.log_le_log hargpos hy_ge_half
    have hrewrite : Real.log (Real.log (H:ℝ) / (40 * Real.log 4))
        = Real.log (Real.log (H:ℝ)) - Real.log (40 * Real.log 4) := by
      rw [Real.log_div hlogHpos.ne' (by positivity : (40 * Real.log 4 : ℝ) ≠ 0)]
    rw [hrewrite] at hle
    have hlog4_le : Real.log 4 ≤ 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.log_pow]
        norm_num
      rw [h4]
      linarith [Real.log_two_lt_d9]
    have hlog40 : Real.log (40 * Real.log 4) ≤ 100 := by
      have hpos40 : (0:ℝ) < 40 * Real.log 4 := by positivity
      have := Real.log_le_sub_one_of_pos hpos40
      nlinarith
    have hconst : Real.log (40 * Real.log 4) ≤ 0.5 * Real.log (Real.log (H:ℝ)) := by
      linarith [hll_big]
    linarith
  have hlogy_pos : 0 < Real.log (y:ℝ) := by nlinarith [hlogy_ge, hll_big]
  -- primorial bound
  have htheta := Chebyshev.theta_le_log4_mul_x (x := (y:ℝ)) (by positivity)
  have htheta_eq : Chebyshev.theta (y:ℝ) = Real.log (primorial y) := by
    have h := Chebyshev.theta_eq_log_primorial (x := (y:ℝ))
    simpa using h
  rw [htheta_eq] at htheta
  have hlogprim_le : Real.log (primorial y) ≤ (1/20 : ℝ) * Real.log (H:ℝ) := by
    have hmul : Real.log 4 * (y:ℝ) ≤ Real.log 4 * (Real.log (H:ℝ) / (20 * Real.log 4)) :=
      mul_le_mul_of_nonneg_left hy_le (le_of_lt hlog4pos)
    have hsimp : Real.log 4 * (Real.log (H:ℝ) / (20 * Real.log 4))
        = Real.log (H:ℝ) / 20 := by
      field_simp [hlog4pos.ne']
    linarith
  have hprim_pos : (0 : ℝ) < primorial y := by exact_mod_cast primorial_pos y
  have hprim_le : (primorial y : ℝ) ≤ (H:ℝ) ^ (1/20 : ℝ) := by
    have h1 := (Real.log_le_iff_le_exp hprim_pos).mp hlogprim_le
    rw [Real.rpow_def_of_pos hHpos]
    convert h1 using 2
    ring
  -- rpow bound on loglog
  have hll_nonneg : 0 ≤ Real.log (Real.log (H:ℝ)) := le_of_lt hll_pos
  have hll_pow_le : (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) ≤ (H:ℝ) ^ (1/20 : ℝ) := by
    have h1 := Real.rpow_le_rpow hll_nonneg hll_le (by norm_num : (0:ℝ) ≤ 0.6)
    have h2 : ((H:ℝ) ^ (1/40 : ℝ)) ^ (0.6 : ℝ) = (H:ℝ) ^ ((1/40 : ℝ) * 0.6) := by
      rw [Real.rpow_mul hHpos.le]
    rw [h2] at h1
    have h3 : (H:ℝ) ^ ((1/40 : ℝ) * 0.6) ≤ (H:ℝ) ^ (1/20 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ H)
      norm_num
    exact h1.trans h3
  have hdenom_pos : 0 < (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) :=
    Real.rpow_pos_of_pos hll_pos _
  -- main split
  by_cases hp : primorial y ≤ p
  · -- large p: use primeCounting_add_le
    have hpi := Nat.primeCounting_add_le (a := primorial y) (k := p) (n := H)
      (primorial_ne_zero y) hp
    have h1 : (Nat.primeCounting (p + H) : ℝ)
        ≤ (Nat.primeCounting p : ℝ)
          + ((primorial y).totient : ℝ) * (((H / primorial y : ℕ) : ℝ) + 1) := by
      exact_mod_cast hpi
    have hdivle : ((H / primorial y : ℕ) : ℝ) ≤ (H:ℝ) / (primorial y : ℝ) :=
      Nat.cast_div_le
    have htot_nonneg : 0 ≤ ((primorial y).totient : ℝ) := by positivity
    have h2 : ((primorial y).totient : ℝ) * (((H / primorial y : ℕ) : ℝ) + 1)
        ≤ ((primorial y).totient : ℝ) * ((H:ℝ) / (primorial y : ℝ) + 1) := by
      gcongr
    have hgap : (Nat.primeCounting (p + H) : ℝ) - Nat.primeCounting p
        ≤ ((primorial y).totient : ℝ) * ((H:ℝ) / (primorial y : ℝ) + 1) := by
      have h2' : (Nat.primeCounting p : ℝ)
            + ((primorial y).totient : ℝ) * (((H / primorial y : ℕ) : ℝ) + 1)
          ≤ (Nat.primeCounting p : ℝ)
            + ((primorial y).totient : ℝ) * ((H:ℝ) / (primorial y : ℝ) + 1) := by
        linarith
      linarith [h1, h2']
    have hratio := totient_primorial_ratio y
    have hprod := prod_bound y hy_ge_1024
    have hratio_le : ((primorial y).totient : ℝ) / (primorial y : ℝ)
        ≤ C_prod * (Real.log (y:ℝ)) ^ (-(0.6 : ℝ)) := by
      rw [hratio]
      exact hprod
    have htot_le : ((primorial y).totient : ℝ) ≤ (primorial y : ℝ) := by
      exact_mod_cast Nat.totient_le (primorial y)
    -- bound (log y)^(-0.6)
    have hbase_pos : 0 < (0.5 : ℝ) * Real.log (Real.log (H:ℝ)) := by linarith
    have hpow_le : ((0.5 : ℝ) * Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)
        ≤ (Real.log (y:ℝ)) ^ (0.6 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hbase_pos) hlogy_ge (by norm_num)
    have hinv : (Real.log (y:ℝ)) ^ (-(0.6 : ℝ))
        ≤ ((0.5 : ℝ) * Real.log (Real.log (H:ℝ))) ^ (-(0.6 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogy_pos), Real.rpow_neg (le_of_lt hbase_pos)]
      rw [inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hbase_pos (0.6:ℝ)) hpow_le
    have hhalf_rewrite : ((0.5 : ℝ) * Real.log (Real.log (H:ℝ))) ^ (-(0.6 : ℝ))
        = (2:ℝ) ^ (0.6 : ℝ) * (Real.log (Real.log (H:ℝ))) ^ (-(0.6 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (le_of_lt hll_pos)]
      rw [show (0.5 : ℝ) ^ (-(0.6:ℝ)) = (2:ℝ) ^ (0.6:ℝ) by
        have h2 : (0.5 : ℝ) = (2:ℝ) ^ (-1 : ℝ) := by norm_num [Real.rpow_neg]
        rw [h2, ← Real.rpow_mul (by norm_num)]; congr 1; ring]
    have hratio_le2 : ((primorial y).totient : ℝ) / (primorial y : ℝ)
        ≤ C_prod * (2:ℝ) ^ (0.6 : ℝ) * (Real.log (Real.log (H:ℝ))) ^ (-(0.6 : ℝ)) := by
      calc ((primorial y).totient : ℝ) / (primorial y : ℝ)
          ≤ C_prod * (Real.log (y:ℝ)) ^ (-(0.6 : ℝ)) := hratio_le
        _ ≤ C_prod * ((0.5 : ℝ) * Real.log (Real.log (H:ℝ))) ^ (-(0.6 : ℝ)) := by
            gcongr
        _ = C_prod * ((2:ℝ) ^ (0.6 : ℝ) * (Real.log (Real.log (H:ℝ))) ^ (-(0.6 : ℝ))) := by
            rw [hhalf_rewrite]
        _ = C_prod * (2:ℝ) ^ (0.6 : ℝ) * (Real.log (Real.log (H:ℝ))) ^ (-(0.6 : ℝ)) := by ring
    -- rewrite with positive rpow denominator
    have hinv_eq : (Real.log (Real.log (H:ℝ))) ^ (-(0.6 : ℝ))
        = 1 / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by
      rw [Real.rpow_neg hll_nonneg, one_div]
    have hmain_bound : (H:ℝ) * (((primorial y).totient : ℝ) / (primorial y : ℝ))
        + ((primorial y).totient : ℝ)
        ≤ ((C_prod * (2:ℝ) ^ (0.6 : ℝ)) + 1)
            * ((H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)) := by
      have hterm1 : (H:ℝ) * (((primorial y).totient : ℝ) / (primorial y : ℝ))
          ≤ (H:ℝ) * (C_prod * (2:ℝ) ^ (0.6 : ℝ)
              * (1 / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hHpos.le
        simpa [hinv_eq] using hratio_le2
      have hterm2 : ((primorial y).totient : ℝ)
          ≤ (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by
        have h1 : ((primorial y).totient : ℝ) ≤ (primorial y : ℝ) := htot_le
        have h2 : (primorial y : ℝ) ≤ (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by
          have hmul : (primorial y : ℝ) * (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) ≤ (H:ℝ) := by
            have hprod_le : (primorial y : ℝ) * (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)
                ≤ (H:ℝ) ^ (1/20 : ℝ) * (H:ℝ) ^ (1/20 : ℝ) :=
              mul_le_mul hprim_le hll_pow_le (le_of_lt (Real.rpow_pos_of_pos hll_pos _)) (le_of_lt (Real.rpow_pos_of_pos hHpos _))
            have hpow : (H:ℝ) ^ (1/20 : ℝ) * (H:ℝ) ^ (1/20 : ℝ) = (H:ℝ) ^ (1/10 : ℝ) := by
              rw [← Real.rpow_add hHpos]; norm_num
            have hleH : (H:ℝ) ^ (1/10 : ℝ) ≤ (H:ℝ) := by
              have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ H) (by norm_num : (1/10 : ℝ) ≤ 1)
              simpa using this
            linarith
          exact (le_div_iff₀ hdenom_pos).mpr hmul
        exact h1.trans h2
      have hsum := add_le_add hterm1 hterm2
      have hrew : (H:ℝ) * (C_prod * (2:ℝ) ^ (0.6 : ℝ)
              * (1 / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)))
            + (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)
          = ((C_prod * (2:ℝ) ^ (0.6 : ℝ)) + 1)
              * ((H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)) := by
        field_simp [hdenom_pos.ne']
      linarith [hsum, hrew]
    have hgap' : ((Nat.primeCounting (p + H) : ℝ) - Nat.primeCounting p)
        ≤ (H:ℝ) * (((primorial y).totient : ℝ) / (primorial y : ℝ))
            + ((primorial y).totient : ℝ) := by
      have heq : ((primorial y).totient : ℝ) * ((H:ℝ) / (primorial y : ℝ) + 1)
          = (H:ℝ) * (((primorial y).totient : ℝ) / (primorial y : ℝ))
              + ((primorial y).totient : ℝ) := by
        field_simp [hprim_pos.ne']
      rw [heq] at hgap
      exact hgap
    have hcoef : C_prod * (2:ℝ) ^ (0.6 : ℝ) + 1 ≤ C := by
      have h2pow : (2:ℝ) ^ (0.6 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by norm_num : (0.6 : ℝ) ≤ 1)
        simpa using this
      have hC_def : C = 8 * C0 + 8 * C_prod + 8 := rfl
      have hC0p : 0 < C0 := C0_pos
      nlinarith [h2pow, hC_prod_pos, hC0p]
    have hfin : ((C_prod * (2:ℝ) ^ (0.6 : ℝ)) + 1)
          * ((H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ))
        ≤ C * (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by
      have hposfac : 0 ≤ (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right hcoef hposfac
      calc ((C_prod * (2:ℝ) ^ (0.6 : ℝ)) + 1)
            * ((H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ))
          ≤ C * ((H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)) := this
        _ = C * (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by ring
    linarith [hgap', hmain_bound, hfin]
  · -- small p: use Chebyshev
    have ha_le_H : (primorial y : ℝ) ≤ (H:ℝ) := by
      have h1 := hprim_le
      have h2 : (H:ℝ) ^ (1/20 : ℝ) ≤ (H:ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ H)
          (by norm_num : (1/20 : ℝ) ≤ 1)
        simpa using this
      linarith
    have hp_le_a : (p:ℝ) < (primorial y : ℝ) := by
      have : p < primorial y := lt_of_not_ge hp
      exact_mod_cast this
    have hp_le_H : (p:ℝ) ≤ (H:ℝ) := by linarith
    have hpadd : p + H ≤ 2 * H := by
      have hp' : p ≤ H := by exact_mod_cast hp_le_H
      omega
    have hmono : Nat.primeCounting (p + H) ≤ Nat.primeCounting (2 * H) :=
      Nat.monotone_primeCounting hpadd
    have h2H16 : 16 ≤ 2 * H := by omega
    have hcheb := primeCounting_le (2 * H) h2H16
    have hlog2H_pos : 0 < Real.log ((2 * H : ℕ) : ℝ) := by
      apply Real.log_pos
      have : (16 : ℝ) ≤ (2 * H : ℕ) := by exact_mod_cast h2H16
      linarith
    have hll_pow_le_log2H : (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)
        ≤ Real.log ((2 * H : ℕ) : ℝ) := by
      have hloglog_le_logH : Real.log (Real.log (H:ℝ)) ≤ Real.log (H:ℝ) := by
        have ht : (1:ℝ) ≤ Real.log (H:ℝ) := by linarith [hlog_big]
        have h1 := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < Real.log (H:ℝ))
        linarith
      have hpow_le : (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)
          ≤ Real.log (Real.log (H:ℝ)) := by
        have hbase1 : (1:ℝ) ≤ Real.log (Real.log (H:ℝ)) := by linarith [hll_big]
        have := Real.rpow_le_rpow_of_exponent_le hbase1 (by norm_num : (0.6 : ℝ) ≤ 1)
        simpa using this
      have hcast2 : ((2 * H : ℕ) : ℝ) = 2 * (H:ℝ) := by push_cast; ring
      rw [hcast2]
      have hlog2H_ge : Real.log (H:ℝ) ≤ Real.log (2 * (H:ℝ)) := by
        apply Real.log_le_log hHpos
        linarith
      linarith
    have hgap_le : ((Nat.primeCounting (p + H) : ℝ) - Nat.primeCounting p)
        ≤ C * (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by
      have hgap_ub : (Nat.primeCounting (p + H) : ℝ) - Nat.primeCounting p
          ≤ (Nat.primeCounting (2 * H) : ℝ) := by
        have : (Nat.primeCounting p : ℝ) ≥ 0 := by positivity
        have := hmono
        have hcast : (Nat.primeCounting (p + H) : ℝ) ≤ (Nat.primeCounting (2 * H) : ℝ) := by exact_mod_cast this
        linarith
      have hcheb_le : (Nat.primeCounting (2 * H) : ℝ)
          ≤ 2 * C0 * (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by
        have hcast2 : ((2 * H : ℕ) : ℝ) = 2 * (H:ℝ) := by push_cast; ring
        have hden_pos : 0 < (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := hdenom_pos
        have h1 : C0 * ((2 * H : ℕ) : ℝ) / Real.log ((2 * H : ℕ) : ℝ)
            ≤ C0 * (2 * (H:ℝ)) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by
          rw [hcast2]
          have hlogpos2 : 0 < Real.log (2 * (H:ℝ)) := by rw [← hcast2]; exact hlog2H_pos
          have hle : (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) ≤ Real.log (2 * (H:ℝ)) := by
            rw [← hcast2]; exact hll_pow_le_log2H
          have hC0nonneg : 0 ≤ C0 := le_of_lt C0_pos
          have hmul : C0 * (2 * (H:ℝ)) * (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)
              ≤ C0 * (2 * (H:ℝ)) * Real.log (2 * (H:ℝ)) := by
            apply mul_le_mul_of_nonneg_left hle
            positivity
          rw [div_le_div_iff₀ hlogpos2 hden_pos]
          -- (C0*(2H))/log2H ≤ (C0*(2H))/den ↔ (C0*2H)*den ≤ (C0*2H)*log
          nlinarith [hmul]
        have h2 : C0 * (2 * (H:ℝ)) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)
            = 2 * C0 * (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by ring
        linarith [hcheb, h1, h2]
      have hcoef2 : 2 * C0 ≤ C := by
        have hC_def : C = 8 * C0 + 8 * C_prod + 8 := rfl
        have hC0p : 0 < C0 := C0_pos
        nlinarith [hC_prod_pos, hC0p]
      have hfac : 0 ≤ (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right hcoef2 hfac
      have heq : C * ((H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ))
          = C * (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ) := by rw [mul_div_assoc]
      have hre1 : 2 * C0 * (H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)
          = 2 * C0 * ((H:ℝ) / (Real.log (Real.log (H:ℝ))) ^ (0.6 : ℝ)) := by
        rw [mul_div_assoc]
      linarith [hgap_ub, hcheb_le, hre1, this, heq]
    exact hgap_le

lemma sum_log_inv_pow_two (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (2^m), (1:ℝ) / (Real.log ((k:ℝ)+2))^c
        ≤ C * ((2^m : ℕ) : ℝ) / (Real.log ((2^m : ℕ):ℝ))^c := by
  let C : ℝ := max 1 ((2:ℝ)^c / (2 - (2:ℝ)^c))
  have h2c_pos : 0 < (2:ℝ)^c := Real.rpow_pos_of_pos (by norm_num) c
  have h2c_lt2 : (2:ℝ)^c < 2 := by
    have h := (Real.rpow_lt_rpow_left_iff (x:=(2:ℝ)) (by norm_num : (1:ℝ)<2)).mpr hc1
    simpa using h
  have hdenom_pos : 0 < 2 - (2:ℝ)^c := by linarith
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_left _ _)
  have hCge : (2:ℝ)^c / (2 - (2:ℝ)^c) ≤ C := le_max_right _ _
  have hCineq : ((C + 1) * (2:ℝ)^c) ≤ 2 * C := by
    have h1 : (2:ℝ)^c ≤ C * (2 - (2:ℝ)^c) := by
      have := mul_le_mul_of_nonneg_right hCge hdenom_pos.le
      rw [div_mul_cancel₀ _ hdenom_pos.ne'] at this
      exact this
    nlinarith
  refine ⟨C, hCpos, ?_⟩
  have base : ∑ k ∈ Finset.range (2^1), (1:ℝ) / (Real.log ((k:ℝ)+2))^c
      ≤ C * ((2^1 : ℕ) : ℝ) / (Real.log ((2^1 : ℕ):ℝ))^c := by
    have hlog2pos : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have hlog3pos : 0 < Real.log (3:ℝ) := Real.log_pos (by norm_num)
    have hlog2_le_log3 : Real.log (2:ℝ) ≤ Real.log (3:ℝ) := by
      apply Real.log_le_log <;> norm_num
    have hsum2 : ∑ k ∈ Finset.range (2^1), (1:ℝ) / (Real.log ((k:ℝ)+2))^c
        = 1 / (Real.log (2:ℝ))^c + 1 / (Real.log (3:ℝ))^c := by
      rw [show (2:ℕ)^1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    have hle3 : (1:ℝ) / (Real.log (3:ℝ))^c ≤ 1 / (Real.log (2:ℝ))^c :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog2pos c)
        (Real.rpow_le_rpow (le_of_lt hlog2pos) hlog2_le_log3 (le_of_lt hc))
    rw [hsum2]
    have hlog : Real.log ((2^1 : ℕ):ℝ) = Real.log (2:ℝ) := by norm_num
    rw [hlog]
    have hC1 : (1:ℝ) ≤ C := le_max_left _ _
    have hpos2 : 0 < (Real.log (2:ℝ))^c := Real.rpow_pos_of_pos hlog2pos c
    have h1 : 1 / (Real.log (2:ℝ))^c + 1 / (Real.log (3:ℝ))^c
        ≤ 2 * (1 / (Real.log (2:ℝ))^c) := by linarith
    have h2 : 2 * (1 / (Real.log (2:ℝ))^c)
        ≤ C * ((2^1 : ℕ):ℝ) / (Real.log (2:ℝ))^c := by
      have hcast : ((2^1 : ℕ):ℝ) = 2 := by norm_num
      rw [hcast]
      have hmul : (1:ℝ) ≤ C := hC1
      have : 2 * (1 / (Real.log (2:ℝ))^c) = 2 / (Real.log (2:ℝ))^c := by field_simp
      rw [this]
      have h3 : 2 / (Real.log (2:ℝ))^c ≤ C * 2 / (Real.log (2:ℝ))^c := by
        apply div_le_div_of_nonneg_right _ hpos2.le
        nlinarith
      exact h3
    linarith
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
      have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1pos : (0:ℝ) < (n:ℝ) + 1 := by linarith
      have ha_pos : (0:ℝ) < ((2^n : ℕ):ℝ) := by positivity
      have hlog2pos : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
      have hlog_a : Real.log ((2^n : ℕ):ℝ) = (n:ℝ) * Real.log 2 := by
        have hcast : ((2^n : ℕ):ℝ) = (2:ℝ)^n := by push_cast; ring
        rw [hcast, Real.log_pow]
      have hlog_a_pos : 0 < Real.log ((2^n : ℕ):ℝ) := by
        rw [hlog_a]; positivity
      have hsplit : ∑ k ∈ Finset.range (2^(n+1)), (1:ℝ) / (Real.log ((k:ℝ)+2))^c
          = ∑ k ∈ Finset.range (2^n), (1:ℝ) / (Real.log ((k:ℝ)+2))^c
            + ∑ k ∈ Finset.range (2^n), (1:ℝ) / (Real.log ((((2^n) + k : ℕ):ℝ)+2))^c := by
        have hpow : (2:ℕ)^(n+1) = 2^n + 2^n := by
          rw [pow_succ]; omega
        rw [hpow, Finset.sum_range_add]
      have hsec : ∑ k ∈ Finset.range (2^n), (1:ℝ) / (Real.log ((((2^n) + k : ℕ):ℝ)+2))^c
          ≤ ((2^n : ℕ):ℝ) * (1 / (Real.log ((2^n : ℕ):ℝ))^c) := by
        have hterm : ∀ k ∈ Finset.range (2^n),
            (1:ℝ) / (Real.log ((((2^n) + k : ℕ):ℝ)+2))^c
              ≤ 1 / (Real.log ((2^n : ℕ):ℝ))^c := by
          intro k hk
          have hklt : k < 2^n := Finset.mem_range.mp hk
          have harg : ((2^n : ℕ):ℝ) ≤ (((2^n) + k : ℕ):ℝ) + 2 := by
            have hnat : (2^n : ℕ) ≤ (2^n) + k + 2 := by omega
            exact_mod_cast hnat
          have hlogle : Real.log ((2^n : ℕ):ℝ) ≤ Real.log ((((2^n) + k : ℕ):ℝ)+2) :=
            Real.log_le_log ha_pos harg
          have hpowle := Real.rpow_le_rpow (le_of_lt hlog_a_pos) hlogle (le_of_lt hc)
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog_a_pos c) hpowle
        calc ∑ k ∈ Finset.range (2^n), (1:ℝ) / (Real.log ((((2^n) + k : ℕ):ℝ)+2))^c
            ≤ ∑ k ∈ Finset.range (2^n), (1 / (Real.log ((2^n : ℕ):ℝ))^c) :=
              Finset.sum_le_sum hterm
          _ = ((2^n : ℕ):ℝ) * (1 / (Real.log ((2^n : ℕ):ℝ))^c) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      have hratio : ((n:ℝ)+1)^c ≤ (2:ℝ)^c * (n:ℝ)^c := by
        have hle : (n:ℝ)+1 ≤ 2*(n:ℝ) := by
          have : (1:ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (n:ℝ)+1) hle (le_of_lt hc)
        rwa [Real.mul_rpow (by norm_num) (by positivity : (0:ℝ) ≤ (n:ℝ))] at h
      have hkey : ((C + 1) * ((n:ℝ)+1)^c) ≤ 2 * C * (n:ℝ)^c := by
        have h1 : (C + 1) * ((n:ℝ)+1)^c ≤ (C + 1) * ((2:ℝ)^c * (n:ℝ)^c) :=
          mul_le_mul_of_nonneg_left hratio (by linarith)
        have h2 := mul_le_mul_of_nonneg_right hCineq (Real.rpow_nonneg hnpos.le c)
        nlinarith [h1, h2]
      have hstep : (C * ((2^n : ℕ):ℝ) / (Real.log ((2^n : ℕ):ℝ))^c)
            + ((2^n : ℕ):ℝ) * (1 / (Real.log ((2^n : ℕ):ℝ))^c)
          ≤ C * ((2^(n+1) : ℕ):ℝ) / (Real.log ((2^(n+1) : ℕ):ℝ))^c := by
        have hlogb : Real.log ((2^(n+1) : ℕ):ℝ) = ((n:ℝ)+1) * Real.log 2 := by
          have hcast : ((2^(n+1) : ℕ):ℝ) = (2:ℝ)^(n+1) := by push_cast; ring
          rw [hcast, Real.log_pow]; push_cast; ring
        have hcastb : ((2^(n+1) : ℕ):ℝ) = 2 * ((2^n : ℕ):ℝ) := by
          have hcast : ((2^(n+1) : ℕ):ℝ) = (2:ℝ)^(n+1) := by push_cast; ring
          have hcast2 : ((2^n : ℕ):ℝ) = (2:ℝ)^n := by push_cast; ring
          rw [hcast, hcast2, pow_succ]; ring
        rw [hlog_a, hlogb, hcastb]
        rw [Real.mul_rpow (le_of_lt hnpos) (le_of_lt hlog2pos),
            Real.mul_rpow (le_of_lt hn1pos) (le_of_lt hlog2pos)]
        have hlog2c_pos : 0 < (Real.log 2)^c := Real.rpow_pos_of_pos hlog2pos c
        have hnc_pos : 0 < (n:ℝ)^c := Real.rpow_pos_of_pos hnpos c
        have hn1c_pos : 0 < ((n:ℝ)+1)^c := Real.rpow_pos_of_pos hn1pos c
        have hkey' := mul_le_mul_of_nonneg_left hkey ha_pos.le
        have hden1 : (n:ℝ)^c * (Real.log 2)^c ≠ 0 := by positivity
        have hden2 : ((n:ℝ)+1)^c * (Real.log 2)^c ≠ 0 := by positivity
        have hden3 : (n:ℝ)^c ≠ 0 := ne_of_gt hnc_pos
        have hden4 : ((n:ℝ)+1)^c ≠ 0 := ne_of_gt hn1c_pos
        have hden5 : (Real.log 2)^c ≠ 0 := ne_of_gt hlog2c_pos
        field_simp [hden1, hden2, hden3, hden4, hden5, ha_pos.ne']
        nlinarith [hkey', ha_pos]
      calc ∑ k ∈ Finset.range (2^(n+1)), (1:ℝ) / (Real.log ((k:ℝ)+2))^c
          = ∑ k ∈ Finset.range (2^n), (1:ℝ) / (Real.log ((k:ℝ)+2))^c
            + ∑ k ∈ Finset.range (2^n), (1:ℝ) / (Real.log ((((2^n) + k : ℕ):ℝ)+2))^c := hsplit
        _ ≤ C * ((2^n : ℕ):ℝ) / (Real.log ((2^n : ℕ):ℝ))^c
              + ((2^n : ℕ):ℝ) * (1 / (Real.log ((2^n : ℕ):ℝ))^c) := add_le_add ih hsec
        _ ≤ C * ((2^(n+1) : ℕ):ℝ) / (Real.log ((2^(n+1) : ℕ):ℝ))^c := hstep

lemma sum_log_inv_le (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 2 ≤ J →
      ∑ k ∈ Finset.range J, (1:ℝ) / (Real.log ((k:ℝ)+2))^c
        ≤ C * (J:ℝ) / (Real.log (J:ℝ))^c := by
  obtain ⟨C0, hC0pos, hC0⟩ := sum_log_inv_pow_two c hc hc1
  refine ⟨2 * C0, by positivity, ?_⟩
  intro J hJ
  have hJne : J ≠ 0 := by omega
  let m := Nat.log 2 J + 1
  have hm1 : 1 ≤ m := by omega
  have hlt : J < 2^m := by
    have := Nat.lt_pow_succ_log_self (b:=2) (by norm_num : 1 < 2) J
    simpa [m] using this
  have hpow_le : 2^m ≤ 2 * J := by
    have h1 : 2 ^ (Nat.log 2 J) ≤ J := Nat.pow_log_le_self 2 hJne
    have h2 : 2^m = 2 * 2^(Nat.log 2 J) := by
      unfold m; rw [pow_succ]; ring
    omega
  have hsub : Finset.range J ⊆ Finset.range (2^m) := by
    intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  have hnonneg : ∀ k ∈ Finset.range (2^m), 0 ≤ (1:ℝ) / (Real.log ((k:ℝ)+2))^c := by
    intro k hk
    apply div_nonneg (by norm_num)
    apply Real.rpow_nonneg
    apply Real.log_nonneg
    have hk0 : (0:ℝ) ≤ k := by positivity
    linarith
  have hsum_le : ∑ k ∈ Finset.range J, (1:ℝ) / (Real.log ((k:ℝ)+2))^c
      ≤ ∑ k ∈ Finset.range (2^m), (1:ℝ) / (Real.log ((k:ℝ)+2))^c :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk1 hk2 => hnonneg k hk1)
  have hbound := hC0 m hm1
  have hlogpos : 0 < Real.log (J:ℝ) := Real.log_pos (by exact_mod_cast hJ)
  have hlogpos2 : 0 < Real.log ((2^m : ℕ):ℝ) := by
    apply Real.log_pos
    have : (2:ℝ) ≤ ((2^m : ℕ):ℝ) := by
      have h2m : (2:ℕ) ≤ 2^m := by
        have : 1 ≤ m := hm1
        calc (2:ℕ) = 2^1 := by norm_num
          _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) this
      exact_mod_cast h2m
    linarith
  have hlogJ_le : Real.log (J:ℝ) ≤ Real.log ((2^m : ℕ):ℝ) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < J))
    have : (J:ℝ) ≤ ((2^m : ℕ):ℝ) := by exact_mod_cast hlt.le
    exact this
  have hpow_leR : ((2^m : ℕ):ℝ) ≤ 2 * (J:ℝ) := by exact_mod_cast hpow_le
  have hden_pos : 0 < (Real.log (J:ℝ))^c := Real.rpow_pos_of_pos hlogpos c
  have hden2_pos : 0 < (Real.log ((2^m : ℕ):ℝ))^c := Real.rpow_pos_of_pos hlogpos2 c
  calc ∑ k ∈ Finset.range J, (1:ℝ) / (Real.log ((k:ℝ)+2))^c
      ≤ ∑ k ∈ Finset.range (2^m), (1:ℝ) / (Real.log ((k:ℝ)+2))^c := hsum_le
    _ ≤ C0 * ((2^m : ℕ):ℝ) / (Real.log ((2^m : ℕ):ℝ))^c := hbound
    _ ≤ C0 * (2 * (J:ℝ)) / (Real.log (J:ℝ))^c := by
        have h1 : C0 * ((2^m : ℕ):ℝ) / (Real.log ((2^m : ℕ):ℝ))^c
            ≤ C0 * ((2^m : ℕ):ℝ) / (Real.log (J:ℝ))^c := by
          apply div_le_div_of_nonneg_left
          · positivity
          · exact hden_pos
          · exact Real.rpow_le_rpow (le_of_lt hlogpos) hlogJ_le (le_of_lt hc)
        have h2 : C0 * ((2^m : ℕ):ℝ) / (Real.log (J:ℝ))^c
            ≤ C0 * (2 * (J:ℝ)) / (Real.log (J:ℝ))^c := by
          apply div_le_div_of_nonneg_right _ hden_pos.le
          nlinarith [hC0pos, hpow_leR]
        linarith
    _ = (2 * C0) * (J:ℝ) / (Real.log (J:ℝ))^c := by ring



lemma shell_inv_le (d J : ℕ) (hd : 1 ≤ d) (hdJ : d < 2^J) :
    (1:ℝ)/(d:ℝ) ≤ ∑ k ∈ Finset.range J,
      (if 2^k ≤ d ∧ d < 2^(k+1) then (1:ℝ)/((2^k:ℕ):ℝ) else 0) := by
  let k := Nat.log 2 d
  have hk_le : 2^k ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hk_lt : d < 2^(k+1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hkJ : k < J := by
    by_contra h
    push_neg at h
    have hpow : 2^J ≤ 2^k := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
    omega
  have hmem : k ∈ Finset.range J := Finset.mem_range.mpr hkJ
  have hnonneg : ∀ i ∈ Finset.range J,
      0 ≤ (if 2^i ≤ d ∧ d < 2^(i+1) then (1:ℝ)/((2^i:ℕ):ℝ) else 0) := by
    intro i hi; split_ifs <;> positivity
  have hsingle := Finset.single_le_sum (f := fun i : ℕ =>
      if 2^i ≤ d ∧ d < 2^(i+1) then (1:ℝ)/((2^i:ℕ):ℝ) else 0) hnonneg hmem
  have hterm : (if 2^k ≤ d ∧ d < 2^(k+1) then (1:ℝ)/((2^k:ℕ):ℝ) else 0)
      = 1 / ((2^k:ℕ):ℝ) := by simp [hk_le, hk_lt]
  rw [hterm] at hsingle
  have hcast : ((2^k:ℕ):ℝ) = (2:ℝ)^k := by push_cast; ring
  rw [hcast] at hsingle
  have hle : (1:ℝ)/(d:ℝ) ≤ 1/(2:ℝ)^k := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hk_le
  exact hle.trans hsingle


lemma shell_count_le (x p k : ℕ) :
    (∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
        (if 2^k ≤ q - p ∧ q - p < 2^(k+1) then (1:ℝ) else 0))
      ≤ ((Nat.primeCounting (p + 2^(k+1)) : ℝ) - Nat.primeCounting p) := by
  let H := 2^(k+1)
  let F := (Nat.primesBelow x).filter (fun q => p < q)
  let A := F.filter (fun q => 2^k ≤ q - p ∧ q - p < H)
  have hsum : (∑ q ∈ F, (if 2^k ≤ q - p ∧ q - p < H then (1:ℝ) else 0)) = (A.card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro q hq
    split_ifs <;> simp
  rw [hsum]
  let B := (Nat.primesLE (p + H)) \ (Nat.primesLE p)
  have hsub : A ⊆ B := by
    intro q hq
    simp only [A, F, B, Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primesBelow, Nat.mem_primesLE] at hq ⊢
    rcases hq with ⟨⟨⟨hqx, hqp⟩, hpq⟩, hk1, hk2⟩
    refine ⟨⟨?_, hqp⟩, ?_⟩
    · have hlt : q < p + H := by
        have : q - p < H := hk2
        omega
      omega
    · omega
  have hcard : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hB : B.card = Nat.primeCounting (p + H) - Nat.primeCounting p := by
    have hsubp : Nat.primesLE p ⊆ Nat.primesLE (p + H) := Nat.primesLE_mono (Nat.le_add_right p H)
    rw [show B = (Nat.primesLE (p + H)) \ (Nat.primesLE p) from rfl, Finset.card_sdiff]
    have hinter : Nat.primesLE p ∩ Nat.primesLE (p + H) = Nat.primesLE p :=
      Finset.inter_eq_left.mpr hsubp
    rw [hinter, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hBcast : (B.card : ℝ) = (Nat.primeCounting (p + H) : ℝ) - Nat.primeCounting p := by
    rw [hB]
    have hle : Nat.primeCounting p ≤ Nat.primeCounting (p + H) := Nat.monotone_primeCounting (Nat.le_add_right p H)
    exact Nat.cast_sub hle
  exact hcard.trans_eq hBcast


lemma loglog_two_pow_ge (k : ℕ) (hk : 4 ≤ k) :
    0 < Real.log (Real.log ((2:ℝ)^(k+1))) ∧
    Real.log ((k:ℝ)+2) / 2 ≤ Real.log (Real.log ((2:ℝ)^(k+1))) := by
  have hk4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hlog2_ge : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbase_ge : ((k:ℝ)+1)/2 ≤ ((k:ℝ)+1) * Real.log 2 := by
    have : ((k:ℝ)+1) * (1/2) ≤ ((k:ℝ)+1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (by linarith)
    linarith
  have hbase_pos : (0:ℝ) < ((k:ℝ)+1)/2 := by linarith
  have hsq : (k:ℝ)+2 ≤ (((k:ℝ)+1)/2)^2 := by nlinarith
  have hsqrt_le : Real.sqrt ((k:ℝ)+2) ≤ ((k:ℝ)+1)/2 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
  have hlog_le : Real.log (Real.sqrt ((k:ℝ)+2)) ≤ Real.log (((k:ℝ)+1)/2) :=
    Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
  rw [Real.log_sqrt (by positivity)] at hlog_le
  have hlog_le2 : Real.log (((k:ℝ)+1)/2) ≤ Real.log (((k:ℝ)+1) * Real.log 2) :=
    Real.log_le_log hbase_pos hbase_ge
  have hpowlog : Real.log ((2:ℝ)^(k+1)) = ((k:ℝ)+1) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  rw [hpowlog]
  have hhalf_pos : 0 < Real.log ((k:ℝ)+2) / 2 := by
    apply div_pos (Real.log_pos (by linarith : (1:ℝ) < (k:ℝ)+2)) (by norm_num)
  have hllpos : 0 < Real.log (((k:ℝ)+1) * Real.log 2) :=
    lt_of_lt_of_le hhalf_pos (hlog_le.trans hlog_le2)
  refine ⟨hllpos, ?_⟩
  exact hlog_le.trans hlog_le2


lemma sum_shell_loglog_le :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 2 ≤ J →
      ∑ k ∈ Finset.Ico 4 J, (1:ℝ) / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ)
        ≤ C * (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ) := by
  obtain ⟨C2, hC2pos, hC2⟩ := sum_log_inv_le (0.6:ℝ) (by norm_num) (by norm_num)
  refine ⟨(2:ℝ)^(0.6:ℝ) * C2, by positivity, ?_⟩
  intro J hJ
  have hterm : ∀ k ∈ Finset.Ico 4 J,
      (1:ℝ) / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ)
        ≤ (2:ℝ)^(0.6:ℝ) / (Real.log ((k:ℝ)+2))^(0.6:ℝ) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hk4 : 4 ≤ k := hk.1
    obtain ⟨hllpos, hllge⟩ := loglog_two_pow_ge k hk4
    have hk4r : (4:ℝ) ≤ k := by exact_mod_cast hk4
    have hlogpos : 0 < Real.log ((k:ℝ)+2) := by
      apply Real.log_pos; linarith
    have hden_pos : 0 < (Real.log ((k:ℝ)+2))^(0.6:ℝ) := Real.rpow_pos_of_pos hlogpos _
    have hden_le : (Real.log ((k:ℝ)+2) / 2)^(0.6:ℝ)
        ≤ (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ) :=
      Real.rpow_le_rpow (by positivity) hllge (by norm_num)
    have hdiv : (Real.log ((k:ℝ)+2) / 2)^(0.6:ℝ)
        = (2:ℝ)^(-(0.6:ℝ)) * (Real.log ((k:ℝ)+2))^(0.6:ℝ) := by
      rw [Real.div_rpow (le_of_lt hlogpos) (by norm_num)]
      rw [div_eq_mul_inv, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      ring
    have hden_le2 : (2:ℝ)^(-(0.6:ℝ)) * (Real.log ((k:ℝ)+2))^(0.6:ℝ)
        ≤ (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ) := by
      simpa [hdiv] using hden_le
    have hinv : (1:ℝ) / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ)
        ≤ (1:ℝ) / ((2:ℝ)^(-(0.6:ℝ)) * (Real.log ((k:ℝ)+2))^(0.6:ℝ)) := by
      apply one_div_le_one_div_of_le
      · apply mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hden_pos
      · exact hden_le2
    have hrew : (1:ℝ) / ((2:ℝ)^(-(0.6:ℝ)) * (Real.log ((k:ℝ)+2))^(0.6:ℝ))
        = (2:ℝ)^(0.6:ℝ) / (Real.log ((k:ℝ)+2))^(0.6:ℝ) := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp [hden_pos.ne']
    linarith
  calc ∑ k ∈ Finset.Ico 4 J, (1:ℝ) / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ)
      ≤ ∑ k ∈ Finset.Ico 4 J, (2:ℝ)^(0.6:ℝ) / (Real.log ((k:ℝ)+2))^(0.6:ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range J, (2:ℝ)^(0.6:ℝ) / (Real.log ((k:ℝ)+2))^(0.6:ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k hk1 hk2
          apply div_nonneg (by positivity)
          apply Real.rpow_nonneg
          apply Real.log_nonneg
          have : (0:ℝ) ≤ k := by positivity
          linarith
    _ = (2:ℝ)^(0.6:ℝ) * ∑ k ∈ Finset.range J, (1:ℝ) / (Real.log ((k:ℝ)+2))^(0.6:ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        field_simp
    _ ≤ (2:ℝ)^(0.6:ℝ) * (C2 * (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ)) := by
        apply mul_le_mul_of_nonneg_left (hC2 J hJ) (by positivity)
    _ = ((2:ℝ)^(0.6:ℝ) * C2) * (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ) := by ring


lemma primeCounting_diff_le (p H : ℕ) :
    (Nat.primeCounting (p + H) : ℝ) - Nat.primeCounting p ≤ (H:ℝ) := by
  let A := (Nat.primesLE (p + H)) \ (Nat.primesLE p)
  have hcardA : A.card = Nat.primeCounting (p + H) - Nat.primeCounting p := by
    have hsubp : Nat.primesLE p ⊆ Nat.primesLE (p + H) := Nat.primesLE_mono (Nat.le_add_right p H)
    rw [show A = (Nat.primesLE (p + H)) \ (Nat.primesLE p) from rfl, Finset.card_sdiff]
    have hinter : Nat.primesLE p ∩ Nat.primesLE (p + H) = Nat.primesLE p :=
      Finset.inter_eq_left.mpr hsubp
    rw [hinter, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hsubI : A ⊆ Finset.Ioc p (p + H) := by
    intro q hq
    simp only [A, Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_Ioc] at hq ⊢
    rcases hq with ⟨⟨hqle, hqp⟩, hqnp⟩
    refine ⟨?_, hqle⟩
    by_contra hcon
    push_neg at hcon
    exact hqnp ⟨hcon, hqp⟩
  have hle_card : A.card ≤ (Finset.Ioc p (p + H)).card := Finset.card_le_card hsubI
  have hcardI : (Finset.Ioc p (p + H)).card = H := by
    rw [Nat.card_Ioc]; omega
  have hle : Nat.primeCounting (p + H) - Nat.primeCounting p ≤ H := by
    rw [← hcardA, ← hcardI]; exact hle_card
  have hle' : (Nat.primeCounting (p + H) : ℝ) - Nat.primeCounting p
      = ((Nat.primeCounting (p + H) - Nat.primeCounting p : ℕ) : ℝ) := by
    have hmono : Nat.primeCounting p ≤ Nat.primeCounting (p + H) :=
      Nat.monotone_primeCounting (Nat.le_add_right p H)
    exact (Nat.cast_sub hmono).symm
  rw [hle']
  exact_mod_cast hle

def S (x : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesBelow x,
    ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
      (1:ℝ) / ((q:ℝ) - (p:ℝ))

lemma inner_bound_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ p : ℕ,
      (∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
          (1:ℝ) / ((q:ℝ) - (p:ℝ)))
        ≤ C * ((Nat.log 2 x + 2 : ℕ) : ℝ) / (Real.log ((Nat.log 2 x + 2 : ℕ):ℝ))^(0.6:ℝ) := by
  obtain ⟨C1, hC1pos, hint⟩ := interval_bound_eventually
  obtain ⟨H0, hH0⟩ := Filter.eventually_atTop.mp hint
  let k0 : ℕ := max 4 (Nat.log 2 H0 + 3)
  obtain ⟨Csh, hCshpos, hCsh⟩ := sum_shell_loglog_le
  let C : ℝ := 2 * k0 + 2 * C1 * Csh + 1
  have hCpos : 0 < C := by
    have hk0 : (0:ℝ) ≤ k0 := by positivity
    have h1 : 0 < Csh := hCshpos
    have h2 : 0 < C1 := hC1pos
    positivity
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 16 (2^k0) : ℕ)] with x hx
  have hx16 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pow : 2^k0 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx1 : (1:ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  let J : ℕ := Nat.log 2 x + 2
  have hJge_k0 : k0 ≤ J := by
    have h1 : Nat.log 2 (2^k0) ≤ Nat.log 2 x := Nat.log_monotone hx_pow
    have h2 : Nat.log 2 (2^k0) = k0 := Nat.log_pow (by norm_num) k0
    have hJdef : J = Nat.log 2 x + 2 := rfl
    omega
  have hJ4 : 4 ≤ J := le_trans (le_max_left 4 _) hJge_k0
  have hJ2 : 2 ≤ J := by omega
  have hJpos : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hlogJpos : 0 < Real.log (J:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < J))
  have hJratio : (1:ℝ) ≤ (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ) := by
    have hlogJ_gt1 : (1:ℝ) < Real.log (J:ℝ) := by
      have hJ4r : (4:ℝ) ≤ J := by exact_mod_cast hJ4
      have hle := Real.log_le_log (by norm_num : (0:ℝ) < 4) hJ4r
      have hlog4 : (1:ℝ) < Real.log 4 := by
        have h2 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.log_pow]
          norm_num
        rw [h2]
        linarith [Real.log_two_gt_d9]
      linarith
    have hpow_le : (Real.log (J:ℝ))^(0.6:ℝ) ≤ (J:ℝ) := by
      have h1 : (Real.log (J:ℝ))^(0.6:ℝ) ≤ Real.log (J:ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (le_of_lt hlogJ_gt1)
          (by norm_num : (0.6:ℝ) ≤ 1)
        simpa using this
      have h2 : Real.log (J:ℝ) ≤ (J:ℝ) := by
        have := Real.log_le_sub_one_of_pos hJpos
        linarith
      linarith
    have hdenpos : 0 < (Real.log (J:ℝ))^(0.6:ℝ) := Real.rpow_pos_of_pos hlogJpos _
    rw [le_div_iff₀ hdenpos]
    simpa using hpow_le
  intro p
  let F := (Nat.primesBelow x).filter (fun q => p < q)
  have hterm_bound : ∀ q ∈ F, (1:ℝ)/((q:ℝ)-(p:ℝ))
      ≤ ∑ k ∈ Finset.range J,
          (if 2^k ≤ q - p ∧ q - p < 2^(k+1) then (1:ℝ)/((2^k:ℕ):ℝ) else 0) := by
    intro q hq
    simp only [F, Finset.mem_filter, Nat.mem_primesBelow] at hq
    rcases hq with ⟨⟨hqx, hqprime⟩, hpq⟩
    have hd : 1 ≤ q - p := by omega
    have hdJ : q - p < 2^J := by
      have hxlt : x < 2^(Nat.log 2 x + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
      have hJexp : J = Nat.log 2 x + 2 := rfl
      have h1 : 2^(Nat.log 2 x + 1) ≤ 2^J :=
        Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
      have hq' : q - p < x := by omega
      omega
    have hshell := shell_inv_le (q-p) J hd hdJ
    have hcast : ((q:ℝ)-(p:ℝ)) = ((q-p:ℕ):ℝ) := by
      have hle : p ≤ q := le_of_lt hpq
      rw [Nat.cast_sub hle]
    rw [hcast]
    exact hshell
  calc ∑ q ∈ F, (1:ℝ)/((q:ℝ)-(p:ℝ))
      ≤ ∑ q ∈ F, ∑ k ∈ Finset.range J,
          (if 2^k ≤ q - p ∧ q - p < 2^(k+1) then (1:ℝ)/((2^k:ℕ):ℝ) else 0) :=
        Finset.sum_le_sum hterm_bound
    _ = ∑ k ∈ Finset.range J, ∑ q ∈ F,
          (if 2^k ≤ q - p ∧ q - p < 2^(k+1) then (1:ℝ)/((2^k:ℕ):ℝ) else 0) := by
        rw [Finset.sum_comm]
    _ ≤ ∑ k ∈ Finset.range J, (1:ℝ)/((2^k:ℕ):ℝ) *
          ((Nat.primeCounting (p + 2^(k+1)) : ℝ) - Nat.primeCounting p) := by
        apply Finset.sum_le_sum
        intro k hk
        have hcount := shell_count_le x p k
        have hfac : ∑ q ∈ F, (if 2^k ≤ q - p ∧ q - p < 2^(k+1) then (1:ℝ)/((2^k:ℕ):ℝ) else 0)
            = (1:ℝ)/((2^k:ℕ):ℝ) * ∑ q ∈ F,
                (if 2^k ≤ q - p ∧ q - p < 2^(k+1) then (1:ℝ) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q hq
          split_ifs <;> simp
        rw [hfac]
        apply mul_le_mul_of_nonneg_left hcount
        positivity
    _ ≤ C * (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ) := by
        let f : ℕ → ℝ := fun k => (1:ℝ)/((2^k:ℕ):ℝ) *
          ((Nat.primeCounting (p + 2^(k+1)) : ℝ) - Nat.primeCounting p)
        have hsplit : ∑ k ∈ Finset.range J, f k
            = ∑ k ∈ Finset.range k0, f k + ∑ k ∈ Finset.Ico k0 J, f k := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            ← Finset.sum_Ico_consecutive f (m := 0) (n := k0) (k := J) (by omega) hJge_k0]
        have hsmall : ∑ k ∈ Finset.range k0, f k ≤ (2 * (k0:ℝ)) := by
          have hterm : ∀ k ∈ Finset.range k0, f k ≤ 2 := by
            intro k hk
            have hdiff := primeCounting_diff_le p (2^(k+1))
            have hdiff_nonneg : 0 ≤ (Nat.primeCounting (p + 2^(k+1)) : ℝ) - Nat.primeCounting p := by
              have hmono : Nat.primeCounting p ≤ Nat.primeCounting (p + 2^(k+1)) :=
                Nat.monotone_primeCounting (Nat.le_add_right p (2^(k+1)))
              have : (Nat.primeCounting p : ℝ) ≤ (Nat.primeCounting (p + 2^(k+1)) : ℝ) := by exact_mod_cast hmono
              linarith
            have hpowpos : (0:ℝ) < ((2^k:ℕ):ℝ) := by positivity
            have hmul : f k ≤ (1:ℝ)/((2^k:ℕ):ℝ) * ((2^(k+1):ℕ):ℝ) := by
              apply mul_le_mul_of_nonneg_left hdiff (by positivity)
            have hcast1 : ((2^(k+1):ℕ):ℝ) = 2 * ((2^k:ℕ):ℝ) := by
              have hnat : (2:ℕ)^(k+1) = 2 * 2^k := by rw [pow_succ]; ring
              rw [hnat]; push_cast; ring
            have h2 : (1:ℝ)/((2^k:ℕ):ℝ) * ((2^(k+1):ℕ):ℝ) = 2 := by
              rw [hcast1]; field_simp [hpowpos.ne']
            linarith
          calc ∑ k ∈ Finset.range k0, f k ≤ ∑ k ∈ Finset.range k0, (2:ℝ) :=
                Finset.sum_le_sum hterm
            _ = 2 * (k0:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; ring
        have hlarge : ∑ k ∈ Finset.Ico k0 J, f k
            ≤ 2 * C1 * Csh * (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ) := by
          have hterm : ∀ k ∈ Finset.Ico k0 J,
              f k ≤ 2 * C1 / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ) := by
            intro k hk
            simp only [Finset.mem_Ico] at hk
            have hk0le : k0 ≤ k := hk.1
            have hk4 : 4 ≤ k := le_trans (le_max_left 4 _) hk0le
            have hH0_le : H0 ≤ 2^(k+1) := by
              by_cases hHz : H0 = 0
              · subst H0; positivity
              · have hlt := Nat.lt_pow_succ_log_self (b:=2) (by norm_num : 1<2) H0
                have hlog_le : Nat.log 2 H0 + 3 ≤ k0 := le_max_right _ _
                have hpow_le : 2^(Nat.log 2 H0 + 1) ≤ 2^(k+1) :=
                  Nat.pow_le_pow_right (by norm_num : 0<2) (by omega)
                omega
            have hintk := hH0 (2^(k+1)) hH0_le p
            have hcastlog : ((2^(k+1):ℕ):ℝ) = (2:ℝ)^(k+1) := by push_cast; ring
            have hdiff_nonneg : 0 ≤ (Nat.primeCounting (p + 2^(k+1)) : ℝ) - Nat.primeCounting p := by
              have hmono : Nat.primeCounting p ≤ Nat.primeCounting (p + 2^(k+1)) :=
                Nat.monotone_primeCounting (Nat.le_add_right p (2^(k+1)))
              have : (Nat.primeCounting p : ℝ) ≤ (Nat.primeCounting (p + 2^(k+1)) : ℝ) := by exact_mod_cast hmono
              linarith
            have hpowpos : (0:ℝ) < ((2^k:ℕ):ℝ) := by positivity
            have hmul : f k ≤ (1:ℝ)/((2^k:ℕ):ℝ) *
                (C1 * ((2^(k+1):ℕ):ℝ) / (Real.log (Real.log ((2^(k+1):ℕ):ℝ)))^(0.6:ℝ)) := by
              apply mul_le_mul_of_nonneg_left hintk (by positivity)
            have hlogeq : Real.log (Real.log ((2^(k+1):ℕ):ℝ)) =
                Real.log (Real.log ((2:ℝ)^(k+1))) := by rw [hcastlog]
            rw [hlogeq] at hmul
            have hcast1 : ((2^(k+1):ℕ):ℝ) = 2 * ((2^k:ℕ):ℝ) := by
              have hnat : (2:ℕ)^(k+1) = 2 * 2^k := by rw [pow_succ]; ring
              rw [hnat]; push_cast; ring
            have halg : (1:ℝ)/((2^k:ℕ):ℝ) *
                (C1 * ((2^(k+1):ℕ):ℝ) / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ))
                = 2 * C1 / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ) := by
              rw [hcast1]; field_simp [hpowpos.ne']
            linarith
          calc ∑ k ∈ Finset.Ico k0 J, f k
              ≤ ∑ k ∈ Finset.Ico k0 J, 2 * C1 / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ) :=
                Finset.sum_le_sum hterm
            _ = 2 * C1 * ∑ k ∈ Finset.Ico k0 J,
                  (1:ℝ) / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k hk
                field_simp
            _ ≤ 2 * C1 * ∑ k ∈ Finset.Ico 4 J,
                  (1:ℝ) / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ) := by
                have hsub : Finset.Ico k0 J ⊆ Finset.Ico 4 J := by
                  intro k hk; simp only [Finset.mem_Ico] at hk ⊢
                  have hk0ge4 : 4 ≤ k0 := le_max_left _ _
                  omega
                have hnonneg : ∀ k ∈ Finset.Ico 4 J,
                    0 ≤ (1:ℝ) / (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ) := by
                  intro k hk
                  simp only [Finset.mem_Ico] at hk
                  obtain ⟨hpos, _⟩ := loglog_two_pow_ge k hk.1
                  have hden : 0 < (Real.log (Real.log ((2:ℝ)^(k+1))))^(0.6:ℝ) :=
                    Real.rpow_pos_of_pos hpos _
                  positivity
                have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk1 hk2 => hnonneg k hk1)
                have hC1nonneg : 0 ≤ 2 * C1 := by linarith [hC1pos]
                exact mul_le_mul_of_nonneg_left this hC1nonneg
            _ ≤ 2 * C1 * (Csh * (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ)) := by
                apply mul_le_mul_of_nonneg_left (hCsh J hJ2) (by linarith [hC1pos])
            _ = 2 * C1 * Csh * (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ) := by ring
        have hsum_total : ∑ k ∈ Finset.range J, f k
            ≤ (2 * (k0:ℝ) + 2 * C1 * Csh) * ((J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ)) := by
          have h1 : ∑ k ∈ Finset.range k0, f k ≤ (2 * (k0:ℝ)) * ((J:ℝ)/(Real.log (J:ℝ))^(0.6:ℝ)) := by
            have hratio_nonneg : 0 ≤ (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ) := by positivity
            nlinarith [hsmall, hJratio, hratio_nonneg]
          have h2 : ∑ k ∈ Finset.Ico k0 J, f k ≤ (2 * C1 * Csh) * ((J:ℝ)/(Real.log (J:ℝ))^(0.6:ℝ)) := by
            have heq : 2 * C1 * Csh * (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ)
                = (2 * C1 * Csh) * ((J:ℝ)/(Real.log (J:ℝ))^(0.6:ℝ)) := by rw [mul_div_assoc]
            linarith [hlarge, heq]
          rw [hsplit]
          linarith
        have hCbig : 2 * (k0:ℝ) + 2 * C1 * Csh ≤ C := by
          have hCdef : C = 2 * (k0:ℝ) + 2 * C1 * Csh + 1 := rfl
          linarith
        have hfacpos : 0 ≤ (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right hCbig hfacpos
        have hrew : C * ((J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ))
            = C * (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ) := by rw [mul_div_assoc]
        linarith [hsum_total, this, hrew]



lemma S_bound_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      S x ≤ C * (x:ℝ) / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) := by
  obtain ⟨Ci, hCipos, hinner⟩ := inner_bound_eventually
  let C : ℝ := 4 * C0 * Ci
  have hCpos : 0 < C := by
    have h0 := C0_pos
    positivity
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hinner, Filter.eventually_ge_atTop (16:ℕ)] with x hxinner hx16
  have hx16r : (16:ℝ) ≤ x := by exact_mod_cast hx16
  have hxpos : (0:ℝ) < x := by linarith
  have hx1 : (1:ℝ) < x := by linarith
  have hlogxpos : 0 < Real.log (x:ℝ) := Real.log_pos hx1
  have hlogx_gt1 : (1:ℝ) < Real.log (x:ℝ) := by
    have hle := Real.log_le_log (by norm_num : (0:ℝ) < 16) hx16r
    have hlog16 : (1:ℝ) < Real.log 16 := by
      have h2 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16:ℝ) = (2:ℝ)^4 by norm_num, Real.log_pow]
        norm_num
      rw [h2]
      linarith [Real.log_two_gt_d9]
    linarith
  have hloglogpos : 0 < Real.log (Real.log (x:ℝ)) := Real.log_pos hlogx_gt1
  let J : ℕ := Nat.log 2 x + 2
  have hJgt : Real.log (x:ℝ) < (J:ℝ) := by
    have hxlt : x < 2^(Nat.log 2 x + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have hlog_lt : Real.log (x:ℝ) < Real.log ((2^(Nat.log 2 x + 1):ℕ):ℝ) :=
      Real.log_lt_log hxpos (by exact_mod_cast hxlt)
    have hcastpow : ((2^(Nat.log 2 x + 1):ℕ):ℝ) = (2:ℝ)^(Nat.log 2 x + 1) := by
      push_cast; ring
    rw [hcastpow, Real.log_pow] at hlog_lt
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hknonneg : (0:ℝ) ≤ Nat.log 2 x := by positivity
    have hJdef : (J:ℝ) = (Nat.log 2 x:ℝ) + 2 := by unfold J; push_cast; ring
    have hmul : ((Nat.log 2 x + 1 : ℕ):ℝ) * Real.log 2
        = (Nat.log 2 x:ℝ) * Real.log 2 + Real.log 2 := by push_cast; ring
    nlinarith [hlog_lt, hlog2pos, hlog2_lt1, hknonneg, hJdef, hmul]
  have hJle : (J:ℝ) ≤ 4 * Real.log (x:ℝ) := by
    have hk_le : (Nat.log 2 x:ℝ) ≤ Real.log (x:ℝ)/Real.log 2 := by
      have hxne : x ≠ 0 := by omega
      have hpow := Nat.pow_log_le_self 2 hxne
      have hcast : ((2^(Nat.log 2 x):ℕ):ℝ) = (2:ℝ)^(Nat.log 2 x) := by push_cast; ring
      have hle : ((2^(Nat.log 2 x):ℕ):ℝ) ≤ (x:ℝ) := by exact_mod_cast hpow
      have hlepos : (0:ℝ) < ((2^(Nat.log 2 x):ℕ):ℝ) := by positivity
      have hlog_le := Real.log_le_log hlepos hle
      rw [hcast, Real.log_pow] at hlog_le
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2pos]
      linarith
    have hlog2_gt_half : (1:ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : Real.log (x:ℝ)/Real.log 2 ≤ Real.log (x:ℝ)/(1/2) := by
      apply div_le_div_of_nonneg_left (le_of_lt hlogxpos) (by norm_num) (le_of_lt hlog2_gt_half)
    have hhalf : Real.log (x:ℝ)/(1/2) = 2 * Real.log (x:ℝ) := by field_simp
    have hk_le2 : (Nat.log 2 x:ℝ) ≤ 2 * Real.log (x:ℝ) := by linarith
    have hJdef : (J:ℝ) = (Nat.log 2 x:ℝ) + 2 := by unfold J; push_cast; ring
    nlinarith [hk_le2, hJdef, hlogx_gt1]
  have hlogJ_ge : Real.log (Real.log (x:ℝ)) ≤ Real.log (J:ℝ) :=
    Real.log_le_log hlogxpos (le_of_lt hJgt)
  have hlogJpos : 0 < Real.log (J:ℝ) := lt_of_lt_of_le hloglogpos hlogJ_ge
  have hden_pos : 0 < (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) :=
    Real.rpow_pos_of_pos hloglogpos _
  have hdenJ_pos : 0 < (Real.log (J:ℝ))^(0.6:ℝ) :=
    Real.rpow_pos_of_pos hlogJpos _
  have hratio_le : (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ)
      ≤ 4 * Real.log (x:ℝ) / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) := by
    have hpow_le : (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) ≤ (Real.log (J:ℝ))^(0.6:ℝ) :=
      Real.rpow_le_rpow (le_of_lt hloglogpos) hlogJ_ge (by norm_num)
    have h1 : (J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ)
        ≤ (J:ℝ) / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) hden_pos hpow_le
    have h2 : (J:ℝ) / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ)
        ≤ 4 * Real.log (x:ℝ) / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) := by
      apply div_le_div_of_nonneg_right hJle hden_pos.le
    linarith
  have hsum_le : S x ≤ ((Nat.primesBelow x).card : ℝ) *
      (Ci * ((J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ))) := by
    unfold S
    calc ∑ p ∈ Nat.primesBelow x,
          ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
            (1:ℝ) / ((q:ℝ) - (p:ℝ))
        ≤ ∑ p ∈ Nat.primesBelow x, (Ci * ((J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ))) := by
          apply Finset.sum_le_sum
          intro p hp
          simpa [J, mul_div_assoc] using hxinner p
      _ = ((Nat.primesBelow x).card : ℝ) * (Ci * ((J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Nat.primesBelow x).card : ℝ) ≤ C0 * (x:ℝ) / Real.log (x:ℝ) := by
    have h1 : ((Nat.primesBelow x).card : ℝ) ≤ (Nat.primeCounting x : ℝ) := by
      rw [Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ]
      have h2 : Nat.primeCounting' x ≤ Nat.primeCounting' (x+1) :=
        Nat.monotone_primeCounting' (Nat.le_succ x)
      exact_mod_cast h2
    exact h1.trans (primeCounting_le x hx16)
  have hcard_nonneg : 0 ≤ ((Nat.primesBelow x).card : ℝ) := by positivity
  calc S x
      ≤ ((Nat.primesBelow x).card : ℝ) * (Ci * ((J:ℝ) / (Real.log (J:ℝ))^(0.6:ℝ))) := hsum_le
    _ ≤ ((Nat.primesBelow x).card : ℝ) *
          (Ci * (4 * Real.log (x:ℝ) / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hcard_nonneg
        apply mul_le_mul_of_nonneg_left hratio_le (le_of_lt hCipos)
    _ ≤ (C0 * (x:ℝ) / Real.log (x:ℝ)) *
          (Ci * (4 * Real.log (x:ℝ) / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ))) := by
        apply mul_le_mul_of_nonneg_right hcard
        apply mul_nonneg (le_of_lt hCipos)
        apply div_nonneg (by positivity)
        exact le_of_lt hden_pos
    _ = C * (x:ℝ) / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) := by
        have hne : Real.log (x:ℝ) ≠ 0 := ne_of_gt hlogxpos
        unfold C
        field_simp [hne, hden_pos.ne']

theorem erdos950_L4_ox :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, S x ≤ ε * (x:ℝ) := by
  intro ε hε
  obtain ⟨C, hCpos, hS⟩ := S_bound_eventually
  have ht : Tendsto (fun x : ℕ => Real.log (Real.log (x:ℝ))) atTop atTop := by
    have h1 : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact Real.tendsto_log_atTop.comp h1
  have hr : Tendsto (fun x : ℕ => (Real.log (Real.log (x:ℝ)))^(0.6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.6)).comp ht
  have hev : ∀ᶠ x : ℕ in atTop, C / ε ≤ (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) :=
    (Filter.tendsto_atTop.mp hr) (C / ε)
  filter_upwards [hS, hev, Filter.eventually_ge_atTop (1:ℕ)] with x hSx hden hx1
  have hxpos : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hdenpos : 0 < (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) := by
    have hCeps : 0 < C / ε := by positivity
    linarith
  have hC_le : C ≤ ε * (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) := by
    have := mul_le_mul_of_nonneg_right hden hε.le
    have heq : ε * (C / ε) = C := by field_simp [ne_of_gt hε]
    linarith [this, heq]
  calc S x ≤ C * (x:ℝ) / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) := hSx
    _ ≤ (ε * (Real.log (Real.log (x:ℝ)))^(0.6:ℝ)) * (x:ℝ)
          / (Real.log (Real.log (x:ℝ)))^(0.6:ℝ) := by
        apply div_le_div_of_nonneg_right _ hdenpos.le
        exact mul_le_mul_of_nonneg_right hC_le hxpos.le
    _ = ε * (x:ℝ) := by
        field_simp [hdenpos.ne']


/-- Erdos950 L4 in the exact unfolded form requested by the blueprint:
`∀ ε > 0, eventually in x : ℕ, ∑_{p<q<x} 1/(q-p) ≤ ε * x`. -/
theorem erdos950_L4_ox_sum :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (∑ p ∈ Nat.primesBelow x,
        ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
          (1:ℝ) / ((q:ℝ) - (p:ℝ))) ≤ ε * (x:ℝ) := by
  intro ε hε
  simpa [S] using erdos950_L4_ox ε hε

end

end Erdos950L4b
