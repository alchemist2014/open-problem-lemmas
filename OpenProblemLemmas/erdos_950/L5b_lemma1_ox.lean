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

end

end Erdos950L4b

open Finset Filter
open scoped BigOperators Topology

namespace Erdos950L5

noncomputable section

/-- Explicit Chebyshev constant (same as `L3_mertens`). -/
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

/-- The sum of Lemma 1 of the blueprint (Gorodetsky). -/
def S (x : ℕ) : ℝ :=
  ∑ q ∈ Nat.primesBelow x, (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

lemma log_ge_two {x : ℕ} (hx : 16 ≤ x) : (2 : ℝ) ≤ Real.log x := by
  have hx16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have := Real.log_two_gt_d9
  rw [h16] at hlog
  linarith

lemma sum_range_one_div_eq_harmonic (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (((i + 1 : ℕ) : ℝ)) = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      ring

lemma sum_Icc_one_inv_eq (x : ℕ) :
    ∑ k ∈ Finset.Icc 1 x, (1 : ℝ) / (k : ℝ)
      = ∑ i ∈ Finset.range x, (1 : ℝ) / (((i + 1 : ℕ) : ℝ)) := by
  have h1 : Finset.Icc 1 x = (Finset.range x).image (fun i : ℕ => i + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hk
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [h1, Finset.sum_image]
  intro a _ b _ h
  exact Nat.succ.inj h

/-- Unconditional linear upper bound `S(x) ≤ C x` for Lemma 1 (L5) of the blueprint. -/
theorem L5_upper_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 16 ≤ x → S x ≤ C * x := by
  refine ⟨4 * C0 + 4, ?_, ?_⟩
  · have h := C0_pos; positivity
  intro x hx
  have hx16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : (2 : ℝ) ≤ Real.log x := log_ge_two hx
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2gt : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlog2le : Real.log 2 ≤ 1 := log_two_le_one
  have hloghalf : Real.log ((x : ℝ) / 2) = Real.log x - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hxpos) (by norm_num)]
  have hloghalfpos : 0 < Real.log ((x : ℝ) / 2) := by
    rw [hloghalf]; linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (Nat.primesBelow x)
      (fun q => 2 * q ≤ x) (fun q => (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q))
  rw [S, ← hsplit]
  have hA : ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x),
      (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q) ≤ 4 * C0 * x := by
    have hterm : ∀ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x),
        (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
          ≤ (q : ℝ) / (((x : ℝ) / 2) * Real.log 2) := by
      intro q hq
      obtain ⟨hqP, h2q⟩ := Finset.mem_filter.mp hq
      have hqprime : q.Prime := Nat.prime_of_mem_primesBelow hqP
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqprime.two_le
      have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
      have hxq : (2 : ℝ) * q ≤ x := by exact_mod_cast h2q
      have hden : (x : ℝ) / 2 ≤ (x : ℝ) - q + 1 := by linarith
      have hprod : ((x : ℝ) / 2) * Real.log 2
          ≤ ((x : ℝ) - q + 1) * Real.log q :=
        mul_le_mul hden hlogq (le_of_lt hlog2pos) (by linarith)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    calc ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x),
          (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
        ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x),
            (q : ℝ) / (((x : ℝ) / 2) * Real.log 2) := Finset.sum_le_sum hterm
      _ = (2 / ((x : ℝ) * Real.log 2)) *
            ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x), (q : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          field_simp
      _ ≤ (2 / ((x : ℝ) * Real.log 2)) *
            ((((Nat.primesBelow x).filter (fun q => 2 * q ≤ x)).card : ℝ) * ((x : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x), (q : ℝ)
              ≤ ∑ _q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x), ((x : ℝ) / 2) := by
                apply Finset.sum_le_sum
                intro q hq
                obtain ⟨_, h2q⟩ := Finset.mem_filter.mp hq
                have : (2 : ℝ) * q ≤ x := by exact_mod_cast h2q
                linarith
            _ = (((Nat.primesBelow x).filter (fun q => 2 * q ≤ x)).card : ℝ) * ((x : ℝ) / 2) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      _ = (((Nat.primesBelow x).filter (fun q => 2 * q ≤ x)).card : ℝ) / Real.log 2 := by
          field_simp
      _ ≤ (((Nat.primesBelow x).card : ℝ)) / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hlog2pos)
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (C0 * x / Real.log x) / Real.log 2 := by
          apply div_le_div_of_nonneg_right (card_primesBelow_le x hx) (le_of_lt hlog2pos)
      _ ≤ 4 * C0 * x := by
          rw [div_div]
          have hden : (1 : ℝ) ≤ Real.log x * Real.log 2 := by nlinarith
          have hC0x : (0 : ℝ) ≤ C0 * x := mul_nonneg (le_of_lt C0_pos) (le_of_lt hxpos)
          have h1 : C0 * x / (Real.log x * Real.log 2) ≤ C0 * x / 1 :=
            div_le_div_of_nonneg_left hC0x one_pos hden
          rw [div_one] at h1
          have h2 : C0 * x ≤ 4 * C0 * x := by linarith
          linarith
  have hB : ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x),
      (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q) ≤ 4 * x := by
    set s := (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x) with hs
    have hterm : ∀ q ∈ s,
        (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
          ≤ (x / Real.log ((x : ℝ) / 2)) * ((1 : ℝ) / ((x : ℝ) - q + 1)) := by
      intro q hq
      obtain ⟨hqP, hnot⟩ := Finset.mem_filter.mp hq
      have hqlt : q < x := Nat.lt_of_mem_primesBelow hqP
      have h2q : x < 2 * q := by omega
      have hqhalf : (x : ℝ) / 2 < q := by
        have : (x : ℝ) < 2 * q := by exact_mod_cast h2q
        linarith
      have hqle : (q : ℝ) ≤ x := by exact_mod_cast le_of_lt hqlt
      have hlogq : Real.log ((x : ℝ) / 2) ≤ Real.log q :=
        Real.log_le_log (by linarith) (le_of_lt hqhalf)
      have hkpos : (0 : ℝ) < (x : ℝ) - q + 1 := by
        have : (q : ℝ) < x := by exact_mod_cast hqlt
        linarith
      have hprod : ((x : ℝ) - q + 1) * Real.log ((x : ℝ) / 2)
          ≤ ((x : ℝ) - q + 1) * Real.log q :=
        mul_le_mul_of_nonneg_left hlogq (le_of_lt hkpos)
      calc (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
          ≤ (x : ℝ) / (((x : ℝ) - q + 1) * Real.log q) :=
            div_le_div_of_nonneg_right hqle (by positivity)
        _ ≤ (x : ℝ) / (((x : ℝ) - q + 1) * Real.log ((x : ℝ) / 2)) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hprod
        _ = (x / Real.log ((x : ℝ) / 2)) * ((1 : ℝ) / ((x : ℝ) - q + 1)) := by
            field_simp
    have hcard : ∑ q ∈ s, (1 : ℝ) / ((x : ℝ) - q + 1) ≤ (harmonic x : ℝ) := by
      have hinj : Set.InjOn (fun q : ℕ => x - q + 1) s := by
        intro a ha b hb hab
        have hax : a < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp ha).1
        have hbx : b < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hb).1
        have : x - a + 1 = x - b + 1 := hab
        omega
      have himage : s.image (fun q : ℕ => x - q + 1) ⊆ Finset.Icc 1 x := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
        obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hq
        have hqlt : q < x := Nat.lt_of_mem_primesBelow hqP
        have hqge : 1 ≤ q :=
          Nat.one_le_of_lt (Nat.prime_of_mem_primesBelow hqP).one_lt
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hterm2 : ∀ q ∈ s,
          (1 : ℝ) / ((x : ℝ) - q + 1) = (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) := by
        intro q hq
        have hqlt : q < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hq).1
        have hqle : q ≤ x := le_of_lt hqlt
        have hcast : (((x - q + 1 : ℕ)) : ℝ) = (x : ℝ) - q + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hqle, Nat.cast_one]
        rw [hcast]
      calc ∑ q ∈ s, (1 : ℝ) / ((x : ℝ) - q + 1)
          = ∑ q ∈ s, (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) := Finset.sum_congr rfl hterm2
        _ = ∑ k ∈ s.image (fun q : ℕ => x - q + 1), (1 : ℝ) / (k : ℝ) := by
              rw [Finset.sum_image (g := fun q : ℕ => x - q + 1) hinj]
        _ ≤ ∑ k ∈ Finset.Icc 1 x, (1 : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg himage (by intro k _ _; positivity)
        _ = (harmonic x : ℝ) := by
              rw [sum_Icc_one_inv_eq x, sum_range_one_div_eq_harmonic x]
    have hsum1 : ∑ q ∈ s, (1 : ℝ) / ((x : ℝ) - q + 1) ≤ 1 + Real.log x :=
      hcard.trans (harmonic_le_one_add_log x)
    calc ∑ q ∈ s, (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
        ≤ ∑ q ∈ s, (x / Real.log ((x : ℝ) / 2)) * ((1 : ℝ) / ((x : ℝ) - q + 1)) :=
          Finset.sum_le_sum hterm
      _ = (x / Real.log ((x : ℝ) / 2)) * ∑ q ∈ s, (1 : ℝ) / ((x : ℝ) - q + 1) := by
          rw [Finset.mul_sum]
      _ ≤ (x / Real.log ((x : ℝ) / 2)) * (1 + Real.log x) := by
          apply mul_le_mul_of_nonneg_left hsum1
          apply div_nonneg (le_of_lt hxpos) (le_of_lt hloghalfpos)
      _ ≤ 4 * x := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hloghalfpos]
          have hineq : (1 + Real.log x) ≤ 4 * (Real.log x - Real.log 2) := by linarith
          have hx2 := mul_le_mul_of_nonneg_left hineq (le_of_lt hxpos)
          rw [hloghalf]
          linarith
  linarith [hA, hB]


/-- The named missing lemma: a Brun–Titchmarsh / Selberg short-interval prime
bound, stated for `Nat.primesBelow`.  Mathlib has the Selberg sieve
(`Mathlib.NumberTheory.SelbergSieve`) but not this corollary. -/
def ShortIntervalPrimeBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a h : ℕ, 2 ≤ h → 4 * h ≤ a →
    (((Nat.primesBelow (a + h)).card : ℝ) - ((Nat.primesBelow a).card : ℝ))
      ≤ C * h / Real.log h

lemma sum_shell_indicator {J d : ℕ} {c : ℝ} (hd1 : 2 ≤ d) (hd2 : d < 2 ^ (J + 1)) :
    ∑ j ∈ Finset.range (J + 1),
      (if 2 ^ j ≤ d ∧ d < 2 ^ (j + 1) then c else 0) = c := by
  have hex : ∃! j : ℕ, j ≤ J ∧ 2 ^ j ≤ d ∧ d < 2 ^ (j + 1) := by
    refine ⟨Nat.log 2 d, ⟨?_, Nat.pow_log_le_self 2 (by omega), ?_⟩, ?_⟩
    · by_contra hcon
      push_neg at hcon
      have h1 : 2 ^ (J + 1) ≤ 2 ^ (Nat.log 2 d) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (Nat.log 2 d) ≤ d := Nat.pow_log_le_self 2 (by omega)
      omega
    · exact Nat.lt_pow_succ_log_self (by norm_num) d
    · intro j hj
      obtain ⟨_, h1, h2⟩ := hj
      exact (Nat.log_eq_of_pow_le_of_lt_pow h1 h2).symm
  obtain ⟨j0, hj0, huniq⟩ := hex
  obtain ⟨hj0J, hj01, hj02⟩ := hj0
  rw [Finset.sum_eq_single j0]
  · simp [hj01, hj02]
  · intro j hj hne
    have hnot : ¬ (2 ^ j ≤ d ∧ d < 2 ^ (j + 1)) := by
      intro h
      have hjJ : j ≤ J := by
        by_contra hcon
        push_neg at hcon
        have h1 : 2 ^ (J + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact hne (huniq j ⟨hjJ, h.1, h.2⟩)
    simp [hnot]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj0J)) hmem

lemma shell_count_le {x j : ℕ} {C : ℝ} (hx : 16 ≤ x) (hj1 : 1 ≤ j)
    (hjJ : j ≤ Nat.log 2 x) (hgood : 8 * 2 ^ j ≤ x + 1) (hCpos : 0 < C)
    (hC : ∀ a h : ℕ, 2 ≤ h → 4 * h ≤ a →
      (((Nat.primesBelow (a + h)).card : ℝ) - ((Nat.primesBelow a).card : ℝ))
        ≤ C * h / Real.log h) :
    ((((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
        (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))).card : ℝ)
      ≤ C * ((2 ^ j : ℕ) : ℝ) / Real.log ((2 ^ j : ℕ) : ℝ) := by
  set h := 2 ^ j with hh
  set a0 := x + 2 - 2 * h with ha0
  have hh2 : 2 ≤ h := by
    have h1 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    have : (2 : ℕ) = 2 ^ 1 := by norm_num
    rw [this] at h1
    exact h1
  have hhpos : 0 < h := by omega
  have h4 : 4 * h ≤ a0 := by
    have h1 : 2 * h ≤ x + 2 := by omega
    omega
  have hmono : Nat.primesBelow a0 ⊆ Nat.primesBelow (a0 + h) :=
    Nat.primesBelow_mono (Nat.le_add_right a0 h)
  have hsub : ((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
        (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))
      ⊆ Nat.primesBelow (a0 + h) \ Nat.primesBelow a0 := by
    intro q hq
    simp only [Finset.mem_filter] at hq
    obtain ⟨⟨hqP, hnot⟩, hd1, hd2⟩ := hq
    have hqlt : q < x := Nat.lt_of_mem_primesBelow hqP
    have hqprime : q.Prime := Nat.prime_of_mem_primesBelow hqP
    have h2q : x < 2 * q := by omega
    have hqle : q ≤ x + 1 - h := by omega
    have hqge : a0 ≤ q := by omega
    rw [Finset.mem_sdiff]
    constructor
    · exact Nat.mem_primesBelow.mpr ⟨by omega, hqprime⟩
    · intro hmem
      have hlt : q < a0 := Nat.lt_of_mem_primesBelow hmem
      omega
  have hcardle : (Nat.primesBelow a0).card ≤ (Nat.primesBelow (a0 + h)).card :=
    Finset.card_le_card hmono
  have hdiff := hC a0 h hh2 h4
  calc ((((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
        (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))).card : ℝ)
      ≤ ((Nat.primesBelow (a0 + h) \ Nat.primesBelow a0).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = ((Nat.primesBelow (a0 + h)).card : ℝ) - ((Nat.primesBelow a0).card : ℝ) := by
        have hc : (Nat.primesBelow (a0 + h) \ Nat.primesBelow a0).card
            = (Nat.primesBelow (a0 + h)).card - (Nat.primesBelow a0).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hmono]
        rw [hc, Nat.cast_sub hcardle]
    _ ≤ C * h / Real.log h := hdiff
    _ = C * ((2 ^ j : ℕ) : ℝ) / Real.log ((2 ^ j : ℕ) : ℝ) := by rw [hh]

lemma T_bound (x : ℕ) (hx : 16 ≤ x) {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ a h : ℕ, 2 ≤ h → 4 * h ≤ a →
      (((Nat.primesBelow (a + h)).card : ℝ) - ((Nat.primesBelow a).card : ℝ))
        ≤ C * h / Real.log h) :
    ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x),
        (1 : ℝ) / ((x : ℝ) - q + 1)
      ≤ (2 * C / Real.log 2) * (1 + Real.log (Nat.log 2 x : ℝ)) + 48 := by
  set s := (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x) with hs
  set J := Nat.log 2 x with hJ
  have hxne : x ≠ 0 := by omega
  have hpowJ : 2 ^ J ≤ x := Nat.pow_log_le_self 2 hxne
  have hxlt : x < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℕ → ℝ := fun j =>
    (((s.filter (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))).card : ℕ) : ℝ)
  have hTrew : ∑ q ∈ s, (1 : ℝ) / ((x : ℝ) - q + 1)
      = ∑ q ∈ s, (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqlt : q < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hq).1
    have hcast : (((x - q + 1 : ℕ)) : ℝ) = (x : ℝ) - q + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (le_of_lt hqlt), Nat.cast_one]
    rw [hcast]
  rw [hTrew]
  have hexp : ∑ q ∈ s, (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ)
      = ∑ q ∈ s, ∑ j ∈ Finset.range (J + 1),
          (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
            then (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqP := (Finset.mem_filter.mp hq).1
    have hqlt : q < x := Nat.lt_of_mem_primesBelow hqP
    have hqge : 1 ≤ q := Nat.one_le_of_lt (Nat.prime_of_mem_primesBelow hqP).one_lt
    have hd1 : 2 ≤ x - q + 1 := by omega
    have hd2 : x - q + 1 < 2 ^ (J + 1) := by omega
    exact (sum_shell_indicator hd1 hd2).symm
  rw [hexp]
  have hstep : ∑ q ∈ s, ∑ j ∈ Finset.range (J + 1),
        (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
          then (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) else 0)
      ≤ ∑ q ∈ s, ∑ j ∈ Finset.range (J + 1),
        (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
          then (2 : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro q hq
    apply Finset.sum_le_sum
    intro j hj
    split_ifs with h
    · have hdj : 2 ^ j ≤ x - q + 1 := h.1
      have hle : (((2 ^ j : ℕ)) : ℝ) ≤ (((x - q + 1 : ℕ)) : ℝ) := by
        exact_mod_cast hdj
      have hpowpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have h1 : (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) ≤ 1 / (((2 ^ j : ℕ)) : ℝ) :=
        one_div_le_one_div_of_le hpowpos hle
      have h2 : (1 : ℝ) / (((2 ^ j : ℕ)) : ℝ) ≤ 2 / (((2 ^ j : ℕ)) : ℝ) := by
        apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt hpowpos)
      linarith
    · rfl
  have hswap : ∑ q ∈ s, ∑ j ∈ Finset.range (J + 1),
        (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
          then (2 : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0)
      = ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) / ((2 ^ j : ℕ) : ℝ)) * A j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hcongr : ∀ q ∈ s,
        (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
          then (2 : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0)
        = ((2 : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
            (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1) then (1 : ℝ) else 0) := by
      intro q hq
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    simp [A, Finset.sum_const, nsmul_eq_mul]
  have hA0 : A 0 = 0 := by
    have hempty : s.filter (fun q => 2 ^ 0 ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (0 + 1)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq
      have hqlt : q < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hq).1
      simp only [pow_zero, pow_one]
      omega
    simp only [A]
    rw [hempty]
    simp
  have hpeel : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) / ((2 ^ j : ℕ) : ℝ)) * A j
      = ∑ j ∈ Finset.range J, ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1) := by
    rw [Finset.sum_range_succ']
    simp [hA0]
  refine le_trans hstep ?_
  rw [hswap, hpeel]
  have hsplitJ := Finset.sum_filter_add_sum_filter_not (Finset.range J)
      (fun j => 8 * 2 ^ (j + 1) ≤ x + 1)
      (fun j => ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1))
  rw [← hsplitJ]
  have hgood : ∑ j ∈ (Finset.range J).filter (fun j => 8 * 2 ^ (j + 1) ≤ x + 1),
        ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1)
      ≤ (2 * C / Real.log 2) * (harmonic J : ℝ) := by
    have hterm : ∀ j ∈ (Finset.range J).filter (fun j => 8 * 2 ^ (j + 1) ≤ x + 1),
        ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1)
          ≤ (2 * C / Real.log 2) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      intro j hj
      obtain ⟨hjrange, hgoodj⟩ := Finset.mem_filter.mp hj
      have hjJ : j + 1 ≤ J := by
        have := Finset.mem_range.mp hjrange
        omega
      have hshell := shell_count_le (x := x) (j := j + 1) hx (by omega) hjJ hgoodj hCpos hC
      have hlogeq : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Real.log_pow]
        norm_num
      have hpowpos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
      have hlogpos : 0 < Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
        rw [hlogeq]
        have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        positivity
      have hAshell : A (j + 1)
          = ((((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
              (fun q => 2 ^ (j + 1) ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1 + 1))).card : ℝ) := by
        simp only [A, hs]
      rw [hAshell]
      calc ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) *
            (((((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
              (fun q => 2 ^ (j + 1) ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1 + 1))).card : ℝ))
          ≤ ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) *
              (C * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hshell (by positivity)
        _ = (2 * C) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
              field_simp
        _ = (2 * C / Real.log 2) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
              rw [hlogeq]
              have hj1ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp
    calc ∑ j ∈ (Finset.range J).filter (fun j => 8 * 2 ^ (j + 1) ≤ x + 1),
          ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1)
        ≤ ∑ j ∈ (Finset.range J).filter (fun j => 8 * 2 ^ (j + 1) ≤ x + 1),
            (2 * C / Real.log 2) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (2 * C / Real.log 2) *
            ∑ j ∈ (Finset.range J).filter (fun j => 8 * 2 ^ (j + 1) ≤ x + 1),
              ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (2 * C / Real.log 2) * ∑ j ∈ Finset.range J, ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro j hj _
          positivity
      _ = (2 * C / Real.log 2) * (harmonic J : ℝ) := by
          rw [sum_range_one_div_eq_harmonic J]
  have hbad : ∑ j ∈ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1),
        ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1) ≤ 48 := by
    have hcardbad : ((Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)).card ≤ 3 := by
      have hsub : (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)
          ⊆ Finset.Ico (J - 3) J := by
        intro j hj
        obtain ⟨hjrange, hjbad⟩ := Finset.mem_filter.mp hj
        have hjl : j < J := Finset.mem_range.mp hjrange
        have hgood_of : j + 4 ≤ J → 8 * 2 ^ (j + 1) ≤ x + 1 := by
          intro hle
          have hpow : 2 ^ (j + 4) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hle
          have heq : 2 ^ (j + 4) = 8 * 2 ^ (j + 1) := by
            rw [show j + 4 = (j + 1) + 3 by omega, pow_add]
            norm_num
            ring
          calc 8 * 2 ^ (j + 1) = 2 ^ (j + 4) := heq.symm
            _ ≤ 2 ^ J := hpow
            _ ≤ x := hpowJ
            _ ≤ x + 1 := Nat.le_succ x
        have hcontra : ¬ (j + 4 ≤ J) := by
          intro hle
          exact hjbad (hgood_of hle)
        exact Finset.mem_Ico.mpr ⟨by omega, hjl⟩
      calc ((Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)).card
          ≤ (Finset.Ico (J - 3) J).card := Finset.card_le_card hsub
        _ = J - (J - 3) := Nat.card_Ico _ _
        _ ≤ 3 := by omega
    have htermbad : ∀ j ∈ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1),
        ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1) ≤ 16 := by
      intro j hj
      obtain ⟨hjrange, hjbad⟩ := Finset.mem_filter.mp hj
      have hxbad : x + 1 < 8 * 2 ^ (j + 1) := by omega
      have hAle : A (j + 1) ≤ (x : ℝ) := by
        have hcardle : A (j + 1) ≤ ((s.card : ℕ) : ℝ) := by
          have h1 : (((s.filter (fun q => 2 ^ (j + 1) ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1 + 1))).card : ℕ) : ℝ)
              ≤ ((s.card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          simpa [A] using h1
        have hscard : ((s.card : ℕ) : ℝ) ≤ (x : ℝ) := by
          have h1 : s.card ≤ x := by
            have hsub2 : s ⊆ Finset.range x := by
              intro q hq
              have hqlt : q < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hq).1
              exact Finset.mem_range.mpr hqlt
            calc s.card ≤ (Finset.range x).card := Finset.card_le_card hsub2
              _ = x := Finset.card_range x
          exact_mod_cast h1
        linarith
      have hxle : (x : ℝ) < 8 * ((2 ^ (j + 1) : ℕ) : ℝ) := by
        have : (x : ℝ) + 1 < 8 * ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hxbad
        linarith
      calc ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1)
          ≤ ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * (x : ℝ) := by
              apply mul_le_mul_of_nonneg_left hAle (by positivity)
        _ ≤ ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * (8 * ((2 ^ (j + 1) : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left (le_of_lt hxle) (by positivity)
        _ = 16 := by field_simp; ring
    calc ∑ j ∈ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1),
          ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1)
        ≤ ∑ _j ∈ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1), (16 : ℝ) :=
          Finset.sum_le_sum htermbad
      _ = (((Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)).card : ℝ) * 16 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * 16 := by
          have h1 : (((Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)).card : ℝ) ≤ 3 := by
            exact_mod_cast hcardbad
          nlinarith
      _ = 48 := by norm_num
  have hh := harmonic_le_one_add_log J
  have hmul := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * C / Real.log 2)
  linarith [hgood, hbad, hmul, hJ]

lemma S_split (x : ℕ) (hx : 16 ≤ x) :
    S x ≤ C0 * x / (Real.log x * Real.log 2)
      + (x / Real.log ((x : ℝ) / 2)) *
          ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x),
            (1 : ℝ) / ((x : ℝ) - q + 1) := by
  have hx16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : (2 : ℝ) ≤ Real.log x := log_ge_two hx
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := log_two_le_one
  have hloghalf : Real.log ((x : ℝ) / 2) = Real.log x - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hxpos) (by norm_num)]
  have hloghalfpos : 0 < Real.log ((x : ℝ) / 2) := by rw [hloghalf]; linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (Nat.primesBelow x)
      (fun q => 2 * q ≤ x) (fun q => (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q))
  rw [S, ← hsplit]
  have hA : ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x),
      (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q) ≤ C0 * x / (Real.log x * Real.log 2) := by
    have hterm : ∀ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x),
        (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
          ≤ (q : ℝ) / (((x : ℝ) / 2) * Real.log 2) := by
      intro q hq
      obtain ⟨hqP, h2q⟩ := Finset.mem_filter.mp hq
      have hqprime : q.Prime := Nat.prime_of_mem_primesBelow hqP
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqprime.two_le
      have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
      have hxq : (2 : ℝ) * q ≤ x := by exact_mod_cast h2q
      have hden : (x : ℝ) / 2 ≤ (x : ℝ) - q + 1 := by linarith
      have hprod : ((x : ℝ) / 2) * Real.log 2
          ≤ ((x : ℝ) - q + 1) * Real.log q :=
        mul_le_mul hden hlogq (le_of_lt hlog2pos) (by linarith)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    calc ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x),
          (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
        ≤ ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x),
            (q : ℝ) / (((x : ℝ) / 2) * Real.log 2) := Finset.sum_le_sum hterm
      _ = (2 / ((x : ℝ) * Real.log 2)) *
            ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x), (q : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          field_simp
      _ ≤ (2 / ((x : ℝ) * Real.log 2)) *
            ((((Nat.primesBelow x).filter (fun q => 2 * q ≤ x)).card : ℝ) * ((x : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x), (q : ℝ)
              ≤ ∑ _q ∈ (Nat.primesBelow x).filter (fun q => 2 * q ≤ x), ((x : ℝ) / 2) := by
                apply Finset.sum_le_sum
                intro q hq
                obtain ⟨_, h2q⟩ := Finset.mem_filter.mp hq
                have : (2 : ℝ) * q ≤ x := by exact_mod_cast h2q
                linarith
            _ = (((Nat.primesBelow x).filter (fun q => 2 * q ≤ x)).card : ℝ) * ((x : ℝ) / 2) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      _ = (((Nat.primesBelow x).filter (fun q => 2 * q ≤ x)).card : ℝ) / Real.log 2 := by
          field_simp
      _ ≤ (((Nat.primesBelow x).card : ℝ)) / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hlog2pos)
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (C0 * x / Real.log x) / Real.log 2 := by
          apply div_le_div_of_nonneg_right (card_primesBelow_le x hx) (le_of_lt hlog2pos)
      _ = C0 * x / (Real.log x * Real.log 2) := by rw [div_div]
  have hB : ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x),
        (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
      ≤ (x / Real.log ((x : ℝ) / 2)) *
          ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x),
            (1 : ℝ) / ((x : ℝ) - q + 1) := by
    set s := (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x) with hs
    have hterm : ∀ q ∈ s,
        (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
          ≤ (x / Real.log ((x : ℝ) / 2)) * ((1 : ℝ) / ((x : ℝ) - q + 1)) := by
      intro q hq
      obtain ⟨hqP, hnot⟩ := Finset.mem_filter.mp hq
      have hqlt : q < x := Nat.lt_of_mem_primesBelow hqP
      have h2q : x < 2 * q := by omega
      have hqhalf : (x : ℝ) / 2 < q := by
        have : (x : ℝ) < 2 * q := by exact_mod_cast h2q
        linarith
      have hqle : (q : ℝ) ≤ x := by exact_mod_cast le_of_lt hqlt
      have hlogq : Real.log ((x : ℝ) / 2) ≤ Real.log q :=
        Real.log_le_log (by linarith) (le_of_lt hqhalf)
      have hkpos : (0 : ℝ) < (x : ℝ) - q + 1 := by
        have : (q : ℝ) < x := by exact_mod_cast hqlt
        linarith
      have hprod : ((x : ℝ) - q + 1) * Real.log ((x : ℝ) / 2)
          ≤ ((x : ℝ) - q + 1) * Real.log q :=
        mul_le_mul_of_nonneg_left hlogq (le_of_lt hkpos)
      calc (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
          ≤ (x : ℝ) / (((x : ℝ) - q + 1) * Real.log q) :=
            div_le_div_of_nonneg_right hqle (by positivity)
        _ ≤ (x : ℝ) / (((x : ℝ) - q + 1) * Real.log ((x : ℝ) / 2)) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hprod
        _ = (x / Real.log ((x : ℝ) / 2)) * ((1 : ℝ) / ((x : ℝ) - q + 1)) := by
            field_simp
    calc ∑ q ∈ s, (q : ℝ) / (((x : ℝ) - q + 1) * Real.log q)
        ≤ ∑ q ∈ s, (x / Real.log ((x : ℝ) / 2)) * ((1 : ℝ) / ((x : ℝ) - q + 1)) :=
          Finset.sum_le_sum hterm
      _ = (x / Real.log ((x : ℝ) / 2)) *
            ∑ q ∈ s, (1 : ℝ) / ((x : ℝ) - q + 1) := by
          rw [Finset.mul_sum]
  linarith [hA, hB]

lemma log_natLog_le {x : ℕ} (hx : 16 ≤ x) :
    Real.log (Nat.log 2 x : ℝ) ≤ Real.log (Real.log x) + 1 := by
  have hx16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hJpow : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJle : (Nat.log 2 x : ℝ) ≤ Real.log x / Real.log 2 := by
    have hlog : Real.log (((2 ^ Nat.log 2 x : ℕ)) : ℝ) ≤ Real.log x :=
      Real.log_le_log (by positivity) (by exact_mod_cast hJpow)
    rw [Nat.cast_pow, Real.log_pow] at hlog
    rw [le_div_iff₀ hlog2pos]
    have : ((Nat.log 2 x : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
      simpa using hlog
    linarith
  have hJpos : (1 : ℝ) ≤ (Nat.log 2 x : ℝ) := by
    have hpow : 2 ^ 4 ≤ x := by
      have : (16 : ℕ) = 2 ^ 4 := by norm_num
      omega
    have h4 : 4 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) hpow
    exact_mod_cast (by omega : 1 ≤ Nat.log 2 x)
  have hJposR : 0 < (Nat.log 2 x : ℝ) := by linarith
  have hlogJ : Real.log (Nat.log 2 x : ℝ) ≤ Real.log (Real.log x / Real.log 2) :=
    Real.log_le_log hJposR hJle
  have hlogx : (2 : ℝ) ≤ Real.log x := log_ge_two hx
  have hlogxpos : 0 < Real.log x := by linarith
  have hlogdiv : Real.log (Real.log x / Real.log 2)
      = Real.log (Real.log x) - Real.log (Real.log 2) :=
    Real.log_div (ne_of_gt hlogxpos) (ne_of_gt hlog2pos)
  have hloglog2 : -1 ≤ Real.log (Real.log 2) := by
    have hhalf : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
    have hinvle2 : (1 : ℝ) / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ hlog2pos]
      linarith
    have h1 : Real.log (1 / Real.log 2) ≤ 1 / Real.log 2 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hlog2pos)
    have h2 : Real.log (1 / Real.log 2) = - Real.log (Real.log 2) := by
      rw [Real.log_div (by norm_num) (ne_of_gt hlog2pos), Real.log_one]
      ring
    linarith
  linarith [hlogJ, hlogdiv, hloglog2]

lemma T_bound_K (x : ℕ) (hx : 16 ≤ x) {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ a h : ℕ, 2 ≤ h → 4 * h ≤ a →
      (((Nat.primesBelow (a + h)).card : ℝ) - ((Nat.primesBelow a).card : ℝ))
        ≤ C * h / Real.log h) :
    ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x),
        (1 : ℝ) / ((x : ℝ) - q + 1)
      ≤ (4 * C / Real.log 2 + 48) * (1 + Real.log (Real.log (x : ℝ))) := by
  have hT := T_bound x hx hCpos hC
  have hlogJ := log_natLog_le hx
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hllnonneg : 0 ≤ Real.log (Real.log (x : ℝ)) := by
    apply Real.log_nonneg
    linarith [log_ge_two hx]
  have hCnonneg : 0 ≤ C := le_of_lt hCpos
  have hstep : (2 * C / Real.log 2) * (1 + Real.log (Nat.log 2 x : ℝ)) + 48
      ≤ (4 * C / Real.log 2 + 48) * (1 + Real.log (Real.log (x : ℝ))) := by
    have h1 : 1 + Real.log (Nat.log 2 x : ℝ) ≤ Real.log (Real.log (x : ℝ)) + 2 := by
      linarith
    have hc : 0 ≤ 2 * C / Real.log 2 := by positivity
    have h2 : (2 * C / Real.log 2) * (1 + Real.log (Nat.log 2 x : ℝ)) + 48
        ≤ (2 * C / Real.log 2) * (Real.log (Real.log (x : ℝ)) + 2) + 48 := by
      nlinarith [h1, hc]
    have hdiff : (4 * C / Real.log 2 + 48) * (1 + Real.log (Real.log (x : ℝ)))
        - ((2 * C / Real.log 2) * (Real.log (Real.log (x : ℝ)) + 2) + 48)
        = Real.log (Real.log (x : ℝ)) * (2 * C / Real.log 2 + 48) := by
      ring
    have hnonneg : 0 ≤ Real.log (Real.log (x : ℝ)) * (2 * C / Real.log 2 + 48) := by
      apply mul_nonneg hllnonneg
      positivity
    linarith [h2, hdiff, hnonneg]
  linarith [hT, hstep]

lemma eventually_loglog_ratio_real {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ y : ℝ in atTop,
      (Real.log (Real.log y) + 1) / Real.log (y / 2) ≤ eps := by
  have ht1 : Tendsto (fun y : ℝ => Real.log (Real.log y) / Real.log y) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      Real.tendsto_log_atTop
    have h' : Tendsto ((fun x : ℝ => Real.log x / x) ∘ Real.log) atTop (𝓝 0) := by
      simpa [pow_one] using h
    have hfun : (fun y : ℝ => Real.log (Real.log y) / Real.log y)
        = (fun x : ℝ => Real.log x / x) ∘ Real.log := by
      funext y
      simp [Function.comp]
    rw [hfun]
    exact h'
  have ht2 : Tendsto (fun y : ℝ => (1 : ℝ) / Real.log y) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop 1
  have ht : Tendsto (fun y : ℝ =>
      Real.log (Real.log y) / Real.log y + 1 / Real.log y) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  have hev1 : ∀ᶠ y : ℝ in atTop,
      Real.log (Real.log y) / Real.log y + 1 / Real.log y ≤ eps / 2 :=
    ht.eventually (Iic_mem_nhds (by linarith))
  have hev2 : ∀ᶠ y : ℝ in atTop, (16 : ℝ) ≤ y := eventually_ge_atTop 16
  filter_upwards [hev1, hev2] with y h1 hy
  have hypos : 0 < y := by linarith
  have hlogy : (2 : ℝ) ≤ Real.log y := by
    have h16le : Real.log 16 ≤ Real.log y := Real.log_le_log (by norm_num) hy
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
    rw [h16] at h16le
    linarith
  have hloghalf : Real.log (y / 2) = Real.log y - Real.log 2 :=
    Real.log_div (ne_of_gt hypos) (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := log_two_le_one
  have hden : Real.log y / 2 ≤ Real.log (y / 2) := by rw [hloghalf]; linarith
  have hdenpos : 0 < Real.log (y / 2) := by linarith
  have hlogpos : 0 < Real.log y := by linarith
  have hnum_nonneg : 0 ≤ Real.log (Real.log y) + 1 := by
    have : 0 < Real.log (Real.log y) := Real.log_pos (by linarith)
    linarith
  calc (Real.log (Real.log y) + 1) / Real.log (y / 2)
      ≤ (Real.log (Real.log y) + 1) / (Real.log y / 2) :=
        div_le_div_of_nonneg_left hnum_nonneg (by linarith) hden
    _ = 2 * (Real.log (Real.log y) / Real.log y + 1 / Real.log y) := by
        field_simp [ne_of_gt hlogpos]
    _ ≤ 2 * (eps / 2) := by linarith
    _ = eps := by ring

lemma eventually_loglog_ratio_nat {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ x : ℕ in atTop,
      (Real.log (Real.log (x : ℝ)) + 1) / Real.log ((x : ℝ) / 2) ≤ eps := by
  have h := eventually_loglog_ratio_real heps
  exact tendsto_natCast_atTop_atTop.eventually h

/-- Lemma 1 (L5) of the Erdos950 blueprint, conditional on the named missing
short-interval prime bound: the sum is `o(x)`. -/
theorem L5_lemma1_of_shortInterval (hSI : ShortIntervalPrimeBound) :
    ∀ eps : ℝ, 0 < eps → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → S x ≤ eps * x := by
  obtain ⟨C, hCpos, hC⟩ := hSI
  intro eps heps
  set K : ℝ := 4 * C / Real.log 2 + 48 with hK
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKnonneg : 0 ≤ K := by
    rw [hK]; positivity
  have htlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hAev : ∀ᶠ x : ℕ in atTop,
      C0 * (x : ℝ) / (Real.log x * Real.log 2) ≤ (eps / 2) * x := by
    have ht : Tendsto (fun x : ℕ => (C0 / Real.log 2) / Real.log (x : ℝ)) atTop (𝓝 0) :=
      htlog.const_div_atTop (C0 / Real.log 2)
    have hev := ht.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < eps / 2))
    filter_upwards [hev, eventually_ge_atTop 16] with x hx1 hx16
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hx1r : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
    have hlogpos : 0 < Real.log (x : ℝ) := Real.log_pos hx1r
    have heq : C0 * (x : ℝ) / (Real.log x * Real.log 2)
        = ((C0 / Real.log 2) / Real.log (x : ℝ)) * x := by
      field_simp
    rw [heq]
    have := mul_le_mul_of_nonneg_right hx1 (le_of_lt hxpos)
    linarith
  have hKev : ∀ᶠ x : ℕ in atTop,
      ((x : ℝ) / Real.log ((x : ℝ) / 2)) * (K * (1 + Real.log (Real.log (x : ℝ))))
        ≤ (eps / 2) * x := by
    have hKpos : 0 < K + 1 := by linarith
    have hevr := eventually_loglog_ratio_nat (eps := eps / (2 * (K + 1)))
      (by positivity)
    filter_upwards [hevr, eventually_ge_atTop 16] with x hx1 hx16
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hx16r : (16 : ℝ) ≤ x := by exact_mod_cast hx16
    have hlogx : (2 : ℝ) ≤ Real.log (x : ℝ) := log_ge_two hx16
    have hlog2le : Real.log 2 ≤ 1 := log_two_le_one
    have hloghalf : Real.log ((x : ℝ) / 2) = Real.log (x : ℝ) - Real.log 2 :=
      Real.log_div (ne_of_gt hxpos) (by norm_num)
    have hden : Real.log (x : ℝ) / 2 ≤ Real.log ((x : ℝ) / 2) := by
      rw [hloghalf]; linarith
    have hdenpos : 0 < Real.log ((x : ℝ) / 2) := by linarith
    have hll : 0 ≤ Real.log (Real.log (x : ℝ)) := by
      apply Real.log_nonneg; linarith
    have h1 : (Real.log (Real.log (x : ℝ)) + 1) / Real.log ((x : ℝ) / 2)
        ≤ eps / (2 * (K + 1)) := hx1
    have hratio_nonneg : 0 ≤ (1 + Real.log (Real.log (x : ℝ))) / Real.log ((x : ℝ) / 2) := by
      apply div_nonneg _ (le_of_lt hdenpos)
      linarith
    have h2 : K * (1 + Real.log (Real.log (x : ℝ))) / Real.log ((x : ℝ) / 2) ≤ eps / 2 := by
      have heq : K * (1 + Real.log (Real.log (x : ℝ))) / Real.log ((x : ℝ) / 2)
          = K * ((1 + Real.log (Real.log (x : ℝ))) / Real.log ((x : ℝ) / 2)) := by
        field_simp
      rw [heq]
      have h1' : (1 + Real.log (Real.log (x : ℝ))) / Real.log ((x : ℝ) / 2)
          ≤ eps / (2 * (K + 1)) := by simpa [add_comm] using h1
      calc K * ((1 + Real.log (Real.log (x : ℝ))) / Real.log ((x : ℝ) / 2))
          ≤ (K + 1) * ((1 + Real.log (Real.log (x : ℝ))) / Real.log ((x : ℝ) / 2)) := by
            apply mul_le_mul_of_nonneg_right (by linarith) hratio_nonneg
        _ ≤ (K + 1) * (eps / (2 * (K + 1))) := by
            apply mul_le_mul_of_nonneg_left h1' (by linarith)
        _ = eps / 2 := by
            field_simp
    calc ((x : ℝ) / Real.log ((x : ℝ) / 2)) * (K * (1 + Real.log (Real.log (x : ℝ))))
        = x * (K * (1 + Real.log (Real.log (x : ℝ))) / Real.log ((x : ℝ) / 2)) := by
          field_simp
      _ ≤ x * (eps / 2) := by
          apply mul_le_mul_of_nonneg_left h2 (le_of_lt hxpos)
      _ = (eps / 2) * x := by ring
  have hfinal : ∀ᶠ x : ℕ in atTop, S x ≤ eps * x := by
    filter_upwards [hAev, hKev, eventually_ge_atTop 16] with x hA hKx hx16
    have hsplit := S_split x hx16
    have hTK := T_bound_K x hx16 hCpos hC
    have hdenpos : 0 < Real.log ((x : ℝ) / 2) := by
      have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have hx16r : (16 : ℝ) ≤ x := by exact_mod_cast hx16
      have hlogx : (2 : ℝ) ≤ Real.log (x : ℝ) := log_ge_two hx16
      have hlog2le : Real.log 2 ≤ 1 := log_two_le_one
      have hloghalf : Real.log ((x : ℝ) / 2) = Real.log (x : ℝ) - Real.log 2 :=
        Real.log_div (ne_of_gt hxpos) (by norm_num)
      rw [hloghalf]; linarith
    have hB := mul_le_mul_of_nonneg_left hTK (by positivity : 0 ≤ (x : ℝ) / Real.log ((x : ℝ) / 2))
    have hKx' : (x : ℝ) / Real.log ((x : ℝ) / 2) * (K * (1 + Real.log (Real.log (x : ℝ))))
        ≤ (eps / 2) * x := hKx
    linarith [hsplit, hA, hB, hKx']
  rw [Filter.eventually_atTop] at hfinal
  obtain ⟨X, hX⟩ := hfinal
  exact ⟨X, fun x hx => hX x hx⟩

end

end Erdos950L5

namespace Erdos950L5

lemma primesBelow_diff_eq_primeCounting (a h : ℕ) (ha : 1 ≤ a) :
    (((Nat.primesBelow (a + h)).card : ℝ) - ((Nat.primesBelow a).card : ℝ))
      = ((Nat.primeCounting ((a - 1) + h) : ℝ) - (Nat.primeCounting (a - 1) : ℝ)) := by
  have h1 : ((Nat.primesBelow (a + h)).card : ℝ)
      = (Nat.primeCounting (a + h - 1) : ℝ) := by
    rw [Nat.primesBelow_card_eq_primeCounting', ← Nat.primeCounting_sub_one]
  have h2 : ((Nat.primesBelow a).card : ℝ)
      = (Nat.primeCounting (a - 1) : ℝ) := by
    rw [Nat.primesBelow_card_eq_primeCounting', ← Nat.primeCounting_sub_one]
  rw [h1, h2]
  have heq : a + h - 1 = (a - 1) + h := by omega
  rw [heq]

lemma interval_bound_primesBelow_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ a : ℕ,
      (((Nat.primesBelow (a + H)).card : ℝ) - ((Nat.primesBelow a).card : ℝ))
        ≤ C * (H : ℝ) / (Real.log (Real.log (H : ℝ))) ^ (0.6 : ℝ) := by
  obtain ⟨C, hCpos, hint⟩ := Erdos950L4b.interval_bound_eventually
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hint, Filter.eventually_ge_atTop (1 : ℕ)] with H hH hH1
  intro a
  by_cases ha : a = 0
  · subst a
    have hcardle : ((Nat.primesBelow H).card : ℝ) ≤ (Nat.primeCounting H : ℝ) := by
      rw [Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ]
      exact_mod_cast (Nat.monotone_primeCounting' (Nat.le_succ H))
    have hpc0 : (Nat.primeCounting 0 : ℝ) = 0 := by
      simp [Nat.primeCounting]
    have h0 := hH 0
    simp only [zero_add] at h0
    rw [hpc0] at h0
    have hcard0 : ((Nat.primesBelow (0 + H)).card : ℝ) = ((Nat.primesBelow H).card : ℝ) := by simp
    rw [hcard0]
    linarith
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
    rw [primesBelow_diff_eq_primeCounting a H ha1]
    exact hH (a - 1)

lemma shell_card_le_trivial (x j : ℕ) :
    ((((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
        (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))).card : ℝ)
      ≤ ((2 ^ j : ℕ) : ℝ) := by
  let A := ((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
      (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))
  have hinj : Set.InjOn (fun q : ℕ => x - q + 1) A := by
    intro a ha b hb hab
    have hax : a < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have hbx : b < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    have : x - a + 1 = x - b + 1 := hab
    omega
  have himg : A.image (fun q : ℕ => x - q + 1) ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
    simp only [A, Finset.mem_filter] at hq
    exact Finset.mem_Ico.mpr ⟨hq.2.1, hq.2.2⟩
  have hcard : A.card ≤ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hIco : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j := by
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    rw [Nat.card_Ico, hpow]
    exact Nat.add_sub_cancel _ _
  exact_mod_cast hcard.trans_eq hIco

lemma shell_count_le_ll {x j H0 : ℕ} {C1 : ℝ} (hx : 16 ≤ x) (hj1 : 1 ≤ j)
    (hjJ : j ≤ Nat.log 2 x) (hgood : 8 * 2 ^ j ≤ x + 1)
    (hH0j : H0 ≤ 2 ^ j)
    (hC : ∀ a H : ℕ, H0 ≤ H → 4 * H ≤ a →
      (((Nat.primesBelow (a + H)).card : ℝ) - ((Nat.primesBelow a).card : ℝ))
        ≤ C1 * H / (Real.log (Real.log (H : ℝ))) ^ (0.6 : ℝ)) :
    ((((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
        (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))).card : ℝ)
      ≤ C1 * ((2 ^ j : ℕ) : ℝ) / (Real.log (Real.log ((2 ^ j : ℕ) : ℝ))) ^ (0.6 : ℝ) := by
  set h := 2 ^ j with hh
  set a0 := x + 2 - 2 * h with ha0
  have hh2 : 2 ≤ h := by
    have h1 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    have : (2 : ℕ) = 2 ^ 1 := by norm_num
    rw [this] at h1
    exact h1
  have hhpos : 0 < h := by omega
  have h4 : 4 * h ≤ a0 := by
    have h1 : 2 * h ≤ x + 2 := by omega
    omega
  have hmono : Nat.primesBelow a0 ⊆ Nat.primesBelow (a0 + h) :=
    Nat.primesBelow_mono (Nat.le_add_right a0 h)
  have hsub : ((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
        (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))
      ⊆ Nat.primesBelow (a0 + h) \ Nat.primesBelow a0 := by
    intro q hq
    simp only [Finset.mem_filter] at hq
    obtain ⟨⟨hqP, hnot⟩, hd1, hd2⟩ := hq
    have hqlt : q < x := Nat.lt_of_mem_primesBelow hqP
    have hqprime : q.Prime := Nat.prime_of_mem_primesBelow hqP
    have h2q : x < 2 * q := by omega
    have hqle : q ≤ x + 1 - h := by omega
    have hqge : a0 ≤ q := by omega
    rw [Finset.mem_sdiff]
    constructor
    · exact Nat.mem_primesBelow.mpr ⟨by omega, hqprime⟩
    · intro hmem
      have hlt : q < a0 := Nat.lt_of_mem_primesBelow hmem
      omega
  have hcardle : (Nat.primesBelow a0).card ≤ (Nat.primesBelow (a0 + h)).card :=
    Finset.card_le_card hmono
  have hdiff := hC a0 h hH0j h4
  calc ((((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
        (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))).card : ℝ)
      ≤ ((Nat.primesBelow (a0 + h) \ Nat.primesBelow a0).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = ((Nat.primesBelow (a0 + h)).card : ℝ) - ((Nat.primesBelow a0).card : ℝ) := by
        have hc : (Nat.primesBelow (a0 + h) \ Nat.primesBelow a0).card
            = (Nat.primesBelow (a0 + h)).card - (Nat.primesBelow a0).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hmono]
        rw [hc, Nat.cast_sub hcardle]
    _ ≤ C1 * h / (Real.log (Real.log (h : ℝ))) ^ (0.6 : ℝ) := hdiff
    _ = C1 * ((2 ^ j : ℕ) : ℝ) / (Real.log (Real.log ((2 ^ j : ℕ) : ℝ))) ^ (0.6 : ℝ) := by rw [hh]

lemma T_bound_ll (H0 : ℕ) (hH0 : 1 ≤ H0) {C1 : ℝ} (hC1pos : 0 < C1)
    (hCll : ∀ a H : ℕ, H0 ≤ H → 4 * H ≤ a →
      (((Nat.primesBelow (a + H)).card : ℝ) - ((Nat.primesBelow a).card : ℝ))
        ≤ C1 * H / (Real.log (Real.log (H : ℝ))) ^ (0.6 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℕ, 16 ≤ x →
      ∑ q ∈ (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x),
          (1 : ℝ) / ((x : ℝ) - q + 1)
        ≤ K * ((Nat.log 2 x : ℕ) : ℝ) / (Real.log (Nat.log 2 x : ℝ)) ^ (0.6 : ℝ) := by
  obtain ⟨Csh, hCshpos, hCsh⟩ := Erdos950L4b.sum_shell_loglog_le
  let k0 : ℕ := max (Nat.log 2 H0 + 1) 5
  let K : ℝ := 2 * (k0 : ℝ) + 48 + 2 * C1 * Csh
  have hKpos : 0 < K := by
    have hk0 : (0 : ℝ) ≤ k0 := by positivity
    have h1 : 0 < C1 := hC1pos
    have h2 : 0 < Csh := hCshpos
    positivity
  refine ⟨K, hKpos, ?_⟩
  intro x hx
  set s := (Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x) with hs
  set J := Nat.log 2 x with hJ
  have hxne : x ≠ 0 := by omega
  have hpowJ : 2 ^ J ≤ x := Nat.pow_log_le_self 2 hxne
  have hxlt : x < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℕ → ℝ := fun j =>
    (((s.filter (fun q => 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1))).card : ℕ) : ℝ)
  have hTrew : ∑ q ∈ s, (1 : ℝ) / ((x : ℝ) - q + 1)
      = ∑ q ∈ s, (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqlt : q < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hq).1
    have hcast : (((x - q + 1 : ℕ)) : ℝ) = (x : ℝ) - q + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (le_of_lt hqlt), Nat.cast_one]
    rw [hcast]
  rw [hTrew]
  have hexp : ∑ q ∈ s, (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ)
      = ∑ q ∈ s, ∑ j ∈ Finset.range (J + 1),
          (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
            then (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqP := (Finset.mem_filter.mp hq).1
    have hqlt : q < x := Nat.lt_of_mem_primesBelow hqP
    have hqge : 1 ≤ q := Nat.one_le_of_lt (Nat.prime_of_mem_primesBelow hqP).one_lt
    have hd1 : 2 ≤ x - q + 1 := by omega
    have hd2 : x - q + 1 < 2 ^ (J + 1) := by omega
    exact (sum_shell_indicator hd1 hd2).symm
  rw [hexp]
  have hstep : ∑ q ∈ s, ∑ j ∈ Finset.range (J + 1),
        (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
          then (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) else 0)
      ≤ ∑ q ∈ s, ∑ j ∈ Finset.range (J + 1),
        (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
          then (2 : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro q hq
    apply Finset.sum_le_sum
    intro j hj
    split_ifs with h
    · have hdj : 2 ^ j ≤ x - q + 1 := h.1
      have hle : (((2 ^ j : ℕ)) : ℝ) ≤ (((x - q + 1 : ℕ)) : ℝ) := by
        exact_mod_cast hdj
      have hpowpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have h1 : (1 : ℝ) / (((x - q + 1 : ℕ)) : ℝ) ≤ 1 / (((2 ^ j : ℕ)) : ℝ) :=
        one_div_le_one_div_of_le hpowpos hle
      have h2 : (1 : ℝ) / (((2 ^ j : ℕ)) : ℝ) ≤ 2 / (((2 ^ j : ℕ)) : ℝ) := by
        apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt hpowpos)
      linarith
    · rfl
  have hswap : ∑ q ∈ s, ∑ j ∈ Finset.range (J + 1),
        (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
          then (2 : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0)
      = ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) / ((2 ^ j : ℕ) : ℝ)) * A j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hcongr : ∀ q ∈ s,
        (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1)
          then (2 : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0)
        = ((2 : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
            (if 2 ^ j ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1) then (1 : ℝ) else 0) := by
      intro q hq
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    simp [A, Finset.sum_const, nsmul_eq_mul]
  have hA0 : A 0 = 0 := by
    have hempty : s.filter (fun q => 2 ^ 0 ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (0 + 1)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq
      have hqlt : q < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hq).1
      simp only [pow_zero, pow_one]
      omega
    simp only [A]
    rw [hempty]
    simp
  have hpeel : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) / ((2 ^ j : ℕ) : ℝ)) * A j
      = ∑ j ∈ Finset.range J, ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1) := by
    rw [Finset.sum_range_succ']
    simp [hA0]
  refine le_trans hstep ?_
  rw [hswap, hpeel]
  have hJ4 : 4 ≤ J := by
    have hpow : 2 ^ 4 ≤ x := by
      have : (16 : ℕ) = 2 ^ 4 := by norm_num
      omega
    exact Nat.le_log_of_pow_le (by norm_num) hpow
  have hJ2 : 2 ≤ J := by omega
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hlogJpos : 0 < Real.log (J : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < J))
  have hJratio : (1 : ℝ) ≤ (J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ) := by
    have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
    have hlogJ_gt1 : (1 : ℝ) < Real.log (J : ℝ) := by
      have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hJ4r
      have hlog4 : (1 : ℝ) < Real.log 4 := by
        have h2 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
          norm_num
        rw [h2]
        linarith [Real.log_two_gt_d9]
      linarith
    have hpow_le : (Real.log (J : ℝ)) ^ (0.6 : ℝ) ≤ (J : ℝ) := by
      have h1 : (Real.log (J : ℝ)) ^ (0.6 : ℝ) ≤ Real.log (J : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (le_of_lt hlogJ_gt1)
          (by norm_num : (0.6 : ℝ) ≤ 1)
        simpa using this
      have h2 : Real.log (J : ℝ) ≤ (J : ℝ) := by
        have := Real.log_le_sub_one_of_pos hJpos
        linarith
      linarith
    have hdenpos : 0 < (Real.log (J : ℝ)) ^ (0.6 : ℝ) := Real.rpow_pos_of_pos hlogJpos _
    rw [le_div_iff₀ hdenpos]
    simpa using hpow_le
  let f : ℕ → ℝ := fun j => ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1)
  have hsum_eq : ∑ j ∈ Finset.range J, ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1)
      = ∑ j ∈ Finset.range J, f j := rfl
  rw [hsum_eq]
  let good : ℕ → Prop := fun j => k0 ≤ j + 1 ∧ 8 * 2 ^ (j + 1) ≤ x + 1
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range J) good f
  rw [← hsplit]
  have hgoodSum : ∑ j ∈ (Finset.range J).filter good, f j
      ≤ 2 * C1 * Csh * (J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ) := by
    have hterm : ∀ j ∈ (Finset.range J).filter good,
        f j ≤ 2 * C1 / (Real.log (Real.log ((2 : ℝ) ^ (j + 1)))) ^ (0.6 : ℝ) := by
      intro j hj
      obtain ⟨hjrange, hk0le, hgoodj⟩ := Finset.mem_filter.mp hj
      have hjJ : j < J := Finset.mem_range.mp hjrange
      have hjJ' : j + 1 ≤ J := by omega
      have hk0le' : k0 ≤ j + 1 := hk0le
      have hH0j : H0 ≤ 2 ^ (j + 1) := by
        have hH0lt : H0 < 2 ^ (Nat.log 2 H0 + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) H0
        have hk0ge : Nat.log 2 H0 + 1 ≤ k0 := le_max_left _ _
        have hpow : 2 ^ (Nat.log 2 H0 + 1) ≤ 2 ^ (j + 1) :=
          Nat.pow_le_pow_right (by norm_num : 0 < 2) (le_trans hk0ge hk0le')
        omega
      have hshell := shell_count_le_ll (x := x) (j := j + 1) (H0 := H0) hx (by omega) hjJ' hgoodj hH0j hCll
      have hlogeq : ((2 ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by push_cast; ring
      have hlogllpos : 0 < Real.log (Real.log ((2 : ℝ) ^ (j + 1))) := by
        have hbasepos : 0 < Real.log ((2 : ℝ) ^ (j + 1)) := by
          rw [Real.log_pow]
          have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        apply Real.log_pos
        rw [Real.log_pow]
        have h4 : (4 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          have hk05 : 5 ≤ k0 := le_max_right _ _
          have h5 : 4 ≤ j + 1 := by omega
          exact_mod_cast h5
        have hlog2gt : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
        nlinarith
      have hdenpos : 0 < (Real.log (Real.log ((2 : ℝ) ^ (j + 1)))) ^ (0.6 : ℝ) :=
        Real.rpow_pos_of_pos hlogllpos _
      have hAshell : A (j + 1)
          = ((((Nat.primesBelow x).filter (fun q => ¬ 2 * q ≤ x)).filter
              (fun q => 2 ^ (j + 1) ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1 + 1))).card : ℝ) := by
        simp only [A, hs]
      have hshell' : A (j + 1)
          ≤ C1 * ((2 ^ (j + 1) : ℕ) : ℝ) /
              (Real.log (Real.log ((2 ^ (j + 1) : ℕ) : ℝ))) ^ (0.6 : ℝ) := by
        rw [hAshell]; exact hshell
      calc f j
          = ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1) := rfl
        _ ≤ ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) *
              (C1 * ((2 ^ (j + 1) : ℕ) : ℝ) /
                (Real.log (Real.log ((2 ^ (j + 1) : ℕ) : ℝ))) ^ (0.6 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hshell' (by positivity)
        _ = 2 * C1 / (Real.log (Real.log ((2 ^ (j + 1) : ℕ) : ℝ))) ^ (0.6 : ℝ) := by
            have hpowpos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
            have hdenpos2 : 0 < (Real.log (Real.log ((2 ^ (j + 1) : ℕ) : ℝ))) ^ (0.6 : ℝ) := by
              rw [hlogeq]; exact hdenpos
            field_simp [hpowpos.ne', hdenpos2.ne']
        _ = 2 * C1 / (Real.log (Real.log ((2 : ℝ) ^ (j + 1)))) ^ (0.6 : ℝ) := by
            rw [hlogeq]
    calc ∑ j ∈ (Finset.range J).filter good, f j
        ≤ ∑ j ∈ (Finset.range J).filter good,
            2 * C1 / (Real.log (Real.log ((2 : ℝ) ^ (j + 1)))) ^ (0.6 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = 2 * C1 * ∑ j ∈ (Finset.range J).filter good,
            1 / (Real.log (Real.log ((2 : ℝ) ^ (j + 1)))) ^ (0.6 : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          field_simp
      _ ≤ 2 * C1 * ∑ j ∈ Finset.Ico 4 J,
            1 / (Real.log (Real.log ((2 : ℝ) ^ (j + 1)))) ^ (0.6 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub : (Finset.range J).filter good ⊆ Finset.Ico 4 J := by
            intro j hj
            obtain ⟨hjrange, hk0le, _⟩ := Finset.mem_filter.mp hj
            have hjJ : j < J := Finset.mem_range.mp hjrange
            have hk05 : 5 ≤ k0 := le_max_right _ _
            exact Finset.mem_Ico.mpr ⟨by omega, hjJ⟩
          have hnonneg : ∀ j ∈ Finset.Ico 4 J,
              0 ≤ 1 / (Real.log (Real.log ((2 : ℝ) ^ (j + 1)))) ^ (0.6 : ℝ) := by
            intro j hj
            simp only [Finset.mem_Ico] at hj
            obtain ⟨hpos, _⟩ := Erdos950L4b.loglog_two_pow_ge j hj.1
            have hden : 0 < (Real.log (Real.log ((2 : ℝ) ^ (j + 1)))) ^ (0.6 : ℝ) :=
              Real.rpow_pos_of_pos hpos _
            positivity
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj1 hj2 => hnonneg j hj1)
      _ ≤ 2 * C1 * (Csh * (J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (hCsh J hJ2) (by positivity)
      _ = 2 * C1 * Csh * (J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ) := by ring
  have hnotgood : ∑ j ∈ (Finset.range J).filter (fun j => ¬ good j), f j ≤ 2 * (k0 : ℝ) + 48 := by
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      ((Finset.range J).filter (fun j => ¬ good j)) (fun j => j + 1 < k0) f
    rw [← hsplit2]
    have hsmall : ∑ j ∈ ((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => j + 1 < k0), f j
        ≤ 2 * (k0 : ℝ) := by
      have hterm : ∀ j ∈ ((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => j + 1 < k0),
          f j ≤ 2 := by
        intro j hj
        have htriv := shell_card_le_trivial x (j + 1)
        have htriv' : A (j + 1) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
          simp only [A, hs]; exact htriv
        have hpowpos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
        calc f j = ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1) := rfl
          _ ≤ ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * ((2 ^ (j + 1) : ℕ) : ℝ) := by
              apply mul_le_mul_of_nonneg_left htriv' (by positivity)
          _ = 2 := by field_simp [hpowpos.ne']
      have hcard : (((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => j + 1 < k0)).card ≤ k0 := by
        have hsub : ((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => j + 1 < k0)
            ⊆ Finset.range k0 := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          omega
        calc _ ≤ (Finset.range k0).card := Finset.card_le_card hsub
          _ = k0 := Finset.card_range k0
      calc ∑ j ∈ ((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => j + 1 < k0), f j
          ≤ ∑ _j ∈ ((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => j + 1 < k0), (2 : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => j + 1 < k0)).card : ℝ) * 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k0 : ℝ) * 2 := by
            have hc : ((((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => j + 1 < k0)).card : ℝ) ≤ (k0 : ℝ) := by
              exact_mod_cast hcard
            nlinarith
        _ = 2 * (k0 : ℝ) := by ring
    have hrest : ∑ j ∈ ((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => ¬ j + 1 < k0), f j
        ≤ 48 := by
      have hsubset : ((Finset.range J).filter (fun j => ¬ good j)).filter (fun j => ¬ j + 1 < k0)
          ⊆ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1) := by
        intro j hj
        simp only [Finset.mem_filter] at hj ⊢
        obtain ⟨⟨hjrange, hng⟩, hge⟩ := hj
        refine ⟨hjrange, ?_⟩
        intro hgoodj
        apply hng
        constructor
        · have : k0 ≤ j + 1 := by omega
          exact this
        · exact hgoodj
      have hnonneg : ∀ j ∈ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1),
          0 ≤ f j := by
        intro j hj
        simp only [f, A, hs]
        positivity
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j hj1 hj2 => hnonneg j hj1)
      -- the hbad block proves exactly the right-hand bound
      have hbad : ∑ j ∈ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1),
          ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1) ≤ 48 := by
        have hcardbad : ((Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)).card ≤ 3 := by
          have hsub : (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)
              ⊆ Finset.Ico (J - 3) J := by
            intro j hj
            obtain ⟨hjrange, hjbad⟩ := Finset.mem_filter.mp hj
            have hjl : j < J := Finset.mem_range.mp hjrange
            have hgood_of : j + 4 ≤ J → 8 * 2 ^ (j + 1) ≤ x + 1 := by
              intro hle
              have hpow : 2 ^ (j + 4) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hle
              have heq : 2 ^ (j + 4) = 8 * 2 ^ (j + 1) := by
                rw [show j + 4 = (j + 1) + 3 by omega, pow_add]
                norm_num
                ring
              calc 8 * 2 ^ (j + 1) = 2 ^ (j + 4) := heq.symm
                _ ≤ 2 ^ J := hpow
                _ ≤ x := hpowJ
                _ ≤ x + 1 := Nat.le_succ x
            have hcontra : ¬ (j + 4 ≤ J) := by
              intro hle
              exact hjbad (hgood_of hle)
            exact Finset.mem_Ico.mpr ⟨by omega, hjl⟩
          calc ((Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)).card
              ≤ (Finset.Ico (J - 3) J).card := Finset.card_le_card hsub
            _ = J - (J - 3) := Nat.card_Ico _ _
            _ ≤ 3 := by omega
        have htermbad : ∀ j ∈ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1),
            ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1) ≤ 16 := by
          intro j hj
          obtain ⟨hjrange, hjbad⟩ := Finset.mem_filter.mp hj
          have hxbad : x + 1 < 8 * 2 ^ (j + 1) := by omega
          have hAle : A (j + 1) ≤ (x : ℝ) := by
            have hcardle : A (j + 1) ≤ ((s.card : ℕ) : ℝ) := by
              have h1 : (((s.filter (fun q => 2 ^ (j + 1) ≤ x - q + 1 ∧ x - q + 1 < 2 ^ (j + 1 + 1))).card : ℕ) : ℝ)
                  ≤ ((s.card : ℕ) : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
              simpa [A] using h1
            have hscard : ((s.card : ℕ) : ℝ) ≤ (x : ℝ) := by
              have h1 : s.card ≤ x := by
                have hsub2 : s ⊆ Finset.range x := by
                  intro q hq
                  have hqlt : q < x := Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hq).1
                  exact Finset.mem_range.mpr hqlt
                calc s.card ≤ (Finset.range x).card := Finset.card_le_card hsub2
                  _ = x := Finset.card_range x
              exact_mod_cast h1
            linarith
          have hxle : (x : ℝ) < 8 * ((2 ^ (j + 1) : ℕ) : ℝ) := by
            have : (x : ℝ) + 1 < 8 * ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hxbad
            linarith
          calc ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1)
              ≤ ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * (x : ℝ) := by
                  apply mul_le_mul_of_nonneg_left hAle (by positivity)
            _ ≤ ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * (8 * ((2 ^ (j + 1) : ℕ) : ℝ)) := by
                  apply mul_le_mul_of_nonneg_left (le_of_lt hxle) (by positivity)
            _ = 16 := by field_simp; ring
        calc ∑ j ∈ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1),
              ((2 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) * A (j + 1)
            ≤ ∑ _j ∈ (Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1), (16 : ℝ) :=
              Finset.sum_le_sum htermbad
          _ = (((Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)).card : ℝ) * 16 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * 16 := by
              have h1 : (((Finset.range J).filter (fun j => ¬ 8 * 2 ^ (j + 1) ≤ x + 1)).card : ℝ) ≤ 3 := by
                exact_mod_cast hcardbad
              nlinarith
          _ = 48 := by norm_num
      exact hle.trans hbad
    exact add_le_add hsmall hrest
  have hsum_le := add_le_add hgoodSum hnotgood
  have hKdef : K = 2 * (k0 : ℝ) + 48 + 2 * C1 * Csh := rfl
  have hA_nonneg : 0 ≤ 2 * (k0 : ℝ) + 48 := by positivity
  have hR : (1 : ℝ) ≤ (J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ) := hJratio
  have hbound : 2 * (k0 : ℝ) + 48 + 2 * C1 * Csh * (J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ)
      ≤ K * (J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ) := by
    have h1 : (2 * (k0 : ℝ) + 48) ≤ (2 * (k0 : ℝ) + 48) *
        ((J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hR hA_nonneg
      linarith
    have hL : 2 * (k0 : ℝ) + 48 + 2 * C1 * Csh * (J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ)
        = (2 * (k0 : ℝ) + 48) + (2 * C1 * Csh) * ((J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ)) := by ring
    have hRHS : (2 * (k0 : ℝ) + 48 + 2 * C1 * Csh) * (J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ)
        = (2 * (k0 : ℝ) + 48 + 2 * C1 * Csh) * ((J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ)) := by ring
    rw [hKdef, hL, hRHS]
    calc (2 * (k0 : ℝ) + 48) + (2 * C1 * Csh) * ((J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ))
        ≤ (2 * (k0 : ℝ) + 48) * ((J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ))
            + (2 * C1 * Csh) * ((J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ)) := by linarith [h1]
      _ = (2 * (k0 : ℝ) + 48 + 2 * C1 * Csh) * ((J : ℝ) / (Real.log (J : ℝ)) ^ (0.6 : ℝ)) := by ring
  linarith [hsum_le, hbound]


lemma eventually_inv_loglog_rpow_le (A eps : ℝ) (hA : 0 ≤ A) (heps : 0 < eps) :
    ∀ᶠ x : ℕ in atTop, A / (Real.log (Real.log (x : ℝ))) ^ (0.6 : ℝ) ≤ eps := by
  have ht : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact Real.tendsto_log_atTop.comp h1
  have hr : Tendsto (fun x : ℕ => (Real.log (Real.log (x : ℝ))) ^ (0.6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.6)).comp ht
  have hev : ∀ᶠ x : ℕ in atTop,
      max (A / eps) 1 ≤ (Real.log (Real.log (x : ℝ))) ^ (0.6 : ℝ) :=
    (Filter.tendsto_atTop.mp hr) _
  filter_upwards [hev] with x hx
  have hdenpos : 0 < (Real.log (Real.log (x : ℝ))) ^ (0.6 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Real.log (Real.log (x : ℝ))) ^ (0.6 : ℝ) :=
      le_trans (le_max_right _ _) hx
    linarith
  have hAle : A ≤ eps * (Real.log (Real.log (x : ℝ))) ^ (0.6 : ℝ) := by
    have h1 : A / eps ≤ (Real.log (Real.log (x : ℝ))) ^ (0.6 : ℝ) :=
      le_trans (le_max_left _ _) hx
    rw [div_le_iff₀ heps] at h1
    linarith
  rw [div_le_iff₀ hdenpos]
  linarith

lemma T_ratio_eventually (K eps : ℝ) (hK : 0 < K) (heps : 0 < eps) :
    ∀ᶠ x : ℕ in atTop,
      ((x : ℝ) / Real.log ((x : ℝ) / 2)) *
        (K * ((Nat.log 2 x : ℕ) : ℝ) / (Real.log (Nat.log 2 x : ℝ)) ^ (0.6 : ℝ))
        ≤ (eps / 2) * (x : ℝ) := by
  have ht : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact Real.tendsto_log_atTop.comp h1
  have hy_big : ∀ᶠ x : ℕ in atTop, 2 * Real.log 2 ≤ Real.log (Real.log (x : ℝ)) :=
    (Filter.tendsto_atTop.mp ht) _
  have hinv := eventually_inv_loglog_rpow_le (8 * K) (eps / 2) (by positivity) (by positivity)
  filter_upwards [hy_big, hinv, Filter.eventually_ge_atTop (16 : ℕ)] with x hy hInv hx16
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hL2 : (2 : ℝ) ≤ Real.log (x : ℝ) := log_ge_two hx16
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := log_two_le_one
  have hlog2gehalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  let L := Real.log (x : ℝ)
  let Jn := Nat.log 2 x
  let J : ℝ := (Jn : ℝ)
  let y := Real.log L
  have hLpos' : 0 < L := hLpos
  have hypos : 0 < y := by linarith [hy, hlog2pos]
  have hJle : J ≤ 2 * L := by
    have hxne : x ≠ 0 := by omega
    have hpow := Nat.pow_log_le_self 2 hxne
    have hcast : ((2 ^ Jn : ℕ) : ℝ) = (2 : ℝ) ^ Jn := by push_cast; ring
    have hle : ((2 ^ Jn : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpow
    have hpos : 0 < ((2 ^ Jn : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_log hpos hle
    rw [hcast, Real.log_pow] at hlog
    have hdiv : J ≤ L / Real.log 2 := by
      rw [le_div_iff₀ hlog2pos]
      simpa [J, L] using hlog
    have hdivle : L / Real.log 2 ≤ 2 * L := by
      rw [div_le_iff₀ hlog2pos]
      nlinarith [hLpos, hlog2gehalf, hlog2pos]
    linarith
  have hJge : L / 2 ≤ J := by
    have hxlt : x < 2 ^ (Jn + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have hxltR : (x : ℝ) < ((2 ^ (Jn + 1) : ℕ) : ℝ) := by exact_mod_cast hxlt
    have hloglt := Real.log_lt_log hxpos hxltR
    have hcast : ((2 ^ (Jn + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (Jn + 1) := by push_cast; ring
    rw [hcast, Real.log_pow] at hloglt
    have hJ4 : (4 : ℝ) ≤ J := by
      have hpow : 2 ^ 4 ≤ x := by
        have : (16 : ℕ) = 2 ^ 4 := by norm_num
        omega
      have h4 : 4 ≤ Jn := Nat.le_log_of_pow_le (by norm_num) hpow
      have h4R : (4 : ℝ) ≤ (Jn : ℝ) := by exact_mod_cast h4
      simpa [J] using h4R
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have hle2 : J + 1 ≤ 2 * J := by linarith
    have hbound : L < 2 * J := by
      have h1 : ((Jn + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 * J) * 1 := by
        apply mul_le_mul
        · push_cast; linarith
        · exact hlog2le1
        · exact le_of_lt hlog2pos
        · positivity
      push_cast at hloglt
      nlinarith [hloglt, h1]
    linarith
  have hJpos : 0 < J := by linarith [hJge, hLpos]
  have hlogJge : y / 2 ≤ Real.log J := by
    have hlogJ_ge_log : Real.log (L / 2) ≤ Real.log J :=
      Real.log_le_log (by positivity) hJge
    have hlogdiv : Real.log (L / 2) = y - Real.log 2 := by
      rw [Real.log_div hLpos.ne' (by norm_num)]
    rw [hlogdiv] at hlogJ_ge_log
    linarith [hy]
  have hlogJpos : 0 < Real.log J := by linarith [hlogJge, hypos]
  have hlogx2 : Real.log ((x : ℝ) / 2) = L - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hxpos) (by norm_num)]
  have hlogx2_ge : L / 2 ≤ Real.log ((x : ℝ) / 2) := by
    rw [hlogx2]; linarith [hL2, hlog2le1]
  have hlogx2pos : 0 < Real.log ((x : ℝ) / 2) := by linarith [hlogx2_ge, hLpos]
  have hdenpos : 0 < (Real.log J) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos hlogJpos _) hlogx2pos
  have hy_pow_pos : 0 < y ^ (0.6 : ℝ) := Real.rpow_pos_of_pos hypos _
  have hpow_div : y ^ (0.6 : ℝ) / 2 ≤ (y / 2) ^ (0.6 : ℝ) := by
    rw [Real.div_rpow (le_of_lt hypos) (by norm_num)]
    have h2pow_le : (2 : ℝ) ^ (0.6 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (0.6 : ℝ) ≤ 1)
      simpa using this
    have h2pow_pos : 0 < (2 : ℝ) ^ (0.6 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    exact div_le_div_of_nonneg_left (le_of_lt hy_pow_pos) h2pow_pos h2pow_le
  have hlogJpow_ge : (y / 2) ^ (0.6 : ℝ) ≤ (Real.log J) ^ (0.6 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hlogJge (by norm_num)
  have hden_ge : y ^ (0.6 : ℝ) * L / 4 ≤ (Real.log J) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2) := by
    have hcalc : y ^ (0.6 : ℝ) * L / 4 = (y ^ (0.6 : ℝ) / 2) * (L / 2) := by ring
    rw [hcalc]
    calc (y ^ (0.6 : ℝ) / 2) * (L / 2)
        ≤ (y / 2) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2) :=
          mul_le_mul hpow_div hlogx2_ge (by positivity) (by positivity)
      _ ≤ (Real.log J) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hlogJpow_ge hlogx2pos.le
  have hsmallpos : 0 < y ^ (0.6 : ℝ) * L / 4 := by positivity
  have hratio_le :
      K * J / ((Real.log J) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2)) ≤ (8 * K) / y ^ (0.6 : ℝ) := by
    have hnum_le : K * J ≤ K * (2 * L) := mul_le_mul_of_nonneg_left hJle hK.le
    have hA : 0 ≤ K * (2 * L) := by positivity
    have h1 : K * J / ((Real.log J) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2))
        ≤ K * (2 * L) / ((Real.log J) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2)) :=
      div_le_div_of_nonneg_right hnum_le hdenpos.le
    have h2 : K * (2 * L) / ((Real.log J) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2))
        ≤ K * (2 * L) / (y ^ (0.6 : ℝ) * L / 4) :=
      div_le_div_of_nonneg_left hA hsmallpos hden_ge
    have h3 : K * (2 * L) / (y ^ (0.6 : ℝ) * L / 4) = (8 * K) / y ^ (0.6 : ℝ) := by
      field_simp [hy_pow_pos.ne', hLpos.ne']
      ring
    linarith
  have hratio_eps : K * J / ((Real.log J) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2)) ≤ eps / 2 :=
    le_trans hratio_le hInv
  calc ((x : ℝ) / Real.log ((x : ℝ) / 2)) *
        (K * ((Nat.log 2 x : ℕ) : ℝ) / (Real.log (Nat.log 2 x : ℝ)) ^ (0.6 : ℝ))
      = (x : ℝ) * (K * J / ((Real.log J) ^ (0.6 : ℝ) * Real.log ((x : ℝ) / 2))) := by
        simp only [J, Jn]
        field_simp [hlogx2pos.ne']
    _ ≤ (x : ℝ) * (eps / 2) := mul_le_mul_of_nonneg_left hratio_eps hxpos.le
    _ = (eps / 2) * (x : ℝ) := by ring

theorem L5b_lemma1_ox :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ x : ℕ in atTop, S x ≤ eps * (x : ℝ) := by
  intro eps heps
  obtain ⟨C1, hC1pos, hCll⟩ := interval_bound_primesBelow_eventually
  obtain ⟨H0raw, hH0raw⟩ := Filter.eventually_atTop.mp hCll
  let H0 := max H0raw 1
  have hH0 : 1 ≤ H0 := le_max_right _ _
  have hCll' : ∀ a H : ℕ, H0 ≤ H → 4 * H ≤ a →
      (((Nat.primesBelow (a + H)).card : ℝ) - ((Nat.primesBelow a).card : ℝ))
        ≤ C1 * H / (Real.log (Real.log (H : ℝ))) ^ (0.6 : ℝ) := by
    intro a H hH h4
    exact hH0raw H (le_trans (le_max_left _ _) hH) a
  obtain ⟨K, hKpos, hKbound⟩ := T_bound_ll H0 hH0 hC1pos hCll'
  have hAev : ∀ᶠ x : ℕ in atTop, C0 * (x : ℝ) / (Real.log x * Real.log 2) ≤ (eps / 2) * x := by
    have htlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun x : ℕ => (C0 / Real.log 2) / Real.log (x : ℝ)) atTop (𝓝 0) :=
      htlog.const_div_atTop (C0 / Real.log 2)
    have hev := ht.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < eps / 2))
    filter_upwards [hev, eventually_ge_atTop 16] with x hx1 hx16
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hx1r : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
    have hlogpos : 0 < Real.log (x : ℝ) := Real.log_pos hx1r
    have heq : C0 * (x : ℝ) / (Real.log x * Real.log 2)
        = ((C0 / Real.log 2) / Real.log (x : ℝ)) * x := by field_simp
    rw [heq]
    have := mul_le_mul_of_nonneg_right hx1 (le_of_lt hxpos)
    linarith
  have hTev := T_ratio_eventually K eps hKpos heps
  have hfinal : ∀ᶠ x : ℕ in atTop, S x ≤ eps * x := by
    filter_upwards [hAev, hTev, eventually_ge_atTop 16] with x hA hT hx16
    have hsplit := S_split x hx16
    have hTK := hKbound x hx16
    have hdenpos : 0 < Real.log ((x : ℝ) / 2) := by
      have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have hx16r : (16 : ℝ) ≤ x := by exact_mod_cast hx16
      have hlogx : (2 : ℝ) ≤ Real.log (x : ℝ) := log_ge_two hx16
      have hlog2le : Real.log 2 ≤ 1 := log_two_le_one
      have hloghalf : Real.log ((x : ℝ) / 2) = Real.log (x : ℝ) - Real.log 2 :=
        Real.log_div (ne_of_gt hxpos) (by norm_num)
      rw [hloghalf]; linarith
    have hB := mul_le_mul_of_nonneg_left hTK (by positivity : 0 ≤ (x : ℝ) / Real.log ((x : ℝ) / 2))
    linarith [hsplit, hA, hB, hT]
  rw [Filter.eventually_atTop] at hfinal
  obtain ⟨X, hX⟩ := hfinal
  exact Filter.eventually_atTop.mpr ⟨X, fun x hx => hX x hx⟩

end Erdos950L5
