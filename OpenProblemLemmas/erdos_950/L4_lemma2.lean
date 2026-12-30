import Mathlib

open Finset
open scoped BigOperators

/-!
# Erdos950, Lemma L4 (Gorodetsky Lemma 2) — elementary O(x) bound

Blueprint target (Gorodetsky, MathOverflow 508491, Lemma 2):
`∑_{p < q < x} 1/(q - p) = o(x)`.

This file proves the unconditional elementary bound

`∑_{p < q < x} 1/(q - p) ≤ C * x`   (for all x ≥ 16),

with an explicit constant `C = C0 * (1 + 1 / log 16)`.

## Named missing lemma (needed to upgrade O(x) to o(x))

`Brun–Titchmarsh (interval form) / Selberg-sieve interval bound`:
there is an absolute constant `K` such that for all `a : ℕ` and `h ≥ 2`,

`#{p prime : a < p ≤ a + h} ≤ K * h / Real.log h`.

With that bound, summing over dyadic shells `q - p ∈ [2^k, 2^(k+1))` for a fixed
prime `q` gives `∑_{p < q} 1/(q - p) ≤ K * ∑_{k ≤ log q} 1/k = O(log log q)`,
and then `∑_{q < x} O(log log q) ≤ O(π(x) log log x) = o(x)` using the
Chebyshev bound `π(x) ≤ C0 * x / log x` (proved below, matching L3).

The `O(x)` bound below only uses the parity-free injection `p ↦ q - p` and the
harmonic bound `H_{q-1} ≤ 1 + log q`, so it is fully unconditional.
-/

namespace Erdos950L4

noncomputable section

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

lemma card_primesBelow_le (m : ℕ) (hm : 16 ≤ m) :
    ((Nat.primesBelow m).card : ℝ) ≤ C0 * m / Real.log m := by
  have h1 : ((Nat.primesBelow m).card : ℝ) ≤ (Nat.primeCounting m : ℝ) := by
    rw [Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ]
    exact_mod_cast (Nat.monotone_primeCounting' (Nat.le_succ m))
  exact h1.trans (primeCounting_le m hm)

lemma sum_range_one_div_eq_harmonic (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (((i + 1 : ℕ) : ℝ)) = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      ring

/-- `∑_{d=0}^{q-1} 1/d ≤ 1 + log q` (the `d = 0` term is `0` in Lean). -/
lemma sum_range_inv_le (q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ Finset.range q, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Finset.sum_range_succ']
  have hzero : (1 : ℝ) / ((0 : ℕ) : ℝ) = 0 := by simp
  simp only [hzero, add_zero]
  have hharm : ∑ i ∈ Finset.range m, (1 : ℝ) / (((i + 1 : ℕ) : ℝ)) = (harmonic m : ℝ) :=
    sum_range_one_div_eq_harmonic m
  rw [hharm]
  have hbound : (harmonic m : ℝ) ≤ 1 + Real.log m := harmonic_le_one_add_log m
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hlog : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) := by
      apply Real.log_le_log hmpos
      linarith
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- Inner bound: for each `q`, the reciprocal gaps from primes below `q` sum to at most
`1 + log q`. -/
lemma inner_le (q : ℕ) :
    ∑ p ∈ Nat.primesBelow q, (1 : ℝ) / ((q : ℝ) - (p : ℝ)) ≤ 1 + Real.log q := by
  by_cases hq0 : q = 0
  · subst hq0
    simp
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  have hcast : ∀ p ∈ Nat.primesBelow q, ((q : ℝ) - (p : ℝ)) = ((q - p : ℕ) : ℝ) := by
    intro p hp
    have hlt : p < q := Nat.lt_of_mem_primesBelow hp
    rw [Nat.cast_sub (le_of_lt hlt)]
  have hsum1 : ∑ p ∈ Nat.primesBelow q, (1 : ℝ) / ((q : ℝ) - (p : ℝ))
      = ∑ p ∈ Nat.primesBelow q, (1 : ℝ) / (((q - p : ℕ)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hcast p hp]
  have hinj : Set.InjOn (fun p : ℕ => q - p) (Nat.primesBelow q) := by
    intro a ha b hb hab
    have ha' : a < q := Nat.lt_of_mem_primesBelow ha
    have hb' : b < q := Nat.lt_of_mem_primesBelow hb
    have hab' : q - a = q - b := hab
    have h1 : q - (q - a) = a := Nat.sub_sub_self (le_of_lt ha')
    have h2 : q - (q - b) = b := Nat.sub_sub_self (le_of_lt hb')
    rw [← h1, ← h2, hab']
  have himg : (Nat.primesBelow q).image (fun p => q - p) ⊆ Finset.range q := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    have hlt : p < q := Nat.lt_of_mem_primesBelow hp
    have hp2 : 0 < p := (Nat.prime_of_mem_primesBelow hp).pos
    exact Finset.mem_range.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hq0) hp2)
  have hsum2 : ∑ p ∈ Nat.primesBelow q, (1 : ℝ) / (((q - p : ℕ)) : ℝ)
      = ∑ d ∈ (Nat.primesBelow q).image (fun p => q - p), (1 : ℝ) / (d : ℝ) := by
    rw [Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) hinj]
  have hsum3 : ∑ d ∈ (Nat.primesBelow q).image (fun p => q - p), (1 : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ Finset.range q, (1 : ℝ) / (d : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg himg
    intro d _ _
    positivity
  calc ∑ p ∈ Nat.primesBelow q, (1 : ℝ) / ((q : ℝ) - (p : ℝ))
      = ∑ p ∈ Nat.primesBelow q, (1 : ℝ) / (((q - p : ℕ)) : ℝ) := hsum1
    _ = ∑ d ∈ (Nat.primesBelow q).image (fun p => q - p), (1 : ℝ) / (d : ℝ) := hsum2
    _ ≤ ∑ d ∈ Finset.range q, (1 : ℝ) / (d : ℝ) := hsum3
    _ ≤ 1 + Real.log q := sum_range_inv_le q hq1

/-- Elementary bound: `∑_{q < x} ∑_{p < q} 1/(q - p) ≤ C * x` for all `x ≥ 16`. -/
theorem L4_bound_aux (x : ℕ) (hx : 16 ≤ x) :
    ∑ q ∈ Nat.primesBelow x, ∑ p ∈ Nat.primesBelow q,
        (1 : ℝ) / ((q : ℝ) - (p : ℝ))
      ≤ C0 * (1 + 1 / Real.log 16) * x := by
  have hx16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hstep : ∑ q ∈ Nat.primesBelow x, ∑ p ∈ Nat.primesBelow q,
        (1 : ℝ) / ((q : ℝ) - (p : ℝ))
      ≤ ∑ q ∈ Nat.primesBelow x, (1 + Real.log x) := by
    apply Finset.sum_le_sum
    intro q hq
    refine (inner_le q).trans ?_
    have hqlt : q < x := Nat.lt_of_mem_primesBelow hq
    have hqprime : q.Prime := Nat.prime_of_mem_primesBelow hq
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hle : Real.log q ≤ Real.log x := Real.log_le_log hqpos (by exact_mod_cast hqlt.le)
    linarith
  have hcard : ((Nat.primesBelow x).card : ℝ) ≤ C0 * x / Real.log x :=
    card_primesBelow_le x hx
  have hcard_nonneg : (0 : ℝ) ≤ (Nat.primesBelow x).card := by positivity
  have hsum_eq : ∑ q ∈ Nat.primesBelow x, (1 + Real.log x)
      = ((Nat.primesBelow x).card : ℝ) * (1 + Real.log x) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hle_card : ((Nat.primesBelow x).card : ℝ) * (1 + Real.log x)
      ≤ (C0 * x / Real.log x) * (1 + Real.log x) := by
    apply mul_le_mul_of_nonneg_right hcard
    have : 0 ≤ Real.log x := le_of_lt hlogx
    linarith
  have hratio : (1 + Real.log x) / Real.log x ≤ 1 + 1 / Real.log 16 := by
    have hlog16le : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have h1 : 1 / Real.log x ≤ 1 / Real.log 16 :=
      one_div_le_one_div_of_le hlog16 hlog16le
    have h2 : (1 + Real.log x) / Real.log x = 1 + 1 / Real.log x := by
      field_simp [ne_of_gt hlogx]
      ring
    rw [h2]
    linarith
  have hfin : (C0 * x / Real.log x) * (1 + Real.log x)
      ≤ C0 * (1 + 1 / Real.log 16) * x := by
    have hC0 := C0_pos
    have hrearr : (C0 * x / Real.log x) * (1 + Real.log x)
        = C0 * x * ((1 + Real.log x) / Real.log x) := by
      field_simp [ne_of_gt hlogx]
    rw [hrearr]
    have hmul : C0 * x * ((1 + Real.log x) / Real.log x)
        ≤ C0 * x * (1 + 1 / Real.log 16) := by
      apply mul_le_mul_of_nonneg_left hratio
      positivity
    calc C0 * x * ((1 + Real.log x) / Real.log x)
        ≤ C0 * x * (1 + 1 / Real.log 16) := hmul
      _ = C0 * (1 + 1 / Real.log 16) * x := by ring
  calc ∑ q ∈ Nat.primesBelow x, ∑ p ∈ Nat.primesBelow q,
        (1 : ℝ) / ((q : ℝ) - (p : ℝ))
      ≤ ∑ q ∈ Nat.primesBelow x, (1 + Real.log x) := hstep
    _ = ((Nat.primesBelow x).card : ℝ) * (1 + Real.log x) := hsum_eq
    _ ≤ (C0 * x / Real.log x) * (1 + Real.log x) := hle_card
    _ ≤ C0 * (1 + 1 / Real.log 16) * x := hfin

/-- L4 (elementary `O(x)` form), stated exactly as in the blueprint:
`∑_{p < q < x} 1/(q - p) ≤ C * x` with an explicit constant `C > 0`. -/
theorem erdos950_L4_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 16 ≤ x →
      ∑ p ∈ Nat.primesBelow x,
        ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
          (1 : ℝ) / ((q : ℝ) - (p : ℝ))
        ≤ C * x := by
  refine ⟨C0 * (1 + 1 / Real.log 16), ?_, ?_⟩
  · have hC0 := C0_pos
    have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    positivity
  · intro x hx
    -- rewrite the double sum into the `q`-outer form used by `L4_bound_aux`
    have hrewrite : ∑ p ∈ Nat.primesBelow x,
        ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
          (1 : ℝ) / ((q : ℝ) - (p : ℝ))
        = ∑ q ∈ Nat.primesBelow x, ∑ p ∈ Nat.primesBelow q,
            (1 : ℝ) / ((q : ℝ) - (p : ℝ)) := by
      calc ∑ p ∈ Nat.primesBelow x,
            ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
              (1 : ℝ) / ((q : ℝ) - (p : ℝ))
          = ∑ p ∈ Nat.primesBelow x,
              ∑ q ∈ Nat.primesBelow x,
                (if p < q then (1 : ℝ) / ((q : ℝ) - (p : ℝ)) else 0) := by
              apply Finset.sum_congr rfl
              intro p _
              rw [Finset.sum_filter]
        _ = ∑ q ∈ Nat.primesBelow x,
              ∑ p ∈ Nat.primesBelow x,
                (if p < q then (1 : ℝ) / ((q : ℝ) - (p : ℝ)) else 0) :=
              Finset.sum_comm
        _ = ∑ q ∈ Nat.primesBelow x,
              ∑ p ∈ (Nat.primesBelow x).filter (fun p => p < q),
                (1 : ℝ) / ((q : ℝ) - (p : ℝ)) := by
              apply Finset.sum_congr rfl
              intro q _
              rw [Finset.sum_filter]
        _ = ∑ q ∈ Nat.primesBelow x, ∑ p ∈ Nat.primesBelow q,
              (1 : ℝ) / ((q : ℝ) - (p : ℝ)) := by
              apply Finset.sum_congr rfl
              intro q hq
              congr 1
              ext p
              have hqlt : q < x := Nat.lt_of_mem_primesBelow hq
              simp only [Nat.mem_primesBelow, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hpx, hp⟩, hpq⟩
                exact ⟨hpq, hp⟩
              · rintro ⟨hpq, hp⟩
                exact ⟨⟨lt_trans hpq hqlt, hp⟩, hpq⟩
    rw [hrewrite]
    exact L4_bound_aux x hx

end

end Erdos950L4
