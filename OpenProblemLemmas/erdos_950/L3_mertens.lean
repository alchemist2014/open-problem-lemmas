module

public import Mathlib

@[expose] public section

open Finset
open scoped Nat.Prime BigOperators

namespace Erdos950P1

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

/-- Every dyadic shell of prime reciprocals sums to at most 1. -/
lemma shellSum_le_one (j : ℕ) :
    ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p ≤ 1 := by
  have hsub : (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j))
      ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    have hlt : p < 2 ^ (j + 1) := Nat.lt_of_mem_primesBelow hp1
    have hge : 2 ^ j ≤ p := by
      by_contra hcon
      exact hp2 (Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_of_mem_primesBelow hp1⟩)
    exact Finset.mem_Ico.mpr ⟨hge, hlt⟩
  have hcard : ((Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)).card : ℝ)
      ≤ (2 ^ j : ℕ) := by
    have h1 : (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)).card
        ≤ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card := Finset.card_le_card hsub
    have h2 : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ (j + 1) - 2 ^ j :=
      Nat.card_Ico _ _
    have h3 : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by
      rw [pow_succ]
      have : 2 ^ j ≤ 2 ^ j * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
      omega
    rw [h2, h3] at h1
    exact_mod_cast h1
  have hterm : ∀ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)),
      (1 : ℝ) / p ≤ 1 / ((2 ^ j : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    have hlt : p < 2 ^ (j + 1) := Nat.lt_of_mem_primesBelow hp1
    have hge : 2 ^ j ≤ p := by
      by_contra hcon
      exact hp2 (Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_of_mem_primesBelow hp1⟩)
    have hpge : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hle : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
    exact one_div_le_one_div_of_le hpge hle
  calc ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p
      ≤ ∑ _p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)),
          1 / ((2 ^ j : ℕ) : ℝ) := by
        exact Finset.sum_le_sum hterm
    _ = ((Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)).card : ℝ)
          * (1 / ((2 ^ j : ℕ) : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ j : ℕ) * (1 / ((2 ^ j : ℕ) : ℝ)) := by
        have hpos : 0 ≤ (1 / ((2 ^ j : ℕ) : ℝ)) := by positivity
        exact mul_le_mul_of_nonneg_right hcard hpos
    _ = 1 := by
        have hne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]

/-- Dyadic shell bound from the explicit prime-counting estimate. -/
lemma shellSum_le (j : ℕ) (hj : 3 ≤ j) :
    ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p
      ≤ 2 * C0 / (((j + 1 : ℕ) : ℝ) * Real.log 2) := by
  have hm : 16 ≤ 2 ^ (j + 1) := by
    have : 16 = 2 ^ 4 := by norm_num
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j))
      ⊆ Nat.primesBelow (2 ^ (j + 1)) := Finset.sdiff_subset
  have hcard : ((Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)).card : ℝ)
      ≤ ((Nat.primesBelow (2 ^ (j + 1))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcard2 : ((Nat.primesBelow (2 ^ (j + 1))).card : ℝ)
      ≤ C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) :=
    card_primesBelow_le (2 ^ (j + 1)) hm
  have hterm : ∀ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)),
      (1 : ℝ) / p ≤ 1 / ((2 ^ j : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    have hlt : p < 2 ^ (j + 1) := Nat.lt_of_mem_primesBelow hp1
    have hge : 2 ^ j ≤ p := by
      by_contra hcon
      exact hp2 (Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_of_mem_primesBelow hp1⟩)
    have hpge : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hle : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
    exact one_div_le_one_div_of_le hpge hle
  have hlog : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = (((j + 1 : ℕ) : ℝ)) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hstep1 : ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p
      ≤ ((Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)).card : ℝ)
          * (1 / ((2 ^ j : ℕ) : ℝ)) := by
    calc ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p
        ≤ ∑ _p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)),
            1 / ((2 ^ j : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = ((Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)).card : ℝ)
            * (1 / ((2 ^ j : ℕ) : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hstep2 : ((Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)).card : ℝ)
        * (1 / ((2 ^ j : ℕ) : ℝ))
      ≤ (C0 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ))
        * (1 / ((2 ^ j : ℕ) : ℝ)) := by
    gcongr
    exact hcard.trans hcard2
  refine hstep1.trans (hstep2.trans ?_)
  rw [hlog]
  have h2jpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) * 2 := by
    rw [pow_succ, Nat.cast_mul]
    norm_num
  rw [hcast]
  have hden : (((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2pos
  field_simp [h2jpos.ne', hden, hlog2ne]
  norm_num

lemma sum_range_one_div_eq_harmonic (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (((i + 1 : ℕ) : ℝ)) = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      ring

/-- Decompose the sum over primes below `2^(K+1)` into dyadic shells. -/
lemma sum_primesBelow_pow_eq (f : ℕ → ℝ) (K : ℕ) :
    ∑ p ∈ Nat.primesBelow (2 ^ (K + 1)), f p =
      ∑ j ∈ Finset.range (K + 1),
        ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), f p := by
  induction K with
  | zero =>
      simp [Nat.primesBelow_two, Nat.primesBelow_one]
  | succ K ih =>
      have hsub : Nat.primesBelow (2 ^ (K + 1)) ⊆ Nat.primesBelow (2 ^ (K + 2)) := by
        apply Nat.primesBelow_mono
        exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ (K + 1))
      have h := Finset.sum_sdiff hsub (f := f)
      rw [← h, ih]
      have hsum := Finset.sum_range_succ
        (fun j => ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), f p) (K + 1)
      rw [hsum]
      exact add_comm _ _

lemma sum_shells_le (K : ℕ) (hK : 4 ≤ K) :
    ∑ j ∈ Finset.range (K + 1),
      ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p
    ≤ 3 + (2 * C0 / Real.log 2) * (1 + Real.log ((K : ℝ) + 1)) := by
  have hsplit : K + 1 = 3 + (K + 1 - 3) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hsmall : ∑ j ∈ Finset.range 3,
      ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p ≤ 3 := by
    calc ∑ j ∈ Finset.range 3,
        ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p
        ≤ ∑ _j ∈ Finset.range 3, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          exact shellSum_le_one j
      _ = 3 := by simp
  have hlarge : ∑ i ∈ Finset.range (K + 1 - 3),
      ∑ p ∈ (Nat.primesBelow (2 ^ (3 + i + 1)) \ Nat.primesBelow (2 ^ (3 + i))),
        (1 : ℝ) / p
      ≤ (2 * C0 / Real.log 2) * (1 + Real.log ((K : ℝ) + 1)) := by
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm : ∀ i ∈ Finset.range (K + 1 - 3),
        ∑ p ∈ (Nat.primesBelow (2 ^ (3 + i + 1)) \ Nat.primesBelow (2 ^ (3 + i))),
          (1 : ℝ) / p
        ≤ (2 * C0 / Real.log 2) * (1 / (((i + 3 : ℕ) : ℝ) + 1)) := by
      intro i hi
      have hsi := shellSum_le (3 + i) (by omega)
      have hrewrite : (((3 + i + 1 : ℕ) : ℝ)) * Real.log 2
          = Real.log 2 * (((i + 3 : ℕ) : ℝ) + 1) := by
        push_cast; ring
      calc ∑ p ∈ (Nat.primesBelow (2 ^ (3 + i + 1)) \ Nat.primesBelow (2 ^ (3 + i))),
            (1 : ℝ) / p
          ≤ 2 * C0 / (((3 + i + 1 : ℕ) : ℝ) * Real.log 2) := hsi
        _ = (2 * C0 / Real.log 2) * (1 / (((i + 3 : ℕ) : ℝ) + 1)) := by
            rw [hrewrite]
            field_simp [hlog2pos.ne']
    calc ∑ i ∈ Finset.range (K + 1 - 3),
          ∑ p ∈ (Nat.primesBelow (2 ^ (3 + i + 1)) \ Nat.primesBelow (2 ^ (3 + i))),
            (1 : ℝ) / p
        ≤ ∑ i ∈ Finset.range (K + 1 - 3),
            (2 * C0 / Real.log 2) * (1 / (((i + 3 : ℕ) : ℝ) + 1)) := by
          exact Finset.sum_le_sum hterm
      _ = (2 * C0 / Real.log 2) * ∑ i ∈ Finset.range (K + 1 - 3),
            (1 / (((i + 3 : ℕ) : ℝ) + 1)) := by
          rw [Finset.mul_sum]
      _ ≤ (2 * C0 / Real.log 2) * (1 + Real.log ((K : ℝ) + 1)) := by
          have hC0 : 0 < C0 := C0_pos
          have hAnonneg : 0 ≤ 2 * C0 / Real.log 2 := by positivity
          apply mul_le_mul_of_nonneg_left _ hAnonneg
          have hle : ∑ i ∈ Finset.range (K + 1 - 3),
              (1 / (((i + 3 : ℕ) : ℝ) + 1))
              ≤ ∑ i ∈ Finset.range (K + 1 - 3), (1 / (((i + 1 : ℕ) : ℝ))) := by
            apply Finset.sum_le_sum
            intro i hi
            have hpos1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
            have hpos2 : (0 : ℝ) < (((i + 3 : ℕ) : ℝ) + 1) := by positivity
            apply one_div_le_one_div_of_le hpos1
            push_cast
            linarith
          refine hle.trans ?_
          have hharm := sum_range_one_div_eq_harmonic (K + 1 - 3)
          rw [hharm]
          have hbound := harmonic_le_one_add_log (K + 1 - 3)
          have hlelog : Real.log (((K + 1 - 3 : ℕ) : ℝ)) ≤ Real.log ((K : ℝ) + 1) := by
            have hpos : (0 : ℝ) < ((K + 1 - 3 : ℕ) : ℝ) := by
              have : 0 < K + 1 - 3 := by omega
              exact_mod_cast this
            apply Real.log_le_log hpos
            have : ((K + 1 - 3 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
              have h1 : K + 1 - 3 ≤ K + 1 := Nat.sub_le _ _
              exact_mod_cast h1
            linarith
          linarith [hbound, hlelog]
  calc ∑ j ∈ Finset.range 3,
        ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p
      + ∑ i ∈ Finset.range (K + 1 - 3),
        ∑ p ∈ (Nat.primesBelow (2 ^ (3 + i + 1)) \ Nat.primesBelow (2 ^ (3 + i))),
          (1 : ℝ) / p
      ≤ 3 + (2 * C0 / Real.log 2) * (1 + Real.log ((K : ℝ) + 1)) :=
    add_le_add hsmall hlarge

/-- Mertens-type upper bound: the sum of reciprocals of primes below `x` is `O(log log x)`. -/
theorem mertens_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 16 ≤ x →
      ∑ p ∈ Nat.primesBelow x, (1 : ℝ) / p ≤ C * Real.log (Real.log x) := by
  let A : ℝ := 2 * C0 / Real.log 2
  have hA_nonneg : 0 ≤ A := by
    have hC0 : 0 < C0 := C0_pos
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    show 0 ≤ 2 * C0 / Real.log 2
    positivity
  refine ⟨6 + 4 * A, by positivity, ?_⟩
  intro x hx
  have hx16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) < x := by linarith
  let K : ℕ := Nat.log 2 x
  have hK4 : 4 ≤ K := by
    have hpow : 2 ^ 4 ≤ x := by
      have : (16 : ℕ) = 2 ^ 4 := by norm_num
      omega
    exact Nat.le_log_of_pow_le (by norm_num) hpow
  have hxlt : x < 2 ^ (K + 1) := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    simpa [K] using h
  have hmono : ∑ p ∈ Nat.primesBelow x, (1 : ℝ) / p
      ≤ ∑ p ∈ Nat.primesBelow (2 ^ (K + 1)), (1 : ℝ) / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Nat.primesBelow_mono (le_of_lt hxlt)
    · intro p hp1 hp2; positivity
  have hdecomp : ∑ p ∈ Nat.primesBelow (2 ^ (K + 1)), (1 : ℝ) / p
      = ∑ j ∈ Finset.range (K + 1),
          ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p :=
    sum_primesBelow_pow_eq (fun p => (1 : ℝ) / p) K
  have hshells := sum_shells_le K hK4
  have hKpow : 2 ^ K ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hKle : (K : ℝ) ≤ Real.log x / Real.log 2 := by
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcast : ((2 : ℕ) ^ K : ℝ) = (2 : ℝ) ^ K := by norm_num
    have hx' : (2 : ℝ) ^ K ≤ x := by
      have := hKpow
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) hx'
    rw [Real.log_pow] at hlog
    rw [le_div_iff₀ hlog2pos]
    nlinarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx_ge : (4 * Real.log 2) ≤ Real.log x := by
    have hcast : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    have hx16' : (2 : ℝ) ^ 4 ≤ x := by
      rw [← hcast]; exact hx16
    have hlog := Real.log_le_log (by positivity) hx16'
    rw [Real.log_pow] at hlog
    simpa using hlog
  have hlogx_pos : 0 < Real.log x := by nlinarith [hlog2pos, hlogx_ge]
  have hu_ge_one : (1 : ℝ) ≤ Real.log x / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    nlinarith [hlog2pos, hlogx_ge]
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hu_pos : (0 : ℝ) < Real.log x / Real.log 2 := by positivity
  have hlogK1 : Real.log ((K : ℝ) + 1)
      ≤ Real.log (Real.log x / Real.log 2) + 1 := by
    have h1 : (K : ℝ) + 1 ≤ Real.log x / Real.log 2 + 1 := by linarith
    have hle1 : Real.log ((K : ℝ) + 1) ≤ Real.log (Real.log x / Real.log 2 + 1) :=
      Real.log_le_log hK1_pos (by linarith)
    have hle2 : Real.log (Real.log x / Real.log 2 + 1)
        ≤ Real.log (Real.log x / Real.log 2) + 1 := by
      have hmul : Real.log x / Real.log 2 + 1 ≤ 2 * (Real.log x / Real.log 2) := by linarith
      have hpos2 : 0 < 2 * (Real.log x / Real.log 2) := by positivity
      have hlogmul := Real.log_le_log (by positivity) hmul
      have hlog2 : Real.log (2 * (Real.log x / Real.log 2))
          = Real.log 2 + Real.log (Real.log x / Real.log 2) :=
        Real.log_mul (by norm_num) (ne_of_gt hu_pos)
      rw [hlog2] at hlogmul
      have hlog2le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        linarith
      linarith
    exact hle1.trans hle2
  have hlogdiv : Real.log (Real.log x / Real.log 2)
      ≤ Real.log (Real.log x) + 1 := by
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.log_div (ne_of_gt hlogx_pos) (ne_of_gt hlog2pos)]
    have hbound : -Real.log (Real.log 2) ≤ 1 := by
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlt1 : 1 / Real.log 2 < 2 := by
        rw [div_lt_iff₀ hlog2pos]
        linarith
      have hposinv : 0 < 1 / Real.log 2 := by positivity
      have hlog_le := Real.log_le_sub_one_of_pos hposinv
      have hlog_inv : Real.log (1 / Real.log 2) = - Real.log (Real.log 2) := by
        rw [Real.log_div (by norm_num) (ne_of_gt hlog2pos), Real.log_one]
        ring
      rw [hlog_inv] at hlog_le
      linarith
    linarith
  have hloglog_ge_one : (1 : ℝ) ≤ Real.log (Real.log x) := by
    have hexp : Real.exp 1 < Real.log x := by
      have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
      have h2 : (2.7182818286 : ℝ) < 4 * Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      linarith
    have := (Real.le_log_iff_exp_le hlogx_pos).mpr hexp.le
    exact this
  have hfin : 3 + A * (1 + Real.log ((K : ℝ) + 1))
      ≤ (6 + 4 * A) * Real.log (Real.log x) := by
    have h1 : 1 + Real.log ((K : ℝ) + 1)
        ≤ 1 + (Real.log (Real.log x) + 1 + 1) := by linarith
    have h2 : 3 + A * (1 + Real.log ((K : ℝ) + 1))
        ≤ 3 + A * (Real.log (Real.log x) + 3) := by
      nlinarith [hA_nonneg]
    have h3 : 3 + A * (Real.log (Real.log x) + 3)
        ≤ (6 + 4 * A) * Real.log (Real.log x) := by
      nlinarith [hloglog_ge_one, hA_nonneg]
    linarith
  calc ∑ p ∈ Nat.primesBelow x, (1 : ℝ) / p
      ≤ ∑ p ∈ Nat.primesBelow (2 ^ (K + 1)), (1 : ℝ) / p := hmono
    _ = ∑ j ∈ Finset.range (K + 1),
          ∑ p ∈ (Nat.primesBelow (2 ^ (j + 1)) \ Nat.primesBelow (2 ^ j)), (1 : ℝ) / p :=
        hdecomp
    _ ≤ 3 + A * (1 + Real.log ((K : ℝ) + 1)) := by
        simpa [A] using hshells
    _ ≤ (6 + 4 * A) * Real.log (Real.log x) := hfin

end

end Erdos950P1
