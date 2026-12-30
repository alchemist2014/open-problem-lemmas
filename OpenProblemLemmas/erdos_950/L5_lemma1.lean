module

public import Mathlib

@[expose] public section

open Finset
open scoped BigOperators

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

/-- The sum of Lemma 1 (Gorodetsky). -/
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

/-- Unconditional linear upper bound `S(x) ≤ C x` for Lemma 1 (L5). -/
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

end

end Erdos950L5
