module

public import Mathlib

@[expose] public section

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
