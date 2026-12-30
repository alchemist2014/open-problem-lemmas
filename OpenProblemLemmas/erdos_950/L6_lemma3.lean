import Mathlib

open Finset Real Filter
open scoped BigOperators Nat.Prime

/-!
# L6 (Lemma 3 of the Erdos950 blueprint): elementary upper bound

Blueprint target: `∑_{p<q<x} log(q-p)/(q-p) ~ x/2`.

Mathlib core has Chebyshev-type bounds for `π` and `θ` but no prime number
theorem (`θ ~ id`).  Here we prove, with Mathlib only, the true weaker bound

  `∑_{p<q<x} log(q-p)/(q-p) ≤ C0 * x * (1 + log x)`  for `x ≥ 16`,

hence the sum is `O(x log x)`.  The missing lemma needed to sharpen this to the
asymptotic `x/2` is the prime number theorem `θ(x) ~ x` (ported in the campaign
file `proofs/Erdos950...debruijn_erdos_turan.R1.H1.lean`, theorem
`chebyshev_asymptotic`), applied by partial summation.
-/

namespace Erdos950L6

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

/-- The double sum of Lemma 3 over primes `p < q < x`. -/
def L6Sum (x : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesBelow x,
    ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
      Real.log (((q - p : ℕ) : ℝ)) / (((q - p : ℕ) : ℝ))

lemma log_div_nonneg (d : ℕ) : 0 ≤ Real.log (d : ℝ) / (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg (Real.log_nonneg h1) hd0.le

/-- Sum of `1/d` over `d ∈ range n` equals `harmonic (n-1)`. -/
lemma sum_range_inv_eq_harmonic_pred (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.range n, (1 / (d : ℝ)) = (harmonic (n - 1) : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      rw [Finset.sum_range_succ, ih hk]
      have e1 : k + 1 - 1 = k := by omega
      have e2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [e1, e2]
      have hstep : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [harmonic_succ]
        push_cast
        ring
      rw [hstep]

/-- Inner sum over `q` for a fixed prime `p`. -/
lemma inner_le (x : ℕ) (hx : 16 ≤ x) (p : ℕ) :
    ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
      Real.log (((q - p : ℕ) : ℝ)) / (((q - p : ℕ) : ℝ))
      ≤ Real.log x * (1 + Real.log x) := by
  set S := (Nat.primesBelow x).filter (fun q => p < q) with hS
  have hmap : ∀ q ∈ S, q - p ∈ Finset.range x := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    have hqx : q < x := Nat.lt_of_mem_primesBelow hq1
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun q : ℕ => q - p) S := by
    intro a ha b hb hab
    have ha' : p < a := (Finset.mem_filter.mp ha).2
    have hb' : p < b := (Finset.mem_filter.mp hb).2
    change a - p = b - p at hab
    omega
  have hsum : ∑ q ∈ S, Real.log (((q - p : ℕ) : ℝ)) / (((q - p : ℕ) : ℝ))
      = ∑ d ∈ S.image (fun q => q - p), Real.log (d : ℝ) / (d : ℝ) := by
    rw [Finset.sum_image (f := fun d : ℕ => Real.log (d : ℝ) / (d : ℝ)) hinj]
  rw [hsum]
  have hsub : S.image (fun q => q - p) ⊆ Finset.range x := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
    exact hmap q hq
  have hle1 : ∑ d ∈ S.image (fun q => q - p), Real.log (d : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ Finset.range x, Real.log (d : ℝ) / (d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => log_div_nonneg d)
  refine hle1.trans ?_
  have hterm : ∀ d ∈ Finset.range x,
      Real.log (d : ℝ) / (d : ℝ) ≤ Real.log x * (1 / (d : ℝ)) := by
    intro d hd
    have hdx : d < x := Finset.mem_range.mp hd
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp
    · have hd0 : (0 : ℝ) < d := by exact_mod_cast hdpos
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
      have hle : Real.log (d : ℝ) ≤ Real.log x := by
        apply Real.log_le_log hd0
        exact_mod_cast (le_of_lt hdx)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hle hd0.le
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  calc ∑ d ∈ Finset.range x, Real.log (d : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ Finset.range x, Real.log x * (1 / (d : ℝ)) := Finset.sum_le_sum hterm
    _ = Real.log x * ∑ d ∈ Finset.range x, (1 / (d : ℝ)) := by rw [Finset.mul_sum]
    _ = Real.log x * (harmonic (x - 1) : ℝ) := by
        rw [sum_range_inv_eq_harmonic_pred x (by omega)]
    _ ≤ Real.log x * (1 + Real.log ((x - 1 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hlogx
        exact_mod_cast harmonic_le_one_add_log (x - 1)
    _ ≤ Real.log x * (1 + Real.log x) := by
        apply mul_le_mul_of_nonneg_left _ hlogx
        have hxm1 : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by
          have : (1 : ℕ) ≤ x - 1 := by omega
          exact_mod_cast this
        have hle : ((x - 1 : ℕ) : ℝ) ≤ (x : ℝ) := by
          exact_mod_cast Nat.sub_le x 1
        have := Real.log_le_log hxm1 hle
        linarith

/-- Explicit upper bound for Lemma 3: `L6Sum x ≤ C0 * x * (1 + log x)` for `x ≥ 16`. -/
theorem L6_upper (x : ℕ) (hx : 16 ≤ x) :
    L6Sum x ≤ C0 * x * (1 + Real.log x) := by
  unfold L6Sum
  have hinner : ∀ p ∈ Nat.primesBelow x,
      ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
        Real.log (((q - p : ℕ) : ℝ)) / (((q - p : ℕ) : ℝ))
        ≤ Real.log x * (1 + Real.log x) := fun p _ => inner_le x hx p
  calc ∑ p ∈ Nat.primesBelow x,
        ∑ q ∈ (Nat.primesBelow x).filter (fun q => p < q),
          Real.log (((q - p : ℕ) : ℝ)) / (((q - p : ℕ) : ℝ))
      ≤ ∑ _p ∈ Nat.primesBelow x, Real.log x * (1 + Real.log x) :=
          Finset.sum_le_sum hinner
    _ = ((Nat.primesBelow x).card : ℝ) * (Real.log x * (1 + Real.log x)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C0 * x / Real.log x) * (Real.log x * (1 + Real.log x)) := by
          apply mul_le_mul_of_nonneg_right (card_primesBelow_le x hx)
          have hlogx : 0 ≤ Real.log x :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
          positivity
    _ = C0 * x * (1 + Real.log x) := by
          have hlogx : Real.log x ≠ 0 := by
            have h1 : Real.log 16 ≤ Real.log x := by
              apply Real.log_le_log (by norm_num)
              exact_mod_cast hx
            have hlog16 : (1 : ℝ) ≤ Real.log 16 := by
              have h : Real.log 16 = 4 * Real.log 2 := by
                rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
                norm_num
              rw [h]
              linarith [Real.log_two_gt_d9]
            linarith
          field_simp

/-- `L6Sum x = O(x log x)`. -/
theorem L6_isBigO :
    L6Sum =O[atTop] (fun x : ℕ => (x : ℝ) * Real.log x) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C0, ?_⟩
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with x hx
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hlogx : 1 ≤ Real.log x := by
    have h1 : Real.log 16 ≤ Real.log x := by
      apply Real.log_le_log (by norm_num)
      exact hxr
    have hlog16 : (1 : ℝ) ≤ Real.log 16 := by
      have h : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        norm_num
      rw [h]
      linarith [Real.log_two_gt_d9]
    linarith
  have hlogx0 : 0 ≤ Real.log x := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hnonneg : 0 ≤ L6Sum x := by
    unfold L6Sum
    apply Finset.sum_nonneg
    intro p _
    apply Finset.sum_nonneg
    intro q _
    exact log_div_nonneg _
  have hnorm : ‖L6Sum x‖ = L6Sum x := Real.norm_of_nonneg hnonneg
  have hnorm2 : ‖(x : ℝ) * Real.log x‖ = (x : ℝ) * Real.log x := by
    rw [Real.norm_of_nonneg (mul_nonneg hx0 hlogx0)]
  rw [hnorm, hnorm2]
  have hub := L6_upper x hx
  have h1log : 1 + Real.log x ≤ 2 * Real.log x := by linarith
  calc L6Sum x ≤ C0 * x * (1 + Real.log x) := hub
    _ ≤ C0 * x * (2 * Real.log x) := by
        apply mul_le_mul_of_nonneg_left h1log
        have : (0 : ℝ) < C0 := C0_pos
        positivity
    _ = 2 * C0 * (x * Real.log x) := by ring

end

end Erdos950L6
