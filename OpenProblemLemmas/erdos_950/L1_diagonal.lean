module

public import Mathlib

@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos950L1

lemma inv_sq_le_telescope {k : ℝ} (hk : 1 ≤ k) :
    (1 : ℝ) / k ^ 2 ≤ 2 * (1 / k - 1 / (k + 1)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k + 1 := by linarith
  rw [div_sub_div _ _ (ne_of_gt hk0) (ne_of_gt hk1)]
  field_simp
  nlinarith

lemma sum_inv_succ_sq_le_two (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) ^ 2
      ≤ ∑ m ∈ Finset.range N, 2 * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
    apply Finset.sum_le_sum
    intro m _
    have hk : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hstep := inv_sq_le_telescope hk
    have heq : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    simpa [heq] using hstep
  refine le_trans h ?_
  have htel : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2))
        = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (M : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  rw [← Finset.mul_sum, htel N]
  have hN : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  linarith

lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [h0, add_zero]
    simpa [Nat.cast_add, Nat.cast_one] using sum_inv_succ_sq_le_two M

/-- Diagonal bound L1 for the Erdos 950 target. -/
theorem erdos950_L1_diagonal (x : ℕ) :
    ∑ n ∈ Finset.range x, ∑ p ∈ Nat.primesBelow n,
        (1 : ℝ) / ((n : ℝ) - (p : ℝ)) ^ 2
      ≤ 2 * ((Nat.primesBelow x).card : ℝ) := by
  have h1 : ∀ n ∈ Finset.range x,
      Nat.primesBelow n = (Nat.primesBelow x).filter (fun p => p < n) := by
    intro n hn
    ext p
    simp only [Nat.mem_primesBelow, Finset.mem_filter]
    constructor
    · rintro ⟨hpn, hp⟩
      exact ⟨⟨lt_trans hpn (Finset.mem_range.mp hn), hp⟩, hpn⟩
    · rintro ⟨⟨_, hp⟩, hpn⟩
      exact ⟨hpn, hp⟩
  calc
    ∑ n ∈ Finset.range x, ∑ p ∈ Nat.primesBelow n,
        (1 : ℝ) / ((n : ℝ) - (p : ℝ)) ^ 2
        = ∑ n ∈ Finset.range x,
            ∑ p ∈ (Nat.primesBelow x).filter (fun p => p < n),
              (1 : ℝ) / ((n : ℝ) - (p : ℝ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [h1 n hn]
    _ = ∑ n ∈ Finset.range x, ∑ p ∈ Nat.primesBelow x,
            (if p < n then (1 : ℝ) / ((n : ℝ) - (p : ℝ)) ^ 2 else 0) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_filter]
    _ = ∑ p ∈ Nat.primesBelow x, ∑ n ∈ Finset.range x,
            (if p < n then (1 : ℝ) / ((n : ℝ) - (p : ℝ)) ^ 2 else 0) :=
          Finset.sum_comm
    _ = ∑ p ∈ Nat.primesBelow x,
            ∑ n ∈ (Finset.range x).filter (fun n => p < n),
              (1 : ℝ) / ((n : ℝ) - (p : ℝ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ Nat.primesBelow x, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpx : p < x := Nat.lt_of_mem_primesBelow hp
          set s := (Finset.range x).filter (fun n => p < n) with hs
          have hlt : ∀ n ∈ s, p < n := fun n hn => (Finset.mem_filter.mp hn).2
          have hinj : Set.InjOn (fun n : ℕ => n - p) s := by
            intro a ha b hb heq
            have ha' : p < a := hlt a ha
            have hb' : p < b := hlt b hb
            change a - p = b - p at heq
            have ha2 : a - p + p = a := Nat.sub_add_cancel (le_of_lt ha')
            have hb2 : b - p + p = b := Nat.sub_add_cancel (le_of_lt hb')
            rw [← ha2, ← hb2, heq]
          have hterm : ∀ n ∈ s,
              (1 : ℝ) / ((n : ℝ) - (p : ℝ)) ^ 2 = (1 : ℝ) / (((n - p : ℕ) : ℝ)) ^ 2 := by
            intro n hn
            have hle : p ≤ n := le_of_lt (hlt n hn)
            rw [Nat.cast_sub hle]
          have himage : s.image (fun n : ℕ => n - p) ⊆ Finset.range x := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
            have hnx : n < x := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
            exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le n p) hnx)
          calc
            ∑ n ∈ s, (1 : ℝ) / ((n : ℝ) - (p : ℝ)) ^ 2
                = ∑ n ∈ s, (1 : ℝ) / (((n - p : ℕ) : ℝ)) ^ 2 :=
                  Finset.sum_congr rfl hterm
            _ = ∑ k ∈ s.image (fun n : ℕ => n - p), (1 : ℝ) / (k : ℝ) ^ 2 := by
                  rw [Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) hinj]
            _ ≤ ∑ k ∈ Finset.range x, (1 : ℝ) / (k : ℝ) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg himage
                    (by intro k _ _; positivity)
            _ ≤ 2 := sum_inv_sq_le_two x
    _ = 2 * ((Nat.primesBelow x).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

end Erdos950L1
