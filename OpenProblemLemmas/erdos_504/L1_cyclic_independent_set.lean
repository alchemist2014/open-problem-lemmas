module

public import Mathlib

@[expose] public section

open Finset

namespace Erdos504L1

/-- Erdos504 blueprint lemma L1: a 2-separated subset of the cycle `Z/(2n-1)`
has at most `n-1` elements.  (`2 ≤ n` is needed: for `n = 1` the cycle has one
vertex and a singleton violates no separation condition.) -/
theorem erdos504_L1_cyclic_independent_set
    (n : ℕ) (hn : 2 ≤ n) (X : Finset ℕ)
    (hX : X ⊆ Finset.range (2 * n - 1))
    (hsep : ∀ i ∈ X, ∀ j ∈ X, i ≠ j →
      2 ≤ min ((i + (2 * n - 1) - j) % (2 * n - 1))
              ((j + (2 * n - 1) - i) % (2 * n - 1))) :
    X.card ≤ n - 1 := by
  set K := 2 * n - 1 with hK
  have hK3 : 3 ≤ K := by omega
  have hKpos : 0 < K := by omega
  set f : ℕ → ℕ := fun i => (i + 1) % K with hf
  have hf_lt : ∀ i, f i < K := fun i => Nat.mod_lt _ hKpos
  have hmem_range : ∀ i ∈ X, i < K := by
    intro i hi
    exact Finset.mem_range.mp (hX hi)
  have hmod_step : ∀ x < K,
      (x + 1) % K = x + 1 ∨ ((x + 1) % K = 0 ∧ x + 1 = K) := by
    intro x hx
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hx) with h | h
    · left; exact Nat.mod_eq_of_lt h
    · right
      have h' : x + 1 = K := by omega
      exact ⟨by rw [h', Nat.mod_self], h'⟩
  have hinj : Set.InjOn f (X : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < K := hmem_range a ha
    have hb' : b < K := hmem_range b hb
    simp only [hf] at hab
    rcases hmod_step a ha' with ha1 | ⟨ha1, haK⟩ <;>
      rcases hmod_step b hb' with hb1 | ⟨hb1, hbK⟩ <;> omega
  have hdisj : Disjoint X (X.image f) := by
    rw [Finset.disjoint_left]
    intro j hjX hjimg
    rcases Finset.mem_image.mp hjimg with ⟨i, hi, rfl⟩
    have hiK := hmem_range i hi
    have hne : i ≠ f i := by
      simp only [hf]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hiK) with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · have h' : i + 1 = K := by omega
        rw [h', Nat.mod_self]; omega
    have hmin := hsep i hi (f i) hjX hne
    have hval : min ((i + K - f i) % K) ((f i + K - i) % K) = 1 := by
      simp only [hf]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hiK) with h | h
      · have hfi : (i + 1) % K = i + 1 := Nat.mod_eq_of_lt h
        rw [hfi]
        have e1 : (i + K - (i + 1)) % K = K - 1 := by
          have hh : i + K - (i + 1) = K - 1 := by omega
          rw [hh, Nat.mod_eq_of_lt (by omega)]
        have e2 : (i + 1 + K - i) % K = 1 := by
          have hh : i + 1 + K - i = K + 1 := by omega
          rw [hh, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [e1, e2]
        omega
      · have h' : i + 1 = K := by omega
        have hfi : (i + 1) % K = 0 := by rw [h', Nat.mod_self]
        have hi_eq : i = K - 1 := by omega
        rw [hfi, hi_eq]
        have e1 : (K - 1 + K - 0) % K = K - 1 := by
          have hh : K - 1 + K - 0 = K - 1 + K := by omega
          rw [hh, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (by omega)
        have e2 : (0 + K - (K - 1)) % K = 1 := by
          have hh : 0 + K - (K - 1) = 1 := by omega
          rw [hh, Nat.mod_eq_of_lt (by omega)]
        rw [e1, e2]
        omega
    rw [hval] at hmin
    omega
  have hsub : X.image f ⊆ Finset.range K := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (hf_lt i)
  have hunion_sub : X ∪ X.image f ⊆ Finset.range K :=
    Finset.union_subset hX hsub
  have hcard_image : (X.image f).card = X.card :=
    Finset.card_image_of_injOn hinj
  have hcard_union : (X ∪ X.image f).card = X.card + X.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_image]
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_range, hcard_union] at hle
  omega

end Erdos504L1
