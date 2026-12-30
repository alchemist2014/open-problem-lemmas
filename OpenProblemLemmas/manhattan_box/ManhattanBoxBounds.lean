module

public import Mathlib

@[expose] public section

namespace ManhattanBox

def changesFrom {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | b :: bs => (if a = b then 0 else 1) + changesFrom b bs

theorem distinct_le_changes {α : Type*} [DecidableEq α] (xs : List α) (a : α) :
    (a :: xs).toFinset.card ≤ 1 + changesFrom a xs := by
  induction xs generalizing a with
  | nil => simp [changesFrom]
  | cons b bs ih =>
    by_cases h : a = b
    · subst a
      simpa [changesFrom, Finset.insert_idem] using ih b
    · have hi := Finset.card_insert_le a (b :: bs).toFinset
      have hb := ih b
      rw [List.toFinset_cons]
      simp only [changesFrom, if_neg h]
      omega

theorem same_side_loss (x y : ℤ) (h : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) :
    |x - y| + 2 ≤ |x| + |y| := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_pos hx, abs_of_pos hy]
    rcases le_total x y with hc | hc
    · rw [abs_of_nonpos (by omega : x - y ≤ 0)]
      omega
    · rw [abs_of_nonneg (by omega : 0 ≤ x - y)]
      omega
  · rw [abs_of_neg hx, abs_of_neg hy]
    rcases le_total x y with hc | hc
    · rw [abs_of_nonpos (by omega : x - y ≤ 0)]
      omega
    · rw [abs_of_nonneg (by omega : 0 ≤ x - y)]
      omega

end ManhattanBox
