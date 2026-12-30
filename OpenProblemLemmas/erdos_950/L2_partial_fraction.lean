module

public import Mathlib

@[expose] public section

namespace Erdos950P1

theorem partial_fraction (p q n : Nat) (hpq : p < q) (hqn : q < n) :
    (1 : Real) / (((n : Real) - p) * ((n : Real) - q)) =
      (1 / ((q : Real) - p)) * (1 / ((n : Real) - q) - 1 / ((n : Real) - p)) := by
  have h1 : (p : Real) < (q : Real) := Nat.cast_lt.mpr hpq
  have h2 : (q : Real) < (n : Real) := Nat.cast_lt.mpr hqn
  have hpq' : ((q : Real) - p) ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hnq : ((n : Real) - q) ≠ 0 := sub_ne_zero.mpr h2.ne'
  have hnp : ((n : Real) - p) ≠ 0 := sub_ne_zero.mpr (h1.trans h2).ne'
  field_simp [hpq', hnq, hnp]
  ring

end Erdos950P1
