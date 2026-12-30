module

public import Mathlib

@[expose] public section

namespace PowerfulDensityZ1

/-- Blueprint lemma Z1 (strong form): `3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)^2`. -/
theorem three_four_one_strong (theta : Real) :
    3 + 4 * Real.cos theta + Real.cos (2 * theta)
      = 2 * (1 + Real.cos theta) ^ 2 := by
  have h := Real.cos_two_mul theta
  rw [h]
  ring

/-- Blueprint lemma Z1: `3 + 4 cos θ + cos 2θ ≥ 0` for every real `θ`. -/
theorem three_four_one (theta : Real) :
    (0 : Real) <= 3 + 4 * Real.cos theta + Real.cos (2 * theta) := by
  rw [three_four_one_strong]
  have h : (0 : Real) <= (1 + Real.cos theta) ^ 2 := sq_nonneg _
  nlinarith

end PowerfulDensityZ1
