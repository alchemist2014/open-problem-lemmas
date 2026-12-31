module

public import Mathlib

@[expose] public section

open EuclideanGeometry Finset

/-- The Euclidean plane. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

local notation "ℝ²" => R2

namespace Erdos827P1

/-- The points of `S` lie on a circle of radius `r` (copied from the Erdős 827 statement). -/
def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

/-- **At most two centers.** In the plane, given two distinct points `a ≠ b` and a radius `r`,
there are at most two points at distance `r` from both `a` and `b` (the two intersection points
of the circles of radius `r` around `a` and around `b`). Hence among any three such centers,
two coincide. -/
lemma eq_or_eq_or_eq_of_three_centers {a b c₁ c₂ c₃ : ℝ²} {r : ℝ} (hab : a ≠ b)
    (h₁a : dist a c₁ = r) (h₁b : dist b c₁ = r)
    (h₂a : dist a c₂ = r) (h₂b : dist b c₂ = r)
    (h₃a : dist a c₃ = r) (h₃b : dist b c₃ = r) :
    c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃ := by
  by_contra h
  push Not at h
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := h
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have h₁a' : dist c₁ a = r := by rw [dist_comm]; exact h₁a
  have h₂a' : dist c₂ a = r := by rw [dist_comm]; exact h₂a
  have h₃a' : dist c₃ a = r := by rw [dist_comm]; exact h₃a
  have h₁b' : dist c₁ b = r := by rw [dist_comm]; exact h₁b
  have h₂b' : dist c₂ b = r := by rw [dist_comm]; exact h₂b
  have h₃b' : dist c₃ b = r := by rw [dist_comm]; exact h₃b
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd (c₁ := a) (c₂ := b)
      (p₁ := c₁) (p₂ := c₂) (p := c₃) (r₁ := r) (r₂ := r)
      hab h₁₂ h₁a' h₂a' h₃a' h₁b' h₂b' h₃b' with h₃₁ | h₃₂
  · exact h₁₃ h₃₁.symm
  · exact h₂₃ h₃₂.symm

/-- **Part P1 of Erdős 827 (three equal-circumradius triangles sharing an edge).**
If the three triangles `abc`, `abd`, `abe` all share the edge `ab` and all have the same
circumradius `r`, then four of their five vertices are concyclic: some pair among `c, d, e`
determines the same circle of radius `r` through `a` and `b`, so `{a,b,·,·}` lies on one circle.

(Note: the two-triangle form is false in general: the two circles of radius `r` through `a`
and `b` are mirror images across the line `ab`, so `c` and `d` may lie on opposite sides and
not be concyclic. With three third vertices, two must land on the same one of the two circles,
which is exactly the geometric fact used in Martínez–Roldán-Pensado, Section 3.) -/
theorem erdos827_P1_three_equal_radius_triangles {a b c d e : ℝ²} {r : ℝ}
    (hab : a ≠ b)
    (h1 : OnCircleOfRadius {a, b, c} r)
    (h2 : OnCircleOfRadius {a, b, d} r)
    (h3 : OnCircleOfRadius {a, b, e} r) :
    Cospherical ({a, b, c, d} : Set ℝ²) ∨
      Cospherical ({a, b, c, e} : Set ℝ²) ∨
      Cospherical ({a, b, d, e} : Set ℝ²) := by
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  obtain ⟨c₃, hc₃⟩ := h3
  have h1a : dist a c₁ = r := hc₁ a (by simp)
  have h1b : dist b c₁ = r := hc₁ b (by simp)
  have h1c : dist c c₁ = r := hc₁ c (by simp)
  have h2a : dist a c₂ = r := hc₂ a (by simp)
  have h2b : dist b c₂ = r := hc₂ b (by simp)
  have h2d : dist d c₂ = r := hc₂ d (by simp)
  have h3a : dist a c₃ = r := hc₃ a (by simp)
  have h3b : dist b c₃ = r := hc₃ b (by simp)
  have h3e : dist e c₃ = r := hc₃ e (by simp)
  rcases eq_or_eq_or_eq_of_three_centers hab h1a h1b h2a h2b h3a h3b with h | h | h
  · -- the circles through `abc` and `abd` coincide
    subst h
    refine Or.inl ⟨c₁, r, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h1a
    · exact h1b
    · exact h1c
    · exact h2d
  · -- the circles through `abc` and `abe` coincide
    subst h
    refine Or.inr (Or.inl ⟨c₁, r, ?_⟩)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h1a
    · exact h1b
    · exact h1c
    · exact h3e
  · -- the circles through `abd` and `abe` coincide
    subst h
    refine Or.inr (Or.inr ⟨c₂, r, ?_⟩)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h2a
    · exact h2b
    · exact h2d
    · exact h3e

end Erdos827P1
