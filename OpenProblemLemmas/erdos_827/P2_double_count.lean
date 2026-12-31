module

public import Mathlib

@[expose] public section

open Finset
open scoped BigOperators Classical

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos827P2

/-- The points of `S` lie on a circle of radius `r` (copied from the Erdős 827 statement). -/
def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

/-- Two triangles have the same circumradius. -/
def SameRadius (T T' : Finset ℝ²) : Prop :=
  ∃ r : ℝ, OnCircleOfRadius T r ∧ OnCircleOfRadius T' r

/-- Cardinality of a filtered finset as a sum of indicator terms. -/
lemma card_filter_eq_sum_ite {α : Type*} (s : Finset α) (q : α → Prop) [DecidablePred q] :
    (s.filter q).card = ∑ x ∈ s, if q x then (1 : ℕ) else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- General double-counting identity: summing, over `B ∈ A`, the number of ordered pairs
`(T, T')` of `Y`-elements with `rel B T`, `rel B T'`, `T ≠ T'` and `P T T'` equals summing,
over such pairs `(T, T')`, the number of common `B ∈ A` related to both `T` and `T'`. -/
theorem double_count_general {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (Y : Finset β) (rel : α → β → Prop) (P : β → β → Prop) :
    ∑ B ∈ A,
        (((Y.filter (fun T => rel B T)) ×ˢ (Y.filter (fun T => rel B T))).filter
          (fun p : β × β => p.2 ≠ p.1 ∧ P p.1 p.2)).card
      = ∑ p ∈ (Y ×ˢ Y).filter (fun p : β × β => p.2 ≠ p.1 ∧ P p.1 p.2),
          ((A.filter (fun B => rel B p.1 ∧ rel B p.2)).card) := by
  have hL : ∀ B ∈ A,
      (((Y.filter (fun T => rel B T)) ×ˢ (Y.filter (fun T => rel B T))).filter
          (fun p : β × β => p.2 ≠ p.1 ∧ P p.1 p.2)).card
        = ∑ p ∈ Y ×ˢ Y,
            if (rel B p.1 ∧ rel B p.2 ∧ (p.2 ≠ p.1 ∧ P p.1 p.2)) then (1 : ℕ) else 0 := by
    intro B _
    rw [card_filter_eq_sum_ite]
    have hprod : (Y.filter (fun T => rel B T)) ×ˢ (Y.filter (fun T => rel B T))
        = (Y ×ˢ Y).filter (fun p : β × β => rel B p.1 ∧ rel B p.2) := by
      ext p
      simp [Finset.mem_product, and_left_comm, and_assoc]
    rw [hprod, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : rel B p.1 <;> by_cases h2 : rel B p.2 <;>
      by_cases hc : p.2 ≠ p.1 ∧ P p.1 p.2 <;> simp [h1, h2, hc]
  have hR : ∑ p ∈ (Y ×ˢ Y).filter (fun p : β × β => p.2 ≠ p.1 ∧ P p.1 p.2),
        ((A.filter (fun B => rel B p.1 ∧ rel B p.2)).card)
      = ∑ p ∈ Y ×ˢ Y,
          ∑ B ∈ A,
            if (rel B p.1 ∧ rel B p.2 ∧ (p.2 ≠ p.1 ∧ P p.1 p.2)) then (1 : ℕ) else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rw [card_filter_eq_sum_ite]
    by_cases hc : p.2 ≠ p.1 ∧ P p.1 p.2 <;> simp [hc]
  calc
    ∑ B ∈ A,
        (((Y.filter (fun T => rel B T)) ×ˢ (Y.filter (fun T => rel B T))).filter
          (fun p : β × β => p.2 ≠ p.1 ∧ P p.1 p.2)).card
        = ∑ B ∈ A, ∑ p ∈ Y ×ˢ Y,
            if (rel B p.1 ∧ rel B p.2 ∧ (p.2 ≠ p.1 ∧ P p.1 p.2)) then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl hL
    _ = ∑ p ∈ Y ×ˢ Y, ∑ B ∈ A,
            if (rel B p.1 ∧ rel B p.2 ∧ (p.2 ≠ p.1 ∧ P p.1 p.2)) then (1 : ℕ) else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ (Y ×ˢ Y).filter (fun p : β × β => p.2 ≠ p.1 ∧ P p.1 p.2),
          ((A.filter (fun B => rel B p.1 ∧ rel B p.2)).card) := hR.symm

/-- Part P2 of Erdős 827: the Section 3 double count. The sum over edges `B` of the number of
ordered pairs `(T, T')` of triples containing `B` with the same circumradius equals the sum over
ordered pairs `(T, T')` of triples with the same circumradius of the number of common pairs
`B ⊆ T ∩ T'`. -/
theorem erdos827_P2_double_count (X : Finset ℝ²) :
    ∑ B ∈ X.powersetCard 2,
        ((((X.powersetCard 3).filter (fun T => B ⊆ T)) ×ˢ
            ((X.powersetCard 3).filter (fun T => B ⊆ T))).filter
          (fun p : Finset ℝ² × Finset ℝ² => p.2 ≠ p.1 ∧ SameRadius p.1 p.2)).card
      = ∑ p ∈ ((X.powersetCard 3) ×ˢ (X.powersetCard 3)).filter
          (fun p : Finset ℝ² × Finset ℝ² => p.2 ≠ p.1 ∧ SameRadius p.1 p.2),
          ((X.powersetCard 2).filter (fun B => B ⊆ p.1 ∧ B ⊆ p.2)).card := by
  have hL : ∀ B ∈ X.powersetCard 2,
      ((((X.powersetCard 3).filter (fun T => B ⊆ T)) ×ˢ
          ((X.powersetCard 3).filter (fun T => B ⊆ T))).filter
        (fun p : Finset ℝ² × Finset ℝ² => p.2 ≠ p.1 ∧ SameRadius p.1 p.2)).card
        = ∑ p ∈ (X.powersetCard 3) ×ˢ (X.powersetCard 3),
            if (B ⊆ p.1 ∧ B ⊆ p.2 ∧ (p.2 ≠ p.1 ∧ SameRadius p.1 p.2)) then (1 : ℕ) else 0 := by
    intro B _
    rw [card_filter_eq_sum_ite]
    have hprod : ((X.powersetCard 3).filter (fun T => B ⊆ T)) ×ˢ
          ((X.powersetCard 3).filter (fun T => B ⊆ T))
        = ((X.powersetCard 3) ×ˢ (X.powersetCard 3)).filter
            (fun p : Finset ℝ² × Finset ℝ² => B ⊆ p.1 ∧ B ⊆ p.2) := by
      ext p
      simp [Finset.mem_product, and_left_comm, and_assoc]
    rw [hprod, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : B ⊆ p.1 <;> by_cases h2 : B ⊆ p.2 <;>
      by_cases hc : p.2 ≠ p.1 ∧ SameRadius p.1 p.2 <;> simp [h1, h2, hc]
  have hR : ∑ p ∈ ((X.powersetCard 3) ×ˢ (X.powersetCard 3)).filter
        (fun p : Finset ℝ² × Finset ℝ² => p.2 ≠ p.1 ∧ SameRadius p.1 p.2),
        ((X.powersetCard 2).filter (fun B => B ⊆ p.1 ∧ B ⊆ p.2)).card
      = ∑ p ∈ (X.powersetCard 3) ×ˢ (X.powersetCard 3),
          ∑ B ∈ X.powersetCard 2,
            if (B ⊆ p.1 ∧ B ⊆ p.2 ∧ (p.2 ≠ p.1 ∧ SameRadius p.1 p.2)) then (1 : ℕ) else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rw [card_filter_eq_sum_ite]
    by_cases hc : p.2 ≠ p.1 ∧ SameRadius p.1 p.2 <;> simp [hc]
  calc
    ∑ B ∈ X.powersetCard 2,
        ((((X.powersetCard 3).filter (fun T => B ⊆ T)) ×ˢ
            ((X.powersetCard 3).filter (fun T => B ⊆ T))).filter
          (fun p : Finset ℝ² × Finset ℝ² => p.2 ≠ p.1 ∧ SameRadius p.1 p.2)).card
        = ∑ B ∈ X.powersetCard 2, ∑ p ∈ (X.powersetCard 3) ×ˢ (X.powersetCard 3),
            if (B ⊆ p.1 ∧ B ⊆ p.2 ∧ (p.2 ≠ p.1 ∧ SameRadius p.1 p.2)) then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl hL
    _ = ∑ p ∈ (X.powersetCard 3) ×ˢ (X.powersetCard 3),
            ∑ B ∈ X.powersetCard 2,
              if (B ⊆ p.1 ∧ B ⊆ p.2 ∧ (p.2 ≠ p.1 ∧ SameRadius p.1 p.2)) then (1 : ℕ) else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ ((X.powersetCard 3) ×ˢ (X.powersetCard 3)).filter
          (fun p : Finset ℝ² × Finset ℝ² => p.2 ≠ p.1 ∧ SameRadius p.1 p.2),
          ((X.powersetCard 2).filter (fun B => B ⊆ p.1 ∧ B ⊆ p.2)).card := hR.symm

/-- For two distinct triples from `X`, the number of common pairs is one exactly when they
intersect in two points, and zero otherwise. -/
theorem erdos827_P2_common_pairs_card (X : Finset ℝ²) {T T' : Finset ℝ²}
    (hT : T ∈ X.powersetCard 3) (hT' : T' ∈ X.powersetCard 3) (hne : T ≠ T') :
    ((X.powersetCard 2).filter (fun B => B ⊆ T ∧ B ⊆ T')).card
      = if (T ∩ T').card = 2 then 1 else 0 := by
  have hTsub : T ⊆ X := (Finset.mem_powersetCard.mp hT).1
  have hT'sub : T' ⊆ X := (Finset.mem_powersetCard.mp hT').1
  have hTc : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
  have hT'c : T'.card = 3 := (Finset.mem_powersetCard.mp hT').2
  have hset : (X.powersetCard 2).filter (fun B => B ⊆ T ∧ B ⊆ T')
      = (T ∩ T').powersetCard 2 := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    constructor
    · rintro ⟨⟨_, hcard⟩, hsub⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨?_, hcard⟩, hsub⟩
      exact hsub.1.trans hTsub
  have hle : (T ∩ T').card ≤ 2 := by
    have hssub : T ∩ T' ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
      intro heq
      apply hne
      have hsub : T ⊆ T' := by
        rw [← heq]
        exact Finset.inter_subset_right
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have := Finset.card_lt_card hssub
    omega
  rw [hset, Finset.card_powersetCard]
  have hcases : (T ∩ T').card = 0 ∨ (T ∩ T').card = 1 ∨ (T ∩ T').card = 2 := by omega
  rcases hcases with h0 | h1 | h2 <;> simp_all

end Erdos827P2
