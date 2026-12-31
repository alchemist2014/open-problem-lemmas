module

public import Mathlib

@[expose] public section

open Finset
open scoped BigOperators Classical

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos827P3

/-! # Erdős 827, P3 partial step

The target last step is

`forall X, X.card = 37 -> InGeneralPosition X -> H1 -> H2 -> H3 -> H4 -> H5 ->
  exists Y subset X, Y.card = 5 /\ HasDistinctCircumradii Y`

where `H5` is the block

`forall a b in X, a != b -> 199 <= #(4-subsets Q of X containing a,b with
HasDistinctCircumradii Q) and exists M ... 9 disjoint extensions`.

This file copies the relevant definitions and records the following proved partial
consequences of the hypotheses `H1`--`H5`:

* `P3_combined_bound`: combining the `H1` double-count inequality with the `H2`
  hull inequality gives
  `18648 + 798 * #extreme points <= excess`;
* `P3_H3_dense_triangles`: the `H3` count of `13` pairs at a point upgrades to
  `13` triangles through that point of the same radius, for each of the two radii;
* `H5Block.exists_rainbow_four`: from the `H5` block, any pair lies in a
  four-subset with distinct circumradii;
* `erdos827_P3_partial`: packages the `H1`--`H4` consequences (the hypotheses `H4`, `X.card = 37` and `InGeneralPosition X` are accepted and not used).

The remaining missing step is the uniform `199` count and the nine disjoint
extensions in the `H5` block for an arbitrary pair `a != b`. -/

/-- The points of `S` lie on a circle of radius `r` (copied from the Erdős 827 statement). -/
def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

/-- Distinct triples of points of `S` never lie on circles of the same radius. -/
def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

/-- No three points of `A` are collinear. -/
def NonTrilinear (A : Set ℝ²) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
    ¬ Collinear ℝ ({x, y, z} : Set ℝ²)

/-- No four points of `A` lie on a common circle. -/
def NoFourConcyclic (A : Set ℝ²) : Prop :=
  ∀ T ⊆ A, T.ncard = 4 → ¬ EuclideanGeometry.Cospherical T

/-- General position: no three collinear and no four concyclic. -/
def InGeneralPosition (A : Set ℝ²) : Prop :=
  NonTrilinear A ∧ NoFourConcyclic A

/-- The `H5` block of the target statement. -/
def H5Block (X : Finset ℝ²) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
    199 ≤ ((X.powersetCard 4).filter (fun Q =>
      a ∈ Q ∧ b ∈ Q ∧ HasDistinctCircumradii Q)).card ∧
    ∃ M : Finset (Finset ℝ²),
      ((∀ e ∈ M, e ⊆ (X.erase a).erase b ∧ e.card = 2 ∧
        HasDistinctCircumradii (insert a (insert b e))) ∧
        (M : Set (Finset ℝ²)).Pairwise Disjoint) ∧ M.card = 9

/-- `H3` counts pairs `B` in `X \ {a}` by the radius of the triangle `insert a B`.
The map `B |-> insert a B` is injective and lands in the triangles through `a` of the
same radius, so the pair count upgrades to a triangle count. -/
theorem P3_H3_dense_triangles (X : Finset ℝ²) {a : ℝ²} (ha : a ∈ X) {r : ℝ}
    (h : 13 ≤ (((X.erase a).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert a B) r)).card) :
    13 ≤ ((X.powersetCard 3).filter
      (fun T => a ∈ T ∧ OnCircleOfRadius T r)).card := by
  classical
  let S := ((X.erase a).powersetCard 2).filter
    (fun B => OnCircleOfRadius (insert a B) r)
  let T := (X.powersetCard 3).filter
    (fun U => a ∈ U ∧ OnCircleOfRadius U r)
  have hS : S.card = (((X.erase a).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert a B) r)).card := rfl
  have hsub : S.image (fun B : Finset ℝ² => insert a B) ⊆ T := by
    intro U hU
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hBp, hcirc⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hBp
    have haB : a ∉ B := by
      intro ha'
      exact (Finset.mem_erase.mp (hBsub ha')).1 rfl
    refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self a B, hcirc⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact Finset.mem_of_mem_erase (hBsub hx)
    · rw [Finset.card_insert_of_notMem haB, hBcard]
  have hinj : Set.InjOn (fun B : Finset ℝ² => insert a B) (S : Set (Finset ℝ²)) := by
    intro B hB B' hB' heq
    have haB : a ∉ B := by
      obtain ⟨hBp, -⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBsub, -⟩ := Finset.mem_powersetCard.mp hBp
      intro ha'
      exact (Finset.mem_erase.mp (hBsub ha')).1 rfl
    have haB' : a ∉ B' := by
      obtain ⟨hBp, -⟩ := Finset.mem_filter.mp hB'
      obtain ⟨hBsub, -⟩ := Finset.mem_powersetCard.mp hBp
      intro ha'
      exact (Finset.mem_erase.mp (hBsub ha')).1 rfl
    have := congrArg (fun s : Finset ℝ² => s.erase a) heq
    simpa [Finset.erase_insert haB, Finset.erase_insert haB'] using this
  have hcard : (S.image (fun B : Finset ℝ² => insert a B)).card = S.card :=
    Finset.card_image_of_injOn hinj
  have hle : (S.image (fun B : Finset ℝ² => insert a B)).card ≤ T.card :=
    Finset.card_le_card hsub
  have hScard : 13 ≤ S.card := by simpa [S] using h
  have hle' : S.card ≤ T.card := by omega
  show 13 ≤ T.card
  exact le_trans hScard hle'

/-- Combining `H1` and `H2`: writing `S` for the pair sum and `E` for the excess sum,
`23310 + 21 * S <= E` and `38 * ext <= 222 + S` give
`18648 + 798 * ext <= E`. -/
theorem P3_combined_bound (X : Finset ℝ²)
    (hH1 : 23310 + 21 * (∑ B ∈ X.powersetCard 2,
      (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
          ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12))
    (hH2 : 38 * (X.filter (fun x =>
        x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
      222 + ∑ B ∈ X.powersetCard 2,
        (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
            ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) :
    18648 + 798 * (X.filter (fun x =>
        x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) := by
  set S : ℕ := ∑ B ∈ X.powersetCard 2,
    (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  set E : ℕ := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  set ext : ℕ := (X.filter (fun x =>
    x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card
  have h1 : 23310 + 21 * S ≤ E := by simpa [S, E] using hH1
  have h2 : 38 * ext ≤ 222 + S := by simpa [S, ext] using hH2
  have h3 : 21 * (38 * ext) ≤ 21 * (222 + S) := Nat.mul_le_mul_left 21 h2
  have h4 : 21 * (38 * ext) = 798 * ext := by ring
  have h5 : 21 * (222 + S) = 4662 + 21 * S := by ring
  rw [h4, h5] at h3
  omega

/-- Packaging the `H1`--`H4` consequences: the combined bound and the upgrade of `H3`
to triangle counts. The uniform `199` count and nine disjoint extensions in the `H5`
block are not yet derived. -/
theorem erdos827_P3_partial (X : Finset ℝ²) (_hcard : X.card = 37)
    (_hgp : InGeneralPosition (X : Set ℝ²))
    (hH1 : 23310 + 21 * (∑ B ∈ X.powersetCard 2,
      (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
          ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12))
    (hH2 : 38 * (X.filter (fun x =>
        x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
      222 + ∑ B ∈ X.powersetCard 2,
        (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
            ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card))
    (hH3 : ∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) r)).card ∧
      13 ≤ (((X.erase a).powersetCard 2).filter
        (fun B => OnCircleOfRadius (insert a B) s)).card)
    (_hH4 : ∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
      (X.filter (fun x =>
        α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
          2 * β * (x 0 - c 0) * (x 1 - c 1) = γ)).card ≤ 24) :
    (18648 + 798 * (X.filter (fun x =>
        x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) ∧
    (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
      13 ≤ ((X.powersetCard 3).filter
        (fun T => a ∈ T ∧ OnCircleOfRadius T r)).card ∧
      13 ≤ ((X.powersetCard 3).filter
        (fun T => a ∈ T ∧ OnCircleOfRadius T s)).card) := by
  constructor
  · exact P3_combined_bound X hH1 hH2
  · obtain ⟨a, ha, r, s, hrs, hr, hs⟩ := hH3
    exact ⟨a, ha, r, s, hrs,
      P3_H3_dense_triangles X ha hr, P3_H3_dense_triangles X ha hs⟩

/-- From the `H5` block, every distinct pair lies in a four-subset with distinct
circumradii (immediate from the `199` lower bound). -/
theorem H5Block.exists_rainbow_four {X : Finset ℝ²} (hH5 : H5Block X)
    {a b : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∃ Q ∈ X.powersetCard 4, a ∈ Q ∧ b ∈ Q ∧ HasDistinctCircumradii Q := by
  classical
  obtain ⟨h199, -⟩ := hH5 a ha b hb hab
  have hpos : 0 < ((X.powersetCard 4).filter
      (fun Q => a ∈ Q ∧ b ∈ Q ∧ HasDistinctCircumradii Q)).card := by omega
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter] at hQ
  exact ⟨Q, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2⟩

end Erdos827P3
