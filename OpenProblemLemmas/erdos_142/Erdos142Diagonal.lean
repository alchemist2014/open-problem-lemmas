module

public import Mathlib

@[expose] public section

-- The arithmetic-progression definitions below are copied from
-- FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean (The Formal Conjectures Authors,
-- Apache-2.0), so that this file compiles against Mathlib alone.
namespace Set

variable {α : Type*} [AddCommMonoid α]

def IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

namespace IsAPOfLength

theorem card {s : Set α} {l : ℕ∞} (h : s.IsAPOfLength l) : ENat.card s = l :=
  h.choose_spec.choose_spec.1

end IsAPOfLength

def IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

theorem IsAPOfLength.not_isAPOfLengthFree {s : Set α} {l : ℕ∞}
    (hs : s.IsAPOfLength l) (hl : 1 < l) : ¬s.IsAPOfLengthFree l := by
  simpa [Set.IsAPOfLengthFree] using ⟨s, le_rfl, ⟨hs, hl⟩⟩

noncomputable def IsAPOfLengthFree.maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}

end Set

namespace Erdos142Diagonal

open Set.IsAPOfLengthFree

private theorem free_of_small_card (S : Finset ℕ) (k : ℕ) (h : S.card < k) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  intro T hTS hAP
  have hle := Set.encard_mono hTS
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  have hc : T.encard = k := hAP.card
  rw [hc] at hle
  exact False.elim ((not_le_of_gt h) (by exact_mod_cast hle))

private theorem interval_is_ap (n : ℕ) :
    ((Finset.Icc 1 n : Finset ℕ) : Set ℕ).IsAPOfLength n := by
  refine ⟨1, 1, ?_, ?_⟩
  · change ((Finset.Icc 1 n : Finset ℕ) : Set ℕ).encard = _
    rw [Set.encard_coe_eq_coe_finsetCard]
    simp
  · ext x
    constructor
    · intro hx
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
      exact ⟨x - 1, by exact_mod_cast (show x - 1 < n by omega), by simp; omega⟩
    · rintro ⟨(i : ℕ), hi, rfl⟩
      have h : i < n := by exact_mod_cast hi
      apply Finset.mem_Icc.mpr
      change 1 ≤ 1 + i • (1 : ℕ) ∧ 1 + i • (1 : ℕ) ≤ n
      simpa [Nat.add_comm] using (show 1 ≤ i + 1 ∧ i + 1 ≤ n by omega)

theorem above_diagonal (n k : ℕ) (hnk : n < k) : maxCard k n = n := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨Finset.Icc 1 n, fun _ hx => hx, free_of_small_card _ _ (by simpa using hnk), by simp⟩
  · rintro _ ⟨S, hs, _, rfl⟩
    simpa using Finset.card_le_card hs

theorem on_diagonal (n : ℕ) (hn : 2 ≤ n) : maxCard n n = n - 1 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨Finset.Icc 1 (n - 1), Finset.Icc_subset_Icc_right (by omega), ?_, by simp⟩
    apply free_of_small_card
    simp
    omega
  · rintro _ ⟨S, hs, hf, rfl⟩
    have hne : S ≠ Finset.Icc 1 n := by
      rintro rfl
      apply (interval_is_ap n).not_isAPOfLengthFree _ hf
      exact_mod_cast (show 1 < n by omega)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩)
    simp at hlt
    omega

theorem reversed_bound_fails :
    ¬ (∀ k N : ℕ, 4 ≤ k → maxCard k N ≤ maxCard 3 N) := by
  intro h
  have bad := h 4 3 (by decide)
  rw [above_diagonal 3 4 (by decide), on_diagonal 3 (by decide)] at bad
  omega

theorem reversed_bound_fails_R20 :
    ¬ (∀ k : ℕ, 4 ≤ k → ∀ N : ℕ, maxCard k N ≤ maxCard 3 N) :=
  fun h => reversed_bound_fails (fun k N hk => h k hk N)

end Erdos142Diagonal
