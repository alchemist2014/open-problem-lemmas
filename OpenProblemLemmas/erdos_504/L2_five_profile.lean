module

public import Mathlib

@[expose] public section

namespace Erdos504

/-! L2': five-centre profile bound. For a 5-element set of exponents whose
    sorted profile is dominated by (n-2, n-3, n-3, n-4, n-4), the total
    weight is at most 2^(n-1) + 2^(n-3). -/

theorem L2_five_profile_fin (n : Nat) (hn : 7 ≤ n) (r : Fin 5 → Nat)
    (h0 : r 0 ≤ n - 2) (h1 : r 1 ≤ n - 3) (h2 : r 2 ≤ n - 3)
    (h3 : r 3 ≤ n - 4) (h4 : r 4 ≤ n - 4) :
    (∑ i : Fin 5, 2 ^ (r i)) ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
  have e1 : 2 ^ (n - 1) = 8 * 2 ^ (n - 4) := by
    have : n - 1 = (n - 4) + 3 := by omega
    rw [this, pow_add]; ring
  have e2 : 2 ^ (n - 2) = 4 * 2 ^ (n - 4) := by
    have : n - 2 = (n - 4) + 2 := by omega
    rw [this, pow_add]; ring
  have e3 : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
    have : n - 3 = (n - 4) + 1 := by omega
    rw [this, pow_add]; ring
  have b0 : 2 ^ (r 0) ≤ 4 * 2 ^ (n - 4) := by rw [← e2]; exact Nat.pow_le_pow_right (by norm_num) h0
  have b1 : 2 ^ (r 1) ≤ 2 * 2 ^ (n - 4) := by rw [← e3]; exact Nat.pow_le_pow_right (by norm_num) h1
  have b2 : 2 ^ (r 2) ≤ 2 * 2 ^ (n - 4) := by rw [← e3]; exact Nat.pow_le_pow_right (by norm_num) h2
  have b3 : 2 ^ (r 3) ≤ 2 ^ (n - 4) := Nat.pow_le_pow_right (by norm_num) h3
  have b4 : 2 ^ (r 4) ≤ 2 ^ (n - 4) := Nat.pow_le_pow_right (by norm_num) h4
  rw [Fin.sum_univ_five, e1, e3]
  omega

theorem L2_five_profile_general {α : Type*} [DecidableEq α] (P : Finset α) (hP : P.card = 5)
    (r : α → Nat) (n : Nat) (hn : 7 ≤ n)
    (hmax : ∀ v ∈ P, r v ≤ n - 2)
    (h1 : (P.filter (fun v => n - 2 ≤ r v)).card ≤ 1)
    (h2 : (P.filter (fun v => n - 3 ≤ r v)).card ≤ 3)
    (h3 : (P.filter (fun v => n - 4 ≤ r v)).card ≤ 5) :
    (∑ v ∈ P, 2 ^ (r v)) ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
  clear h3
  let e : P ≃ Fin 5 := P.equivFin.trans (finCongr hP)
  let f : Fin 5 → Nat := fun i => r (e.symm i)
  let σ : Equiv.Perm (Fin 5) := Tuple.sort f
  let g : Fin 5 → Nat := f ∘ σ
  have hgmono : Monotone g := Tuple.monotone_sort f
  -- count transfer
  have hcount : ∀ t : Nat,
      (Finset.univ.filter (fun i : Fin 5 => t ≤ g i)).card
        = (P.filter (fun v => t ≤ r v)).card := by
    intro t
    refine Finset.card_bij (fun i _ => (e.symm (σ i) : α)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨(e.symm (σ i)).2, hi⟩
    · intro i1 _ i2 _ h
      have h1' : (e.symm (σ i1) : P) = (e.symm (σ i2) : P) := Subtype.coe_injective h
      exact σ.injective (e.symm.injective h1')
    · intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvp, hrv⟩ := hv
      refine ⟨σ.symm (e ⟨v, hvp⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show t ≤ g (σ.symm (e ⟨v, hvp⟩))
        have : g (σ.symm (e ⟨v, hvp⟩)) = r v := by
          simp [g, f]
        rw [this]; exact hrv
      · show (e.symm (σ (σ.symm (e ⟨v, hvp⟩))) : α) = v
        simp
  -- top bound
  have hg4 : g 4 ≤ n - 2 := by
    have : g 4 = r (e.symm (σ 4)) := rfl
    rw [this]
    exact hmax _ (e.symm (σ 4)).2
  -- g 3 <= n-3
  have hg3 : g 3 ≤ n - 3 := by
    by_contra hcon
    have hge : n - 2 ≤ g 3 := by omega
    have hsub : ({(3 : Fin 5), 4} : Finset (Fin 5)) ⊆
        Finset.univ.filter (fun i : Fin 5 => n - 2 ≤ g i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl
      · exact hge
      · exact le_trans hge (hgmono (by decide))
    have hc := Finset.card_le_card hsub
    have hcard : ({(3 : Fin 5), 4} : Finset (Fin 5)).card = 2 := by decide
    have := hcount (n - 2)
    omega
  -- g 1 <= n-4
  have hg1 : g 1 ≤ n - 4 := by
    by_contra hcon
    have hge : n - 3 ≤ g 1 := by omega
    have hsub : ({(1 : Fin 5), 2, 3, 4} : Finset (Fin 5)) ⊆
        Finset.univ.filter (fun i : Fin 5 => n - 3 ≤ g i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl | rfl | rfl
      · exact hge
      · exact le_trans hge (hgmono (by decide))
      · exact le_trans hge (hgmono (by decide))
      · exact le_trans hge (hgmono (by decide))
    have hc := Finset.card_le_card hsub
    have hcard : ({(1 : Fin 5), 2, 3, 4} : Finset (Fin 5)).card = 4 := by decide
    have := hcount (n - 3)
    omega
  have hg0 : g 0 ≤ n - 4 := le_trans (hgmono (by decide)) hg1
  have hg2 : g 2 ≤ n - 3 := le_trans (hgmono (by decide)) hg3
  -- sum identity
  have hsum1 : (∑ v ∈ P, 2 ^ (r v)) = ∑ i : Fin 5, 2 ^ (f i) := by
    refine Finset.sum_bij (fun v hv => e ⟨v, hv⟩) ?_ ?_ ?_ ?_
    · intro v hv; exact Finset.mem_univ _
    · intro a ha b hb h; exact congrArg Subtype.val (e.injective h)
    · intro i hi; exact ⟨(e.symm i : P), (e.symm i).2, by simp⟩
    · intro v hv; simp [f]
  have hsum2 : (∑ i : Fin 5, 2 ^ (f i)) = ∑ i : Fin 5, 2 ^ (g i) := by
    rw [← Equiv.sum_comp σ (fun i : Fin 5 => 2 ^ (f i))]
    rfl
  rw [hsum1, hsum2]
  -- apply fin lemma with reversed index
  have hrev : (∑ i : Fin 5, 2 ^ (g i)) = ∑ i : Fin 5, 2 ^ (g (Fin.revPerm i)) := by
    rw [Equiv.sum_comp Fin.revPerm (fun i : Fin 5 => 2 ^ (g i))]
  rw [hrev]
  have h0 : g (Fin.revPerm 0) ≤ n - 2 := by
    have : Fin.revPerm (0 : Fin 5) = 4 := by decide
    rw [this]; exact hg4
  have h1' : g (Fin.revPerm 1) ≤ n - 3 := by
    have : Fin.revPerm (1 : Fin 5) = 3 := by decide
    rw [this]; exact hg3
  have h2' : g (Fin.revPerm 2) ≤ n - 3 := by
    have : Fin.revPerm (2 : Fin 5) = 2 := by decide
    rw [this]; exact hg2
  have h3' : g (Fin.revPerm 3) ≤ n - 4 := by
    have : Fin.revPerm (3 : Fin 5) = 1 := by decide
    rw [this]; exact hg1
  have h4' : g (Fin.revPerm 4) ≤ n - 4 := by
    have : Fin.revPerm (4 : Fin 5) = 0 := by decide
    rw [this]; exact hg0
  exact L2_five_profile_fin n hn (fun i => g (Fin.revPerm i)) h0 h1' h2' h3' h4'

end Erdos504
