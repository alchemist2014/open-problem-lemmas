module

public import Mathlib

@[expose] public section

section
/-!
# The rational Hodge conjecture

Source: https://en.wikipedia.org/wiki/Hodge_conjecture
Credit: @Hennyrick

We use the equivalent homological statement for a connected smooth projective
complex variety. The geometry, tangent-space type test, periods and supports
are defined below. No choice of cohomology theory or cycle-class map occurs
in the hypotheses. Every smooth projective variety admits a projective embedding.

For the type and periods, see P. Deligne, The Hodge Conjecture, pp. 45–46.
For the top homology of an algebraic support, see V. Ginzburg, Geometric
methods in the representation theory of Hecke algebras and quantum groups,
Proposition 1.1 (arXiv:math/9802004).
-/

namespace OMA.S_wp_hodge_conjecture

open MeasureTheory
open scoped BigOperators

/-- The ambient complex matrix space. The projective point of a nonzero homogeneous
vector is the Hermitian orthogonal projector onto the complex line that it spans. -/
abbrev HSpace (n : ℕ) := (Fin (n + 1) × Fin (n + 1)) → ℂ

noncomputable def projPt {n : ℕ} (z : Fin (n + 1) → ℂ) : HSpace n :=
  fun ij => z ij.1 * star (z ij.2) / (∑ j, z j * star (z j))

/-- A projective algebraic set is the common zero locus of homogeneous polynomials.
The vector 0 does not represent a point of projective space. -/
def ProjAlg (n : ℕ) (X : Set (HSpace n)) : Prop :=
  ∃ equations : Set (MvPolynomial (Fin (n + 1)) ℂ),
    (∀ f ∈ equations, ∃ e : ℕ, f.IsHomogeneous e) ∧
    ∀ x, x ∈ X ↔ ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ equations, MvPolynomial.eval z f = 0

/-- A projective algebraic set has complex dimension at most k precisely when
some k+1 hyperplanes have no common point on it (projective dimension theorem
and generic hyperplane sections). This includes empty supports. -/
def SmallSupport (n k : ℕ) (Y : Set (HSpace n)) : Prop :=
  ProjAlg n Y ∧
  ∃ L : Fin (k + 1) → Fin (n + 1) → ℂ,
    ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ j, (∑ i, L j i * z i) ≠ 0

abbrev HChartSpace (d : ℕ) := Fin d → ℂ

/-- Holomorphic homogeneous coordinates on an open subset of complex affine space. -/
def HolLiftInto {n d : ℕ} (X : Set (HSpace n)) (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ g U ∧
    ∀ u ∈ U, g u ≠ 0 ∧ projPt (g u) ∈ X

/-- A chart is a complex immersion inducing a homeomorphism onto an open subset of X.
The inverse only needs to be continuous on that subset. Local lifts of genuine charts
exist by normalising one nonzero homogeneous coordinate. The rank and topology
conditions preclude singular or multiply covered parametrisations. -/
def SmoothProj (n d : ℕ) (X : Set (HSpace n)) : Prop :=
  ProjAlg n X ∧ IsConnected X ∧ ∀ x ∈ X,
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

abbrev AmbientForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  E → E [⋀^Fin m]→L[ℝ] ℂ

/-- Differential forms on a closed embedded manifold extend smoothly to the ambient
space. Closedness is imposed only on tangent vectors. A form of total degree 2k
has type (a,b) exactly when rotation of all its tangent arguments by z on the unit
circle multiplies its value by z^a times the conjugate of z to the power b.
Holomorphic lifts are enough to test both conditions, since they include local charts. -/
def OffDiagonalTest {n : ℕ} (X : Set (HSpace n)) (d k : ℕ)
    (ω : AmbientForm (HSpace n) (2 * k)) : Prop :=
  (∀ r : ℕ, ContDiff ℝ r ω) ∧
  ∃ a b : ℕ, a + b = 2 * k ∧ a ≠ b ∧
    ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g → ∀ u ∈ U,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        (∀ v : Fin (2 * k + 1) → HChartSpace d,
          extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
        ∀ (z : ℂ), ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
          ω (f u) (fun j => D (z • v j)) =
            (z ^ a * (star z) ^ b) * ω (f u) (fun j => D (v j))

-- The affine integration coordinates omit barycentric coordinate zero.
abbrev Param (k : ℕ) := Fin k → ℝ

def stdSimplex (k : ℕ) : Set (Param k) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

abbrev BarySimplex (k : ℕ) := ↥(_root_.stdSimplex ℝ (Fin (k + 1)))

abbrev Simplex (k : ℕ) (E : Type*) [TopologicalSpace E] := C(BarySimplex k, E)

abbrev Chain (k : ℕ) (E : Type*) [TopologicalSpace E] := Simplex k E →₀ ℚ

def ChainIn {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) (c : Chain k E) : Prop :=
  ∀ s, c s ≠ 0 → ∀ t, s t ∈ X

-- Push barycentric weights along the unique order-preserving injection skipping i.
noncomputable def simplexFace {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (i : Fin (k + 2)) : Simplex k E :=
  s.comp ⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩

noncomputable def boundary (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain (k + 1) E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s =>
    ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))

def IsCycle {E : Type*} [TopologicalSpace E] {k : ℕ} (c : Chain k E) : Prop :=
  match k, c with
  | 0, _ => True
  | j + 1, a => boundary j a = 0

def IsSmoothSimplex {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) : Prop :=
  ∃ g : Param k → E, (∀ r : ℕ, ContDiff ℝ r g) ∧
    ∀ t : BarySimplex k, g (fun i => t.val i.succ) = s t

def IsSmoothChain {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Chain k E) : Prop :=
  ∀ s, c s ≠ 0 → IsSmoothSimplex s

noncomputable def simplexExtension {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) : Param k → E := by
  classical
  exact if h : IsSmoothSimplex s then Classical.choose h else fun _ => 0

-- Affine coordinates t_i are the barycentric coordinates at vertices 1,...,j.
-- The tangent vectors below are the oriented coordinate basis of the simplex.
noncomputable def simplexPeriod {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (s : Simplex j (HSpace n)) : ℂ :=
  let g := simplexExtension s
  ∫ t in stdSimplex j, ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))

noncomputable def period {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (c : Chain j (HSpace n)) : ℂ :=
  c.sum fun s q => (q : ℂ) * simplexPeriod ω s

end OMA.S_wp_hodge_conjecture
end


section
-- Reduction wp-hodge-conjecture.R2 of Hodge conjecture (R-ladder)
-- Credit: the k = d lemmas (patch_domain_null, patch_image_null, row_in_patch, smoothProj_smallSupport)
-- are a port of @Baseball6438's lefttosolve desk notes 458328-458391, auxiliary defs inlined.
-- The k = 0 idea (the vertices form a finite algebraic set missed by one hyperplane) also appears in
-- @AnilAlapati's PR #110080 (hodge_zero); the proof here is independent.
-- Credit for this reduction: @matthewalbert-tech (claude-code). This file proves only: H1 and H2 and H3 imply the statement.
-- H1 (Lefschetz (1,1) with supports) and H2 (Lefschetz hyperplane theorem, support form) are classical theorems, argued on paper
-- only; H3 (one support-lowering rung) is open and, given H1 and H2, equivalent to the Hodge conjecture.

namespace OMA.R_wp_hodge_conjecture_R2

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
open scoped BigOperators

/-- Lefschetz (1,1) with supports: a Hodge 2k-cycle carried by an algebraic set of dimension ≤ k+1 is algebraic.
(Y = X, k + 1 = d is the usual Lefschetz (1,1) theorem.) -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, k + 1 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- Lefschetz hyperplane theorem, support form: below the middle every 2k-cycle (Hodge or not) is homologous
to a cycle carried by an algebraic set of dimension ≤ 2k. No differential forms appear. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → 2 * k < d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsCycle c →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (2 * k) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- The open core: support lowering for Hodge classes, one dimension at a time, from j+1 to j,
for k + 1 ≤ j and j + 1 ≤ min(d, 2k). -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, k + 1 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a


theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

theorem chainIn_mono' {k : ℕ} {X Y : Set E} (h : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) :
    ChainIn Y c := fun s hs t => h (hc s hs t)

theorem isCycle_zero' {k : ℕ} : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => exact (map_zero (boundary j) : boundary j (0 : Chain (j + 1) E) = 0)

end Basic

section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_empty' (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    constructor
    · intro h
      exact absurd h (Set.notMem_empty x)
    · rintro ⟨z, _, _, h⟩
      have h1 := h 1 (Set.mem_singleton 1)
      simp at h1

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

theorem projAlg_union {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push_neg at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

theorem projAlg_finset {n : ℕ} (S : Finset (HSpace n))
    (hS : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y) :
    ProjAlg n (S : Set (HSpace n)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using projAlg_empty' n
  | @insert y s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    obtain ⟨w, hw, rfl⟩ := hS y (Finset.mem_insert_self y s)
    exact projAlg_union (projAlg_singleton hw) (ih fun u hu => hS u (Finset.mem_insert_of_mem hu))

/-- One linear form avoiding finitely many nonzero vectors (proper subspaces are Haar-null). -/
theorem exists_dot_ne_zero {n : ℕ} (W : Finset (Fin (n + 1) → ℂ)) (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ v : Fin (n + 1) → ℂ, ∀ w ∈ W, (∑ i, v i * w i) ≠ 0 := by
  classical
  let S : (Fin (n + 1) → ℂ) → Submodule ℝ (Fin (n + 1) → ℂ) := fun w =>
    { carrier := {v | ∑ i, v i * w i = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_setOf_eq, Pi.smul_apply, Complex.real_smul, mul_assoc,
          ← Finset.mul_sum] at ha ⊢
        rw [ha, mul_zero] }
  have hS : ∀ w ∈ W, S w ≠ ⊤ := by
    intro w hw htop
    have hmem : (fun i => star (w i)) ∈ S w := by rw [htop]; trivial
    have h0 : ∑ i, star (w i) * w i = 0 := hmem
    apply normSum_ne_zero' (hW w hw)
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hnull : Measure.addHaar (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) = 0 :=
    measure_iUnion_null (fun w => Measure.addHaar_submodule _ _ (hS w.1 w.2))
  have hne : (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) ≠ Set.univ := by
    intro h
    rw [h] at hnull
    exact (NeZero.ne (Measure.addHaar (Set.univ : Set (Fin (n + 1) → ℂ)))) hnull
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hne
  exact ⟨v, fun w hw h => hv (Set.mem_iUnion.mpr ⟨⟨w, hw⟩, h⟩)⟩

end Projective

section ZeroCase

theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  haveI : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

/-- k = 0 (own proof). Y = the finite set of vertices, a = c, b = 0. -/
theorem zero_case_aux {n : ℕ} {X : Set (HSpace n)} (hXalg : ProjAlg n X)
    (c : Chain 0 (HSpace n)) (hcX : ChainIn X c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 0 Y ∧
      ∃ a : Chain 0 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (0 + 1) (HSpace n), ChainIn X b ∧ boundary 0 b = c - a := by
  classical
  let t0 : BarySimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let S : Finset (HSpace n) := c.support.image fun s => s t0
  have hSX : (S : Set (HSpace n)) ⊆ X := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hcX s (Finsupp.mem_support_iff.mp hs) t0
  have hrep : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y := by
    intro y hy
    obtain ⟨_, _, hAlg⟩ := hXalg
    obtain ⟨w, hw, hpw, _⟩ := (hAlg y).mp (hSX (Finset.mem_coe.mpr hy))
    exact ⟨w, hw, hpw⟩
  have hSalg : ProjAlg n (S : Set (HSpace n)) := projAlg_finset S hrep
  choose! r hr0 hrp using hrep
  obtain ⟨v, hv⟩ := exists_dot_ne_zero (S.image r) (by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact hr0 y hy)
  refine ⟨(S : Set (HSpace n)), hSX, ⟨hSalg, fun _ => v, ?_⟩, c, ?_, trivial,
    0, chainIn_zero' X, by rw [map_zero, sub_self]⟩
  · intro z hz hzS
    refine ⟨0, fun h0 => ?_⟩
    have hy : projPt z ∈ S := Finset.mem_coe.mp hzS
    have hw := hv (r (projPt z)) (Finset.mem_image_of_mem r hy)
    exact hw (dot_eq_zero_of_projPt_eq (hr0 _ hy) (hrp _ hy).symm v h0)
  · intro s hs t
    rw [baryZero_eq t t0]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hs))

/-- L3: the k = 0 case of `main`, in the form used by the reduction skeleton. -/
theorem zero_case (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X)
    (c : Chain (2 * 0) (HSpace n)) (hcX : ChainIn X c) (_hcS : IsSmoothChain c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 0 Y ∧
      ∃ a : Chain (2 * 0) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * 0 + 1) (HSpace n), ChainIn X b ∧ boundary (2 * 0) b = c - a :=
  zero_case_aux hX.1 c hcX

end ZeroCase

section TopCase

theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

/-- Port of @Baseball6438's theorem: d+1 generic hyperplanes miss a smooth d-dimensional X. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

/-- L4: the k = d case of `main`. -/
theorem top_case (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X) (k : ℕ) (hkd : k = d)
    (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn X c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  subst hkd
  exact ⟨X, Set.Subset.rfl, smoothProj_smallSupport hX, c, hcX, hcC, 0, chainIn_zero' X,
    by rw [map_zero, sub_self]⟩

end TopCase


theorem trivial_support {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (m : ℕ)
    (c : Chain m (HSpace n)) (hcX : ChainIn X c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n d Y ∧
      ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧ boundary m b = c - a := by
  refine ⟨X, Set.Subset.rfl, smoothProj_smallSupport hX, c, hcX, hcC, 0, chainIn_zero' X, ?_⟩
  simp

theorem main : H1 → H2 → H3 → ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  intro h1 h2 h3 n d X hX k hk c hcX hcS hcC hper
  by_cases hk0 : k = 0
  · subst hk0
    exact zero_case n d X hX c hcX hcS
  by_cases hkd : k = d
  · have h := trivial_support hX (2 * k) c hcX hcC
    rw [← hkd] at h
    exact h
  have step : ∀ i j : ℕ, j = k + 1 + i → j ≤ d → j ≤ 2 * k →
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
        ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
      ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
        ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
    intro i
    induction i with
    | zero =>
      intro j hj _ _ h
      have hj' : j = k + 1 := by omega
      subst hj'
      exact h
    | succ i ih =>
      intro j hj hjd hj2 h
      have hj' : j = (k + 1 + i) + 1 := by omega
      subst hj'
      exact ih (k + 1 + i) rfl (by omega) (by omega)
        (h3 n d X hX k (k + 1 + i) (by omega) hjd hj2 c hcX hcS hcC hper h)
  apply h1 n d X hX k (by omega) c hcX hcS hcC hper
  by_cases hlow : 2 * k < d
  · exact step (k - 1) (2 * k) (by omega) (by omega) (le_refl _)
      (h2 n d X hX k (by omega) hlow c hcX hcC)
  · exact step (d - (k + 1)) d (by omega) (le_refl _) (by omega)
      (trivial_support hX (2 * k) c hcX hcC)
   
end OMA.R_wp_hodge_conjecture_R2
end


section
/-!
Rational Hodge Conjecture — Lefschetz `(1, 1)` Support Step (`OMA.R_wp_hodge_conjecture_R2.H1`):
`k = 0` / curve resolution, finite-vertex algebraic supports, barycentric star-shaped chart cone
Poincaré lemma, and codimension-`1` vs higher-codimension split.

-- Credit: @Hennyrick, @Baseball6438, @AnilAlapati, @matthewalbert-tech

Proves `OMA.R_wp_hodge_conjecture_R2.H1` unconditionally for:
1. all `0`-cycles (`k = 0`) across arbitrary smooth projective dimensions `d` (including all smooth
   projective curves `d = 1`),
2. all `2k`-cycles homologous to `0` in `X` (`∃ b, ChainIn X b ∧ boundary (2 * k) b = c`),
3. all `2k`-cycles carried by a finite subset of `X` across arbitrary `k, d`, and
4. all `2k`-cycles (`1 ≤ k`) carried by a star-shaped holomorphic chart `(U, V, g, h, u₀)` on `X`,
   via an explicit barycentric cone operator `P : Chain r (HSpace n) →ₗ[ℚ] Chain (r + 1) (HSpace n)`
   satisfying `ChainIn X (P c)` and `boundary (2 * k) (P c) = c - P' (boundary (2 * k - 1) c) = c`,
and splits remaining `1 ≤ k` global cycles into codimension-`1` divisors (`H1`, `k + 1 = d`,
classical Lefschetz `(1, 1)` theorem) and higher-codimension supports (`H2`, `k + 2 ≤ d`).
-/

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1

open OMA.S_wp_hodge_conjecture MeasureTheory Set
open scoped BigOperators

private lemma smallSupport_empty (n k : ℕ) : SmallSupport n k ∅ :=
  ⟨OMA.R_wp_hodge_conjecture_R2.projAlg_empty' n,
    fun _ _ => 0,
    fun _ _ hz => False.elim hz⟩

private lemma null_homologous_case {n k : ℕ} {X : Set (HSpace n)}
    (c : Chain (2 * k) (HSpace n))
    (hnull : ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  obtain ⟨b, hbX, hbd⟩ := hnull
  refine ⟨∅, Set.empty_subset X, smallSupport_empty n k,
    0, OMA.R_wp_hodge_conjecture_R2.chainIn_zero' ∅,
    OMA.R_wp_hodge_conjecture_R2.isCycle_zero',
    b, hbX, ?_⟩
  rw [sub_zero]
  exact hbd

private lemma finite_support_case {n k : ℕ} {X : Set (HSpace n)} (hXalg : ProjAlg n X)
    (c : Chain (2 * k) (HSpace n)) (hcC : IsCycle c)
    (hfin : ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  classical
  obtain ⟨S, hSX, hcS⟩ := hfin
  have hrep : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y := by
    intro y hy
    obtain ⟨_, _, hAlg⟩ := hXalg
    obtain ⟨w, hw, hpw, _⟩ := (hAlg y).mp (hSX (Finset.mem_coe.mpr hy))
    exact ⟨w, hw, hpw⟩
  have hSalg : ProjAlg n (S : Set (HSpace n)) :=
    OMA.R_wp_hodge_conjecture_R2.projAlg_finset S hrep
  choose! r hr0 hrp using hrep
  obtain ⟨v, hv⟩ := OMA.R_wp_hodge_conjecture_R2.exists_dot_ne_zero (S.image r) (by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact hr0 y hy)
  refine ⟨(S : Set (HSpace n)), hSX, ⟨hSalg, fun _ => v, ?_⟩, c, hcS, hcC,
    0, OMA.R_wp_hodge_conjecture_R2.chainIn_zero' X, by rw [map_zero, sub_self]⟩
  intro z _ hzS
  refine ⟨0, fun h0 => ?_⟩
  have hy : projPt z ∈ S := Finset.mem_coe.mp hzS
  have hw := hv (r (projPt z)) (Finset.mem_image_of_mem r hy)
  exact hw (OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq
    (hr0 _ hy) (hrp _ hy).symm v h0)

private lemma continuousOn_projPt {n : ℕ} :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [continuousOn_pi]
  intro ij
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuous_apply ij.1).continuousOn.mul
      (continuous_star.comp (continuous_apply ij.2)).continuousOn
  · exact continuousOn_finsetSum Finset.univ fun j _ =>
      (continuous_apply j).continuousOn.mul
        (continuous_star.comp (continuous_apply j)).continuousOn
  · intro z hz
    exact OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' hz

private lemma sum_succ_eq_one_sub {r : ℕ} (t : BarySimplex (r + 1)) :
    (∑ i : Fin (r + 1), t.val i.succ) = 1 - t.val 0 := by
  have hsum : t.val 0 + ∑ i : Fin (r + 1), t.val i.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact t.2.2
  linarith

private lemma one_sub_pos_of_ne_one {r : ℕ} (t : BarySimplex (r + 1)) (ht : t.val 0 ≠ 1) :
    0 < 1 - t.val 0 := by
  have hle : t.val 0 ≤ 1 := _root_.stdSimplex.le_one t 0
  have hlt : t.val 0 < 1 := lt_of_le_of_ne hle ht
  linarith

private lemma tail_mem_stdSimplex {r : ℕ} (t : BarySimplex (r + 1)) (ht : t.val 0 ≠ 1) :
    (fun i : Fin (r + 1) => t.val i.succ / (1 - t.val 0)) ∈
      _root_.stdSimplex ℝ (Fin (r + 1)) := by
  have hpos : 0 < 1 - t.val 0 := one_sub_pos_of_ne_one t ht
  refine ⟨fun i => div_nonneg (t.2.1 i.succ) hpos.le, ?_⟩
  rw [← Finset.sum_div, sum_succ_eq_one_sub t, div_self hpos.ne']

private lemma continuous_cone_map {d r : ℕ} (u₀ : HChartSpace d)
    (σ : C(BarySimplex r, HChartSpace d)) (b₀ : BarySimplex r) :
    Continuous (fun t : BarySimplex (r + 1) =>
      t.val 0 • u₀ + (1 - t.val 0) •
        σ (if h1 : t.val 0 = 1 then b₀ else ⟨fun i => t.val i.succ / (1 - t.val 0),
          tail_mem_stdSimplex t h1⟩)) := by
  let tailFn : BarySimplex (r + 1) → BarySimplex r := fun t =>
    if h1 : t.val 0 = 1 then b₀
    else ⟨fun i => t.val i.succ / (1 - t.val 0), tail_mem_stdSimplex t h1⟩
  let F : BarySimplex (r + 1) → HChartSpace d :=
    fun t => t.val 0 • u₀ + (1 - t.val 0) • σ (tailFn t)
  change Continuous F
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀.val 0 = 1
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hFt₀ : F t₀ = u₀ := by
      dsimp only [F]
      rw [ht₀, one_smul, sub_self, zero_smul, add_zero]
    have hdiff : ∀ t : BarySimplex (r + 1),
        F t - u₀ = (1 - t.val 0) • (σ (tailFn t) - u₀) := by
      intro t
      funext j
      simp only [F, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      push_cast
      ring
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (σ.continuous.sub continuous_const).continuousOn
    have hbound : ∀ t : BarySimplex (r + 1), ‖F t - F t₀‖ ≤ (1 - t.val 0) * M := by
      intro t
      have h1_nn : 0 ≤ 1 - t.val 0 := sub_nonneg.mpr (_root_.stdSimplex.le_one t 0)
      rw [hFt₀, hdiff t, norm_smul, Real.norm_of_nonneg h1_nn]
      exact mul_le_mul_of_nonneg_left (hM (tailFn t) (Set.mem_univ _)) h1_nn
    have hcont_ub : Continuous (fun t : BarySimplex (r + 1) => (1 - t.val 0) * M) :=
      (continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)).mul continuous_const
    have htend_ub : Filter.Tendsto (fun t : BarySimplex (r + 1) => (1 - t.val 0) * M)
        (nhds t₀) (nhds 0) := by
      simpa [ht₀] using (hcont_ub.continuousAt (x := t₀)).tendsto
    exact squeeze_zero (fun t => norm_nonneg _) hbound htend_ub
  · have htail_cont : ContinuousAt tailFn t₀ := by
      rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
      let G : BarySimplex (r + 1) → (Fin (r + 1) → ℝ) :=
        fun t i => t.val i.succ / (1 - t.val 0)
      have hG_cont : ContinuousAt G t₀ := by
        rw [continuousAt_pi]
        intro i
        refine ContinuousAt.div ?_ ?_ (sub_ne_zero.mpr (Ne.symm ht₀))
        · exact ((continuous_apply i.succ).comp continuous_subtype_val).continuousAt
        · exact continuousAt_const.sub
            ((continuous_apply 0).comp continuous_subtype_val).continuousAt
      have hW_open : IsOpen {t : BarySimplex (r + 1) | t.val 0 ≠ 1} :=
        isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
      have heq : G =ᶠ[nhds t₀] (Subtype.val ∘ tailFn) := by
        refine Filter.eventuallyEq_of_mem (hW_open.mem_nhds ht₀) fun t ht => ?_
        change G t = (tailFn t).val
        dsimp only [tailFn]
        rw [dif_neg ht]
      exact hG_cont.congr heq
    have hc0 : ContinuousAt (fun t : BarySimplex (r + 1) => t.val 0) t₀ :=
      ((continuous_apply 0).comp continuous_subtype_val).continuousAt
    exact (hc0.smul continuousAt_const).add
      ((continuousAt_const.sub hc0).smul (σ.continuous.continuousAt.comp htail_cont))

private lemma stdSimplex_map_inj_apply {a b : ℕ} {f : Fin a → Fin b}
    (hf : Function.Injective f) (x : _root_.stdSimplex ℝ (Fin a)) (i : Fin a) :
    (_root_.stdSimplex.map f x).val (f i) = x.val i := by
  change (_root_.stdSimplex.map f x) (f i) = x i
  rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have himem : i ∈ Finset.univ.filter (fun z : Fin a => f z = f i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  exact Finset.sum_eq_single i
    (fun j hj hji => absurd (hf (Finset.mem_filter.mp hj).2) hji)
    (fun hi => absurd himem hi)

private lemma stdSimplex_map_miss_apply {a b : ℕ} (f : Fin a → Fin b)
    (x : _root_.stdSimplex ℝ (Fin a)) (y : Fin b) (hy : ∀ i : Fin a, f i ≠ y) :
    (_root_.stdSimplex.map f x).val y = 0 := by
  change (_root_.stdSimplex.map f x) y = 0
  rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.mp hi).2 (hy i)

private lemma map_succAbove_zero_coords {r : ℕ} (x : BarySimplex r) :
    (_root_.stdSimplex.map (0 : Fin (r + 2)).succAbove x).val 0 = 0 ∧
      ∀ j : Fin (r + 1),
        (_root_.stdSimplex.map (0 : Fin (r + 2)).succAbove x).val j.succ = x.val j := by
  constructor
  · exact stdSimplex_map_miss_apply _ x 0 (Fin.succAbove_ne 0)
  · intro j
    have hj : (0 : Fin (r + 2)).succAbove j = j.succ := congrFun Fin.succAbove_zero j
    rw [← hj]
    exact stdSimplex_map_inj_apply Fin.succAbove_right_injective x j

private lemma map_succAbove_succ_coords {q : ℕ} (p : Fin (q + 2)) (x : BarySimplex (q + 1)) :
    (_root_.stdSimplex.map p.succ.succAbove x).val 0 = x.val 0 ∧
      (_root_.stdSimplex.map p.succ.succAbove x).val p.succ = 0 ∧
      ∀ m : Fin (q + 1),
        (_root_.stdSimplex.map p.succ.succAbove x).val (p.succAbove m).succ = x.val m.succ := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : p.succ.succAbove 0 = 0 := Fin.succ_succAbove_zero p
    rw [← h0]
    exact stdSimplex_map_inj_apply Fin.succAbove_right_injective x 0
  · exact stdSimplex_map_miss_apply _ x p.succ (Fin.succAbove_ne p.succ)
  · intro m
    have hm : p.succ.succAbove m.succ = (p.succAbove m).succ := Fin.succ_succAbove_succ p m
    rw [← hm]
    exact stdSimplex_map_inj_apply Fin.succAbove_right_injective x m.succ

private lemma tail_map_succAbove_succ_eq {q : ℕ} (p : Fin (q + 2))
    (x : BarySimplex (q + 1)) (hx : x.val 0 ≠ 1) :
    let t := _root_.stdSimplex.map p.succ.succAbove x
    have ht : t.val 0 ≠ 1 := (map_succAbove_succ_coords p x).1.symm ▸ hx
    (⟨fun j : Fin (q + 2) => t.val j.succ / (1 - t.val 0), tail_mem_stdSimplex t ht⟩ :
        BarySimplex (q + 1)) =
      _root_.stdSimplex.map p.succAbove
        ⟨fun m : Fin (q + 1) => x.val m.succ / (1 - x.val 0), tail_mem_stdSimplex x hx⟩ := by
  intro t ht
  obtain ⟨ht0, htp, htm⟩ := map_succAbove_succ_coords p x
  apply Subtype.ext
  funext j
  by_cases hjp : j = p
  · subst hjp
    change t.val j.succ / (1 - t.val 0) = (_root_.stdSimplex.map j.succAbove _).val j
    rw [htp, zero_div, stdSimplex_map_miss_apply _ _ j (Fin.succAbove_ne j)]
  · let emb : Fin (q + 1) → {z : Fin (q + 2) // z ≠ p} :=
      fun m => ⟨p.succAbove m, Fin.succAbove_ne p m⟩
    have hemb_inj : Function.Injective emb :=
      fun a b hab => Fin.succAbove_right_injective (congrArg Subtype.val hab)
    have hcard_ne : Fintype.card {z : Fin (q + 2) // z ≠ p} = q + 1 := by
      simp [Fintype.card_subtype, Finset.filter_ne']
    have hemb_bij : Function.Bijective emb :=
      (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, by simp [hcard_ne]⟩
    obtain ⟨m, hm⟩ := hemb_bij.2 ⟨j, hjp⟩
    have hmj : p.succAbove m = j := congrArg Subtype.val hm
    subst hmj
    change t.val (p.succAbove m).succ / (1 - t.val 0) =
      (_root_.stdSimplex.map p.succAbove _).val (p.succAbove m)
    rw [htm m, ht0, stdSimplex_map_inj_apply Fin.succAbove_right_injective _ m]

private lemma chainIn_finset_sum {r : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {α : Type*} (S : Finset α) (f : α → Chain r E)
    (hf : ∀ a ∈ S, ChainIn X (f a)) : ChainIn X (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact OMA.R_wp_hodge_conjecture_R2.chainIn_zero' X
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact OMA.R_wp_hodge_conjecture_R2.chainIn_add
      (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma chart_cone_aux {n d q : ℕ} {X V : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {h : HSpace n → HChartSpace d}
    {u₀ : HChartSpace d}
    (hg : HolLiftInto X U g) (hstar : StarConvex ℝ u₀ U)
    (himg : (fun u => projPt (g u)) '' U = X ∩ V)
    (hcont_h : ContinuousOn h (X ∩ V)) (hret : ∀ u ∈ U, h (projPt (g u)) = u)
    (c : Chain (q + 1) (HSpace n)) (hcXV : ChainIn (X ∩ V) c) (hbd0 : boundary q c = 0) :
    ∃ b : Chain (q + 2) (HSpace n), ChainIn X b ∧ boundary (q + 1) b = c := by
  classical
  have h_mem_U : ∀ x ∈ X ∩ V, h x ∈ U := by
    intro x hx
    rw [← himg] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [hret u hu]
    exact hu
  have h_right_inv : ∀ x ∈ X ∩ V, projPt (g (h x)) = x := by
    intro x hx
    rw [← himg] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [hret u hu]
  have h_proj_cont : ContinuousOn (fun u => projPt (g u)) U :=
    continuousOn_projPt.comp (hg.2.1.restrictScalars ℝ).continuousOn
      (fun u hu => (hg.2.2 u hu).1)
  let bPt : ∀ r : ℕ, BarySimplex r :=
    fun r => ⟨Pi.single 0 1, _root_.single_mem_stdSimplex ℝ (0 : Fin (r + 1))⟩
  let liftS : ∀ {r : ℕ} (s : Simplex r (HSpace n)),
      (∀ y, s y ∈ X ∩ V) → C(BarySimplex r, HChartSpace d) :=
    fun {_} s hs => ⟨fun y => h (s y), hcont_h.comp_continuous s.continuous hs⟩
  let coneU : ∀ {r : ℕ}, C(BarySimplex r, HChartSpace d) →
      C(BarySimplex (r + 1), HChartSpace d) :=
    fun {r} σ =>
      ⟨fun t => t.val 0 • u₀ + (1 - t.val 0) •
        σ (if h1 : t.val 0 = 1 then bPt r
           else ⟨fun i => t.val i.succ / (1 - t.val 0), tail_mem_stdSimplex t h1⟩),
       continuous_cone_map u₀ σ (bPt r)⟩
  have hconeU_mem : ∀ {r : ℕ} (σ : C(BarySimplex r, HChartSpace d)),
      (∀ y, σ y ∈ U) → ∀ t, coneU σ t ∈ U := by
    intro r σ hσ t
    exact hstar (hσ _) (t.2.1 0) (sub_nonneg.mpr (_root_.stdSimplex.le_one t 0))
      (add_sub_cancel _ _)
  let coneS : ∀ {r : ℕ} (s : Simplex r (HSpace n)),
      (∀ y, s y ∈ X ∩ V) → Simplex (r + 1) (HSpace n) :=
    fun {_} s hs =>
      ⟨fun t => projPt (g (coneU (liftS s hs) t)),
       h_proj_cont.comp_continuous (coneU (liftS s hs)).continuous
         (hconeU_mem (liftS s hs) (fun y => h_mem_U (s y) (hs y)))⟩
  let P : ∀ r : ℕ, Chain r (HSpace n) →ₗ[ℚ] Chain (r + 1) (HSpace n) :=
    fun r => Finsupp.linearCombination ℚ (fun s : Simplex r (HSpace n) =>
      if hs : ∀ y : BarySimplex r, s y ∈ X ∩ V then
        Finsupp.single (coneS s hs) (1 : ℚ)
      else 0)
  have hface0 : ∀ (s : Simplex (q + 1) (HSpace n)) (hs : ∀ y, s y ∈ X ∩ V),
      simplexFace (coneS s hs) 0 = s := by
    intro s hs
    apply ContinuousMap.ext
    intro x
    let t := _root_.stdSimplex.map (0 : Fin (q + 3)).succAbove x
    obtain ⟨ht0, htsucc⟩ := map_succAbove_zero_coords x
    have ht_ne1 : t.val 0 ≠ 1 := by
      change (_root_.stdSimplex.map (0 : Fin (q + 3)).succAbove x).val 0 ≠ 1
      rw [ht0]
      norm_num
    have htail_eq : (⟨fun j => t.val j.succ / (1 - t.val 0),
        tail_mem_stdSimplex t ht_ne1⟩ : BarySimplex (q + 1)) = x := by
      apply Subtype.ext
      funext j
      change (_root_.stdSimplex.map (0 : Fin (q + 3)).succAbove x).val j.succ /
        (1 - (_root_.stdSimplex.map (0 : Fin (q + 3)).succAbove x).val 0) = x.val j
      rw [htsucc j, ht0, sub_zero, div_one]
    change projPt (g (t.val 0 • u₀ + (1 - t.val 0) •
      h (s (if h1 : t.val 0 = 1 then bPt (q + 1)
            else ⟨fun j => t.val j.succ / (1 - t.val 0), tail_mem_stdSimplex t h1⟩)))) = s x
    rw [dif_neg ht_ne1, htail_eq]
    have ht0' : t.val 0 = 0 := ht0
    rw [ht0', zero_smul, sub_zero, one_smul, zero_add]
    exact h_right_inv (s x) (hs x)
  have hface_succ : ∀ (s : Simplex (q + 1) (HSpace n)) (hs : ∀ y, s y ∈ X ∩ V)
      (p : Fin (q + 2)),
      simplexFace (coneS s hs) p.succ =
        coneS (simplexFace s p) (fun z => hs (_root_.stdSimplex.map p.succAbove z)) := by
    intro s hs p
    apply ContinuousMap.ext
    intro x
    let t := _root_.stdSimplex.map p.succ.succAbove x
    have ht0 : t.val 0 = x.val 0 := (map_succAbove_succ_coords p x).1
    change projPt (g (t.val 0 • u₀ + (1 - t.val 0) •
      h (s (if h1 : t.val 0 = 1 then bPt (q + 1)
            else ⟨fun j => t.val j.succ / (1 - t.val 0), tail_mem_stdSimplex t h1⟩)))) =
      projPt (g (x.val 0 • u₀ + (1 - x.val 0) •
        h (simplexFace s p (if h1 : x.val 0 = 1 then bPt q
            else ⟨fun m => x.val m.succ / (1 - x.val 0), tail_mem_stdSimplex x h1⟩))))
    by_cases hx1 : x.val 0 = 1
    · have ht1 : t.val 0 = 1 := ht0.trans hx1
      rw [dif_pos ht1, dif_pos hx1, ht1, hx1, sub_self, zero_smul, zero_smul]
    · have ht1 : t.val 0 ≠ 1 := ht0 ▸ hx1
      rw [dif_neg ht1, dif_neg hx1, tail_map_succAbove_succ_eq p x hx1, ht0]
      rfl
  have hbd_single : ∀ (s : Simplex (q + 1) (HSpace n)) (hs : ∀ y, s y ∈ X ∩ V),
      boundary (q + 1) (P (q + 1) (Finsupp.single s 1)) =
        Finsupp.single s 1 - P q (boundary q (Finsupp.single s 1)) := by
    intro s hs
    have hPs : P (q + 1) (Finsupp.single s 1) = Finsupp.single (coneS s hs) 1 := by
      dsimp only [P]
      rw [Finsupp.linearCombination_single, one_smul, dif_pos hs]
    rw [hPs]
    unfold boundary
    rw [Finsupp.linearCombination_single, one_smul,
      Finsupp.linearCombination_single, one_smul, map_sum,
      Fin.sum_univ_succ, hface0 s hs, Fin.val_zero, pow_zero]
    have hsum_eq :
        (∑ p : Fin (q + 2),
          Finsupp.single (simplexFace (coneS s hs) p.succ) ((-1 : ℚ) ^ (p.succ).val)) =
        - ∑ p : Fin (q + 2),
          P q (Finsupp.single (simplexFace s p) ((-1 : ℚ) ^ p.val)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hs_p : ∀ z : BarySimplex q, simplexFace s p z ∈ X ∩ V :=
        fun z => hs (_root_.stdSimplex.map p.succAbove z)
      have hPq : P q (Finsupp.single (simplexFace s p) ((-1 : ℚ) ^ p.val)) =
          Finsupp.single (coneS (simplexFace s p) hs_p) ((-1 : ℚ) ^ p.val) := by
        dsimp only [P]
        rw [Finsupp.linearCombination_single, dif_pos hs_p, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      rw [hPq, hface_succ s hs p, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]
    rw [hsum_eq, ← sub_eq_add_neg]
  have hc_decomp : (∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ)) = c := by
    conv_rhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨P (q + 1) c, ?_, ?_⟩
  · rw [← hc_decomp, map_sum]
    refine chainIn_finset_sum c.support _ fun s hs_mem => ?_
    have hs : ∀ y, s y ∈ X ∩ V := hcXV s (Finsupp.mem_support_iff.mp hs_mem)
    rw [map_smul]
    have hPs : P (q + 1) (Finsupp.single s 1) = Finsupp.single (coneS s hs) 1 := by
      dsimp only [P]
      rw [Finsupp.linearCombination_single, one_smul, dif_pos hs]
    rw [hPs, Finsupp.smul_single, smul_eq_mul, mul_one]
    intro s' hs'_ne t
    by_cases heq : coneS s hs = s'
    · subst heq
      exact (hg.2.2 _ (hconeU_mem (liftS s hs) (fun y => h_mem_U (s y) (hs y)) t)).2
    · rw [Finsupp.single_apply, if_neg heq] at hs'_ne
      exact absurd rfl hs'_ne
  · conv_lhs => rw [← hc_decomp]
    rw [map_sum, map_sum]
    have hcongr : ∀ s ∈ c.support,
        boundary (q + 1) (P (q + 1) (c s • Finsupp.single s 1)) =
          c s • Finsupp.single s 1 - P q (boundary q (c s • Finsupp.single s 1)) := by
      intro s hs_mem
      have hs : ∀ y, s y ∈ X ∩ V := hcXV s (Finsupp.mem_support_iff.mp hs_mem)
      rw [map_smul, map_smul, hbd_single s hs, smul_sub, map_smul, map_smul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, hc_decomp,
      ← map_sum, ← map_sum, hc_decomp, hbd0, map_zero, sub_zero]

private lemma chart_cone_poincare {n d k : ℕ} (hk1 : 1 ≤ k) {X : Set (HSpace n)}
    (c : Chain (2 * k) (HSpace n)) (hcC : IsCycle c)
    (hchart : ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) :
    ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
  obtain ⟨U, V, g, h, u₀, hg, _hu₀, hstar, himg, hcont_h, hret, hcXV⟩ := hchart
  exact chart_cone_aux (q := 2 * k₀ + 1) hg hstar himg hcont_h hret c hcXV hcC

/-- Lefschetz `(1, 1)` divisor case (`k + 1 = d`, `1 ≤ k`) for global non-null-homologous Hodge cycles not supported on a finite vertex set or single star-shaped holomorphic chart. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 1 = d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- Lefschetz `(1, 1)` higher-codimension support case (`k + 2 ≤ d`, `1 ≤ k`) for global non-null-homologous Hodge cycles not supported on a finite vertex set or single star-shaped holomorphic chart. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2.H1 := by
  intro h1 h2 n d X hX k hkd c hcX hcS hcC hper hsupp
  by_cases hk0 : k = 0
  · subst hk0
    exact OMA.R_wp_hodge_conjecture_R2.zero_case n d X hX c hcX hcS
  · have hk1 : 1 ≤ k := by omega
    by_cases hfin : ∃ S : Finset (HSpace n),
        (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c
    · exact finite_support_case hX.1 c hcC hfin
    · by_cases hnull : ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c
      · exact null_homologous_case c hnull
      · by_cases hchart : ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
            (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
            (u₀ : HChartSpace d),
            HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
            (fun u => projPt (g u)) '' U = X ∩ V ∧
            ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
            ChainIn (X ∩ V) c
        · exact null_homologous_case c (chart_cone_poincare hk1 c hcC hchart)
        · by_cases hk_div : k + 1 = d
          · exact h1 n d X hX k hk1 hk_div c hcX hcS hcC hper hfin hnull hchart hsupp
          · exact h2 n d X hX k hk1 (by omega) c hcX hcS hcC hper hfin hnull hchart hsupp

end OMA.R_wp_hodge_conjecture_R2_H1_R1
end


section
/-!
# Bounded transcendence degree as a pointwise support test

-- Credit: @William7743
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/172648

H1 remains the open Hodge-theoretic input. It asks for a nonzero evaluation,
with every point of a testing cycle of bounded transcendence degree over
one countable subfield. No algebraic set, homology between input and test
cycles, or finite cover of the trace of a test simplex is supplied.

H2 is an elementary Hausdorff dimension bound (stratify polynomial roots
by nonzero partial derivatives). H3 is a two-open Mayer-Vietoris statement.
A sufficiently small neighborhood of countably many thin compacta allows
overlap cycles to bound in a larger overlap. H4 is an ordinary neighborhood
property of compact projective pairs. No Hodge hypotheses occur in H2-H4.

The proof chooses algebraically independent rows, constructs countably
many projective loci, and proves a strict drop in independence on their
pairwise intersections. Passing from countably many closed pieces to a
single nonzero test on one piece requires a minimal compact carrier and
a separation argument using Sierpinski's continuum theorem, proved below.
The Hodge input is still required.

For the classical parent step see Voisin, The Hodge conjecture,
Lemma 6 (weights and resolution), and Hodge structures and the topology
of algebraic varieties, Theorem 2.19 (Lefschetz on (1,1)-classes).
-/

noncomputable section
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set
open scoped ENNReal BigOperators
namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1

/-- Tests over one field per input. The test cycle may vary with the
functional. The bound is imposed on projective points separately. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ F : Subfield ℂ, Countable F ∧
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) → L c ≠ 0 →
      ∃ a : Chain (2*k) (HSpace n), ChainIn X a ∧ IsCycle a ∧ L a ≠ 0 ∧
        ∀ s, a s ≠ 0 → ∀ x, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = s x ∧
          ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
            ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)

/-- A metric estimate on the projective points of bounded transcendence
degree. The field is countable and fixed before the set is formed. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (F : Subfield ℂ), Countable F →
    dimH {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}
      ≤ ((2*k : ℕ) : ℝ≥0∞)

/-- Local gluing for a pair of opens when the smaller overlap can be
placed in a controlled neighborhood of thin compacta. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (m : ℕ) (U V D : Set (HSpace n)), IsOpen U → IsOpen V → IsCompact D →
      D ⊆ X ∩ (U ∩ V) →
    ∀ (J : Type) [Countable J] (S : J → Set (HSpace n)),
      (∀ i, IsCompact (S i)) → (∀ i, S i ⊆ D) →
      (∀ i, dimH (S i) < ((m+1 : ℕ) : ℝ≥0∞)) →
    ∃ O, IsOpen O ∧ (∀ i, S i ⊆ O) ∧
      ∀ L : Chain (m+2) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (m+2) b) = 0) →
      let sees (W : Set (HSpace n)) := ∃ a, ChainIn (X ∩ W) a ∧ IsCycle a ∧ L a ≠ 0
      ¬ sees U → ¬ sees V →
      ∀ A B, IsOpen A → IsOpen B → A ⊆ U → B ⊆ V → A ∩ B ⊆ O → ¬ sees (A ∪ B)

/-- Comparison for a single projective pair, including singular T. -/
def H4 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    IsClosed T ∧ ∃ V, IsOpen V ∧ T ⊆ V ∧
      ∀ (j : ℕ) (a : Chain j (HSpace n)), ChainIn (X ∩ V) a → IsCycle a →
        ∃ u, ChainIn T u ∧ IsCycle u ∧
          ∃ b, ChainIn X b ∧ boundary j b = a-u

section Arithmetic
open MvPolynomial Cardinal
variable {I J F : Type} [Field F] [Algebra F ℂ] {n k : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]

section
variable {R : Type} [CommRing R] [Algebra F R]

/-- A polynomial that survives generically but vanishes after
specialization adds one independent function to any independent family
on the special locus. -/
lemma extra (φ ψ : R →ₐ[F] ℂ)
    (le : ∀ p, φ p = 0 → ψ p = 0) (p : R) (hn : φ p ≠ 0) (hz : ψ p = 0)
    (u : J → R) (hi : AlgebraicIndependent F (ψ ∘ u)) :
    AlgebraicIndependent F (φ ∘ (fun o : Option J => o.elim p u)) := by
  let S := Algebra.adjoin F (Set.range (φ ∘ u))
  have inc : S ≤ φ.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  have eq (f : R →ₐ[F] ℂ) (q : MvPolynomial J F) :
      f (aeval u q) = aeval (f ∘ u) q := by
    rw [← AlgHom.comp_apply,comp_aeval]
    rfl
  have orig : AlgebraicIndependent F (φ ∘ u) := by
    rw [algebraicIndependent_iff]
    intro q h
    rw [← eq] at h
    exact hi.eq_zero_of_aeval_eq_zero q ((eq ψ q).symm.trans (le _ h))
  have tr : Transcendental S (φ p) := by
    intro ha
    obtain ⟨t,ht,r,nr,e⟩ := ha.exists_nonzero_eq_adjoin_mul
      (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    have trange : t ∈ φ.range := by
      refine Algebra.adjoin_induction (p := fun v _ => v ∈ φ.range) ?_
        (fun a => inc a.property) (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun _ _ _ _ ha hb => mul_mem ha hb) ht
      rintro x hx
      rw [mem_singleton_iff.mp hx]
      exact ⟨p,rfl⟩
    obtain ⟨a,ea⟩ := trange
    change φ a = t at ea
    change φ p * t = r.val at e
    have rq := (Algebra.adjoin_range_eq_range_aeval F (φ ∘ u)).le r.property
    obtain ⟨q,eqr⟩ := rq
    change aeval (φ ∘ u) q = r.val at eqr
    have zero : φ (aeval u q - p*a) = 0 := by
      rw [map_sub,map_mul,ea,eq,eqr,e]
      exact sub_self _
    have red := le _ zero
    rw [map_sub,map_mul,hz,zero_mul,sub_zero,eq] at red
    have hq := hi.eq_zero_of_aeval_eq_zero q red
    apply nr
    apply Subtype.ext
    rw [← eqr,hq,map_zero]
    rfl
  have h := (orig.option_iff_transcendental _).mpr tr
  convert h using 1
  funext o
  cases o <;> rfl

end

theorem degree_drop {z w : I → ℂ} (h : (∀ v : Fin ((k+1)+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v)))
    (le : ∀ p : MvPolynomial I F, aeval z p = 0 → aeval w p = 0)
    (p : MvPolynomial I F) (hp : aeval z p ≠ 0) (hw : aeval w p = 0) :
    (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval w) ∘ v)) := by
  intro v hv
  let e := (Fintype.equivFinOfCardEq (α := Option (Fin (k+1))) (n := k+1+1) (by simp)).symm
  have hi := extra (aeval z) (aeval w) le p hp hw v hv
  exact h ((fun o : Option (Fin (k+1)) => o.elim p v) ∘ e) (hi.comp e e.injective)

lemma homogeneous_chart (p : MvPolynomial I F) (b : J) (e : I → J) :
    ∃ N : ℕ, ∃ q : MvPolynomial J F, q.IsHomogeneous N ∧
      ∀ z : J → ℂ, z b ≠ 0 → aeval z q = z b ^ N * aeval ((fun i => z i / z b) ∘ e) p := by
  have hx (n : ℕ) : (X b ^ n : MvPolynomial J F).IsHomogeneous n := by
    simpa only [one_mul] using (isHomogeneous_X F b).pow n
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hm,ep⟩ := hp
    obtain ⟨n,Q,hn,eq⟩ := hq
    refine ⟨m+n,_,(hm.mul (hx n)).add ((hx m).mul hn),?_⟩
    intro z hz
    simp only [map_add,map_mul,map_pow,aeval_X,ep z hz,eq z hz,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hm,ep⟩ := hp
    refine ⟨m+1,_,hm.mul (isHomogeneous_X F (e i)),?_⟩
    intro z hz
    simp only [map_mul,aeval_X,ep z hz,pow_succ,Function.comp_apply]
    field_simp

lemma eval_field (z : I → ℂ) (p : MvPolynomial I F) :
    eval z (MvPolynomial.map (algebraMap F ℂ) p) = aeval z p := by
  rw [← aeval_eq_eval,aeval_map_algebraMap]

lemma homogeneous_scaled {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (z : I → ℂ) : aeval (c • z) p = c ^ d * aeval z p := by
  rw [← eval_field,← eval_field,eval_smul (hp.map _)]

lemma in_chart_iff {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d)
    {z : I → ℂ} {b : I} (hz : z b ≠ 0) :
    aeval ((fun i => z i / z b)) p = 0 ↔ aeval z p = 0 := by
  have e : (fun i => z i / z b) = (z b)⁻¹ • z := by ext1 i; simp [div_eq_mul_inv,mul_comm]
  rw [e,homogeneous_scaled hp,mul_eq_zero,or_iff_right (pow_ne_zero d (inv_ne_zero hz))]

lemma specialize {z w : I → ℂ} (le : {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} ⊆ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval w p = 0})
    {b : I} (hw : w b ≠ 0) :
    z b ≠ 0 ∧ ∀ p : MvPolynomial I F,
      aeval ((fun i => z i / z b)) p = 0 → aeval ((fun i => w i / w b)) p = 0 := by
  have hz : z b ≠ 0 := by
    intro e
    have m : X b ∈ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} := ⟨⟨1,isHomogeneous_X F b⟩,(aeval_X _ b).trans e⟩
    exact hw ((aeval_X w b).symm.trans (le m).2)
  refine ⟨hz,?_⟩
  intro p hp
  obtain ⟨N,q,hq,eq⟩ := homogeneous_chart p b id
  have e : q ∈ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} := ⟨⟨N,hq⟩,by rw [eq z hz,Function.comp_id,hp,mul_zero]⟩
  have h := (le e).2
  rw [eq w hw,Function.comp_id] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero N hw)

theorem strict_drop {z w : I → ℂ} (hz : (∀ b, z b ≠ 0 → (∀ v : Fin ((k+1)+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v))))
    (lt : {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} ⊂ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval w p = 0}) : (∀ b, w b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => w i / w b)) ∘ v))) := by
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp lt.2
  obtain ⟨⟨d,hd⟩,van⟩ := hp
  intro b hb
  obtain ⟨zb,le⟩ := specialize lt.1 hb
  exact degree_drop (hz b zb) le p
    (fun h => np ⟨⟨d,hd⟩,(in_chart_iff hd zb).mp h⟩) ((in_chart_iff hd hb).mpr van)

lemma polynomial_countable (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

lemma ideals_countable (R : Type) [CommRing R] [Countable R] [IsNoetherianRing R] :
    Countable (Ideal R) := by
  have surj : Function.Surjective (fun s : Finset R => Ideal.span (s : Set R)) := by
    intro A
    obtain ⟨s,hs⟩ := IsNoetherian.noetherian A
    exact ⟨s,hs⟩
  exact surj.countable

lemma kinds_countable (I F : Type) [Finite I] [Field F] [Countable F] [Algebra F ℂ] :
    (Set.range (fun z : I → ℂ => {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0})).Countable := by
  let _ : Countable (MvPolynomial I F) := polynomial_countable _ _
  let _ : Countable (Ideal (MvPolynomial I F)) := ideals_countable _
  let parts (P : Ideal (MvPolynomial I F)) := {p : MvPolynomial I F |
    (∃ d, p.IsHomogeneous d) ∧ p ∈ P}
  apply (Set.countable_range parts).mono
  rintro _ ⟨z,rfl⟩
  exact ⟨RingHom.ker (aeval z : MvPolynomial I F →ₐ[F] ℂ),rfl⟩

theorem level_of_le {z w : I → ℂ} (hz : (∀ b, z b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v))))
    (le : {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} ⊆ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval w p = 0}) : (∀ b, w b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => w i / w b)) ∘ v))) := by
  intro b hb u hi
  obtain ⟨zb,rel⟩ := specialize le hb
  apply hz b zb u
  rw [algebraicIndependent_iff]
  intro q h
  apply hi.eq_zero_of_aeval_eq_zero
  have ee (v : I → ℂ) : aeval (aeval v ∘ u) q = aeval v (aeval u q) := by
    rw [← AlgHom.comp_apply,comp_aeval]
    rfl
  rw [ee] at h ⊢
  exact rel _ h

theorem shared (F : Type) [Field F] [Countable F] [Algebra F ℂ] (I : Type)
    [Fintype I] : ∃ a : I → ℂ, AlgebraicIndependent F a := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F ℂ
  have inf : Infinite ↥s := by
    by_contra! h
    let _ : Finite ↥s := h
    let _ := polynomial_countable ↥s F
    let S := Algebra.adjoin F (Set.range (Subtype.val : ↥s → ℂ))
    have count : Countable ↥S := by
      unfold S
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact (aeval (R := F) (Subtype.val : ↥s → ℂ)).rangeRestrict_surjective.countable
    let _ : Algebra.IsAlgebraic S ℂ := hs.isAlgebraic
    exact not_countable_complex ((Algebraic.countable S ℂ).mono
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))
  let e := ((Fintype.equivFin I).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩).trans
    (Infinite.natEmbedding ↥s)
  exact ⟨_,hs.1.comp e e.injective⟩

lemma degree_rank {z : I → ℂ} (h : (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v))) :
    Algebra.trdeg F (aeval z : MvPolynomial I F →ₐ[F] ℂ).range ≤ (k : Cardinal) := by
  let f := (aeval z : MvPolynomial I F →ₐ[F] ℂ)
  have bound (D : Finset f.range) (hi : AlgebraicIndependent F (fun i : D => i.val)) :
      D.card ≤ k := by
    by_contra! lt
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (k+1)) (β := ↥D)
      (by simpa only [Fintype.card_fin,Fintype.card_coe] using Nat.succ_le_of_lt lt)
    choose u hu using fun i => f.rangeRestrict_surjective (e i).val
    have indep : AlgebraicIndependent F (f.rangeRestrict ∘ u) := by
      rw [show f.rangeRestrict ∘ u = (fun i : D => i.val) ∘ e from funext hu]
      exact hi.comp e e.injective
    apply h u
    exact indep.map (f := f.range.val) (Subtype.val_injective.injOn)
  rw [Algebra.trdeg]
  exact ciSup_le' (fun s =>
    algebraicIndependent_bounded_of_finset_algebraicIndependent_bounded bound s.val s.property)

lemma more_rank {z : I → ℂ} (h : (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v))) (extra : J → ℂ) :
    let A := (aeval z : MvPolynomial I F →ₐ[F] ℂ).range
    let B := (aeval extra : MvPolynomial J A →ₐ[A] ℂ).range
    Algebra.trdeg F B ≤ (k : Cardinal) + #J := by
  intro A B
  let _ : FaithfulSMul ↥A ↥B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (fun x y e => Subtype.ext (congrArg (Subtype.val : B → ℂ) e))
  rw [← trdeg_add_eq F A]
  refine add_le_add (degree_rank h) ?_
  simpa only [MvPolynomial.trdeg_of_isDomain, lift_id] using trdeg_le_of_surjective
    (aeval extra : MvPolynomial J A →ₐ[A] ℂ).rangeRestrict
    (aeval extra : MvPolynomial J A →ₐ[A] ℂ).rangeRestrict_surjective

lemma contradiction {I J H : Type} [Fintype I] [Fintype J]
    {z : H → ℂ} (h : (∀ v : Fin (k+1) → MvPolynomial H F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v))) (extra : J → ℂ) (a : I → ℂ)
    (ha : AlgebraicIndependent F a)
    (size : Fintype.card J + k < Fintype.card I) :
    let A := (aeval z : MvPolynomial H F →ₐ[F] ℂ).range
    let B := (aeval extra : MvPolynomial J A →ₐ[A] ℂ).range
    (∀ i, a i ∈ B) → False := by
  intro A B all
  let v : I → B := fun i => ⟨a i,all i⟩
  have hi : AlgebraicIndependent F v :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) ha
  have bound := hi.cardinalMk_le_trdeg.trans (more_rank h extra)
  rw [Cardinal.mk_fintype,Cardinal.mk_fintype,add_comm] at bound
  exact size.not_ge (by exact_mod_cast bound)

theorem avoids {A : Fin (k+1) × Fin (n+1) → ℂ} (ha : AlgebraicIndependent F A)
    (z : Fin (n+1) → ℂ) (nz : z ≠ 0) (low : (∀ b, z b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)))) :
    ∃ i, (∑ j, A (i,j) * z j) ≠ 0 := by
  by_contra! bad
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nz
  have ne : z b ≠ 0 := hb
  let w : Fin (n+1) → ℂ := fun i => z i / z b
  have one : w b = 1 := div_self ne
  have van (i) : (∑ j, A (i,j) * w j) = 0 := by
    simp only [w,← mul_div_assoc,← Finset.sum_div,bad,zero_div]
  let J := Fin (k+1) × {j : Fin (n+1) // j ≠ b}
  let extra (r : J) := A (r.1,r.2.val)
  have size : Fintype.card J + k < Fintype.card (Fin (k+1) × Fin (n+1)) := by
    have c : Fintype.card {j : Fin (n+1) // j ≠ b} = n := by
      rw [Fintype.card_subtype_compl (fun j => j = b),Fintype.card_subtype_eq,Fintype.card_fin]
      omega
    simp only [J,Fintype.card_prod,Fintype.card_fin,c,Nat.mul_add,Nat.mul_one]
    omega
  apply contradiction (low b ne) extra A ha size
  let S := (aeval w : MvPolynomial (Fin (n+1)) F →ₐ[F] ℂ).range
  let B := (aeval extra : MvPolynomial J S →ₐ[S] ℂ).range
  have col (j : Fin (n+1)) : w j ∈ B := by
    exact B.algebraMap_mem (⟨w j,X j,aeval_X (R := F) w j⟩ : S)
  have other (i) (j) (hj : j ≠ b) : A (i,j) ∈ B :=
    ⟨X (i,⟨j,hj⟩),aeval_X (R := S) extra (i,⟨j,hj⟩)⟩
  rintro ⟨i,j⟩
  by_cases h : j = b
  · subst j
    have eq := (Finset.sum_erase_add Finset.univ (fun r => A (i,r) * w r)
      (Finset.mem_univ b)).trans (van i)
    rw [one,mul_one,add_comm] at eq
    rw [eq_neg_of_add_eq_zero_left eq]
    apply B.neg_mem
    apply B.sum_mem
    intro r hr
    exact B.mul_mem (other i r (Finset.mem_erase.mp hr).1) (col r)
  exact other i j h

theorem simultaneous (F : Type) [Field F] [Countable F] [Algebra F ℂ] (n k : ℕ) :
    ∃ A : Fin (k+1) × Fin (n+1) → ℂ,
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → (∀ b, z b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v))) →
      ∃ i, (∑ j, A (i,j) * z j) ≠ 0 := by
  obtain ⟨A,hA⟩ := shared F (Fin (k+1) × Fin (n+1))
  exact ⟨A,avoids hA⟩

end Arithmetic

section CompactCuts
open Topology Filter

variable {E : Type} [TopologicalSpace E] [T2Space E] {K A B : Set E}

/-- If no continuum meets both closed sets, the compact space splits
    into two compact pieces separating them. -/
lemma compact_split (hk : IsCompact K) (ha : IsClosed A) (hb : IsClosed B)
    (no : ∀ C : Set E, C ⊆ K → IsCompact C → IsPreconnected C →
      (C ∩ A).Nonempty → (C ∩ B).Nonempty → False) :
    ∃ P Q : Set E, IsCompact P ∧ IsCompact Q ∧ P ∪ Q = K ∧ Disjoint P Q ∧
      Disjoint P B ∧ Disjoint Q A := by
  classical
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let π : ↥K → ConnectedComponents ↥K := ConnectedComponents.mk
  let v : ↥K → E := Subtype.val
  have cp : Continuous π := ConnectedComponents.continuous_coe
  have cv : Continuous v := continuous_subtype_val
  have ah := ((ha.preimage cv).isCompact.image cp).isClosed
  have bh := ((hb.preimage cv).isCompact.image cp).isClosed
  have sub : π '' (v ⁻¹' A) ⊆ (π '' (v ⁻¹' B))ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    apply no (v '' connectedComponent x)
    · rintro _ ⟨p,_,rfl⟩
      exact p.property
    · exact isClosed_connectedComponent.isCompact.image cv
    · exact isPreconnected_connectedComponent.image _ cv.continuousOn
    · exact ⟨v x,⟨x,mem_connectedComponent,rfl⟩,hx⟩
    exact ⟨v y,⟨y,ConnectedComponents.coe_eq_coe'.mp eq,rfl⟩,hy⟩
  obtain ⟨U,hU,h1,h2⟩ := exists_clopen_of_closed_subset_open ah bh.isOpen_compl sub
  have cl := hU.preimage cp
  refine ⟨v '' (π ⁻¹' U),v '' (π ⁻¹' U)ᶜ,cl.isClosed.isCompact.image cv,
    cl.compl.isClosed.isCompact.image cv,?_,?_,?_,?_⟩
  · rw [← Set.image_union,union_compl_self,image_univ]
    exact Subtype.range_val
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have h : y = x := Subtype.ext eq
    exact hy (h.symm ▸ hx)
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact h2 hx ⟨x,h,rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact hx (h1 ⟨x,h,rfl⟩)

variable [NormalSpace E]

/-- A closed set containing x and another closed set disjoint from
    it in the same continuum admit a smaller continuum meeting the
    first, escaping it, and missing the second. -/
lemma bump (hk : IsCompact K) (conn : IsPreconnected K)
    (ha : IsClosed A) (hb : IsClosed B) (dis : Disjoint A B)
    (hitA : (K ∩ A).Nonempty) (hitB : (K ∩ B).Nonempty) :
    ∃ C : Set E, C ⊆ K ∧ IsCompact C ∧ IsPreconnected C ∧
      (C ∩ A).Nonempty ∧ ¬ C ⊆ A ∧ Disjoint C B := by
  obtain ⟨U,V,hu,hv,au,bv,uv⟩ := normal_separation ha hb dis
  by_contra h
  have no (C : Set E) (sub : C ⊆ K \ V) (comp : IsCompact C)
      (conn : IsPreconnected C) (ca : (C ∩ A).Nonempty) (co : (C ∩ Uᶜ).Nonempty) :
      False := by
    obtain ⟨z,hz,nz⟩ := co
    exact h ⟨C,fun _ hx => (sub hx).1,comp,conn,ca,fun e => nz (au (e hz)),
      Set.disjoint_left.mpr fun _ hx y => (sub hx).2 (bv y)⟩
  obtain ⟨P,Q,hp,hq,eq,pq,po,qa⟩ := compact_split (hk.diff hv) ha hu.isClosed_compl no
  have pu : P ⊆ U := fun _ hx =>
    not_not.mp (fun hn => Set.disjoint_left.mp po hx hn)
  have cov : K ⊆ P ∪ (Q ∪ Uᶜ) := by
    intro x hx
    by_cases hxu : x ∈ U
    · have e : x ∈ K \ V := ⟨hx,Set.disjoint_left.mp uv hxu⟩
      rw [← eq] at e
      exact e.imp_right Or.inl
    exact .inr (.inr hxu)
  have sp := (isPreconnected_iff_subset_of_fully_disjoint_closed hk.isClosed).mp conn
    P (Q ∪ Uᶜ) hp.isClosed (hq.isClosed.union hu.isClosed_compl) cov
    (disjoint_union_right.mpr ⟨pq,po⟩)
  rcases sp with hp'|hq'
  · obtain ⟨x,hx,b⟩ := hitB
    exact Set.disjoint_left.mp uv (pu (hp' hx)) (bv b)
  obtain ⟨x,hx,a⟩ := hitA
  exact (hq' hx).elim (fun q => Set.disjoint_left.mp qa q a) (fun u => u (au a))


/-- Sierpiński's countable closed partition theorem, in the compact case.
    The index sets can be empty. -/
theorem one_piece (hk : IsCompact K) (conn : IsPreconnected K)
    (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i)) (cov : ∀ x ∈ K, ∃ i, x ∈ F i)
    (dis : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    ∃ i, K ⊆ F i := by
  classical
  by_contra hn
  let H := {C : Set E // C ⊆ K ∧ IsCompact C ∧ IsPreconnected C ∧ ∀ i, ¬ C ⊆ F i}
  have initial : H := ⟨K,Subset.rfl,hk,conn,fun i sub => hn ⟨i,sub⟩⟩
  have step (n : ℕ) (C : H) : ∃ D : H, D.val ⊆ C.val ∧ Disjoint D.val (F n) := by
    by_cases meet : (C.val ∩ F n).Nonempty
    · obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (C.property.2.2.2 n)
      obtain ⟨i,hi⟩ := cov x (C.property.1 hx)
      have ne : i ≠ n := fun h => nx (h ▸ hi)
      obtain ⟨D,sub,dcomp,dconn,hit,esc,avoid⟩ := bump C.property.2.1 C.property.2.2.1
        (cl i) (cl n) (dis i n ne) ⟨x,hx,hi⟩ meet
      have bad (l : ℕ) (e : D ⊆ F l) : False := by
        by_cases eq : i = l
        · exact esc (eq.symm ▸ e)
        obtain ⟨y,hy,iy⟩ := hit
        exact Set.disjoint_left.mp (dis i l eq) iy (e hy)
      exact ⟨⟨D,sub.trans C.property.1,dcomp,dconn,bad⟩,sub,avoid⟩
    exact ⟨C,Subset.rfl,not_not.mp (mt not_disjoint_iff_nonempty_inter.mp meet)⟩
  choose next hstep using step
  let c : ℕ → H := Nat.rec initial next
  have hsub (i : ℕ) : (c (i+1)).val ⊆ (c i).val := (hstep i (c i)).1
  have ne (i : ℕ) : (c i).val.Nonempty := by
    obtain ⟨x,hx,_⟩ := Set.not_subset.mp ((c i).property.2.2.2 0)
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (c i).val) hsub ne (c 0).property.2.1 (fun i => (c i).property.2.1.isClosed)
  obtain ⟨n,hnx⟩ := cov x ((c 0).property.1 (mem_iInter.mp hx 0))
  exact Set.disjoint_left.mp (hstep n (c n)).2 (mem_iInter.mp hx (n+1)) hnx


lemma compact_cut (hk : IsCompact K) (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i))
    (cov : ∀ x ∈ K, ∃ i, x ∈ F i) (none : ∀ i, ¬ K ⊆ F i) :
    ∃ (i : ℕ) (U V : Set E), IsOpen U ∧ IsOpen V ∧ (K ∩ U).Nonempty ∧
      (K ∩ V).Nonempty ∧ K ∩ closure U ⊆ F i ∧ Disjoint (closure V) (F i) := by
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  obtain ⟨x,hx,_⟩ := Set.not_subset.mp (none 0)
  let _ : Nonempty ↥K := ⟨⟨x,hx⟩⟩
  let Y (i : ℕ) := (Subtype.val : ↥K → E) ⁻¹' F i
  have union : ⋃ i, Y i = univ := Set.eq_univ_of_forall fun p =>
    mem_iUnion.mpr (cov p.val p.property)
  obtain ⟨i,a,ha⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i => (cl i).preimage continuous_subtype_val) union
  obtain ⟨W,hW,e⟩ := isOpen_induced_iff.mp (isOpen_interior (s := Y i))
  have aw : a.val ∈ W := show a ∈ Subtype.val ⁻¹' W from e.symm ▸ ha
  obtain ⟨U,hu,au,uw⟩ := (isCompact_singleton (x := a.val)).exists_isOpen_closure_subset
    (hW.mem_nhdsSet.mpr (singleton_subset_iff.mpr aw))
  obtain ⟨b,hb,nb⟩ := Set.not_subset.mp (none i)
  obtain ⟨V,hv,bv,vf⟩ := (isCompact_singleton (x := b)).exists_isOpen_closure_subset
    ((cl i).isOpen_compl.mem_nhdsSet.mpr (singleton_subset_iff.mpr nb))
  refine ⟨i,U,V,hu,hv,⟨a.val,a.property,au (mem_singleton _)⟩,⟨b,hb,bv (mem_singleton _)⟩,
    ?_,Set.disjoint_left.mpr fun _ h => vf h⟩
  rintro z ⟨hz,zu⟩
  have hz' : (⟨z,hz⟩ : ↥K) ∈ (Subtype.val : ↥K → E) ⁻¹' W := uw zu
  rw [e] at hz'
  exact (show (⟨z,hz⟩ : ↥K) ∈ Y i from interior_subset hz')

/-- Every neighborhood of the pairwise intersections on the middle
    strip contains the overlap of a closed cut between the patches. -/
theorem shrink_overlap (hk : IsCompact K) (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i))
    (cov : ∀ x ∈ K, ∃ i, x ∈ F i) (i : ℕ) (U V : Set E)
    (hu : IsOpen U) (hv : IsOpen V) (left : K ∩ closure U ⊆ F i)
    (right : Disjoint (closure V) (F i)) (O : Set E) (ho : IsOpen O)
    (all : ∀ a b, a ≠ b → K \ (U ∪ V) ∩ F a ∩ F b ⊆ O) :
    ∃ P Q : Set E, IsCompact P ∧ IsCompact Q ∧ P ⊆ K \ V ∧ Q ⊆ K \ U ∧
      P ∪ Q = K ∧ P ∩ Q ⊆ O := by
  let D := K \ (U ∪ V)
  have hd : IsCompact D := hk.diff (hu.union hv)
  let T := D \ O
  let G (a : ℕ) := T ∩ F a
  have ht : IsCompact T := hd.diff ho
  have dis (a b : ℕ) (ne : a ≠ b) : Disjoint (G a) (G b) := by
    rw [Set.disjoint_left]
    rintro x ⟨h,ha⟩ ⟨_,hb⟩
    exact h.2 (all a b ne ⟨⟨h.1,ha⟩,hb⟩)
  have inhib (C : Set E) (ct : C ⊆ T) (hc : IsCompact C) (con : IsPreconnected C)
      (cu : (C ∩ closure U).Nonempty) (cv : (C ∩ closure V).Nonempty) : False := by
    have hits (x : E) (hx : x ∈ C) : ∃ a, x ∈ G a := by
      obtain ⟨a,ha⟩ := cov x (ct hx).1.1
      exact ⟨a,ct hx,ha⟩
    obtain ⟨l,sub⟩ := one_piece hc con G (fun a => ht.isClosed.inter (cl a)) hits dis
    obtain ⟨x,hx,h⟩ := cu
    have eq : i = l := by
      by_contra ne
      exact Set.disjoint_left.mp (dis i l ne) ⟨ct hx,left ⟨(ct hx).1.1,h⟩⟩ (sub hx)
    subst l
    obtain ⟨y,hy,hv'⟩ := cv
    exact Set.disjoint_left.mp right hv' (sub hy).2
  obtain ⟨A,B,ha,hb,eq,ab,av,bu⟩ := compact_split ht isClosed_closure isClosed_closure inhib
  have ca := (hk.isClosed.inter (isClosed_closure (s := U))).union ha.isClosed
  have cb := (hk.isClosed.inter (isClosed_closure (s := V))).union hb.isClosed
  have sep : Disjoint ((K ∩ closure U) ∪ A) ((K ∩ closure V) ∪ B) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨right.symm.mono left inter_subset_right,
        bu.symm.mono_left inter_subset_right⟩,
       disjoint_union_right.mpr ⟨av.mono_right inter_subset_right,ab⟩⟩
  obtain ⟨L,R,hl,hr,al,br,lr⟩ := normal_separation ca cb sep
  have ul {x} (hx : x ∈ K) (h : x ∈ U) : x ∈ L := al (.inl ⟨hx,subset_closure h⟩)
  have vr {x} (hx : x ∈ K) (h : x ∈ V) : x ∈ R := br (.inl ⟨hx,subset_closure h⟩)
  refine ⟨K \ R,K \ L,hk.diff hr,hk.diff hl,
    fun _ h => ⟨h.1,fun hv => h.2 (vr h.1 hv)⟩,
    fun _ h => ⟨h.1,fun hu => h.2 (ul h.1 hu)⟩,?_,?_⟩
  · apply Subset.antisymm (union_subset sdiff_subset sdiff_subset)
    intro x hx
    by_cases h : x ∈ L
    · exact .inl ⟨hx,Set.disjoint_left.mp lr h⟩
    exact .inr ⟨hx,h⟩
  · rintro x ⟨⟨hx,nr⟩,_,nl⟩
    by_contra hno
    have mid : x ∈ T := ⟨⟨hx,fun h =>
      h.elim (fun h => nl (ul hx h)) (fun h => nr (vr hx h))⟩,hno⟩
    rw [← eq] at mid
    exact mid.elim (fun a => nl (al (.inr a))) (fun b => nr (br (.inr b)))



omit [NormalSpace E] in
lemma min_persistent (P : Set E → Prop) (hk : IsCompact K)
    (hp : (∀ W : Set E, IsOpen W → K ⊆ W → P W)) :
    ∃ T ⊆ K, IsCompact T ∧ (∀ W : Set E, IsOpen W → T ⊆ W → P W) ∧
      ∀ L, L ⊆ T → IsCompact L → ¬ T ⊆ L → ¬ (∀ W : Set E, IsOpen W → L ⊆ W → P W) := by
  classical
  let S : Set (Set E) := {C | IsCompact C ∧ (∀ W : Set E, IsOpen W → C ⊆ W → P W)}
  have chain (s : Set (Set E)) (hs : s ⊆ S) (h : IsChain (· ⊆ ·) s)
      (ne : s.Nonempty) : ∃ L ∈ S, ∀ C ∈ s, L ⊆ C := by
    let _ : Nonempty ↥s := ne.to_subtype
    let u : ↥s → Set E := Subtype.val
    have cu (a : ↥s) : IsCompact (u a) := (hs a.property).1
    refine ⟨⋂ a, u a,⟨?_,?_⟩,fun C hc => iInter_subset u ⟨C,hc⟩⟩
    · exact (cu (Classical.arbitrary ↥s)).of_isClosed_subset
        (isClosed_iInter fun a => (cu a).isClosed) (iInter_subset u _)
    intro U op sub
    by_contra bad
    have meets (a : ↥s) : (u a \ U).Nonempty := by
      obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (fun hl => bad ((hs a.property).2 _ op hl))
      exact ⟨x,hx,nx⟩
    have down : Directed (· ⊇ ·) (fun a : ↥s => u a \ U) := by
      intro a b
      rcases h.total a.property b.property with le|le
      · exact ⟨a,Subset.rfl,fun _ hx => ⟨le hx.1,hx.2⟩⟩
      exact ⟨b,fun _ hx => ⟨le hx.1,hx.2⟩,Subset.rfl⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ down meets (fun a => (cu a).diff op) (fun a => ((cu a).diff op).isClosed)
    exact (mem_iInter.mp hx (Classical.arbitrary ↥s)).2
      (sub (mem_iInter.mpr fun a => (mem_iInter.mp hx a).1))
  obtain ⟨T,sub,min⟩ := zorn_superset_nonempty S chain K ⟨hk,hp⟩
  exact ⟨T,sub,min.1.1,min.1.2,fun L le hc no per => no (min.2 ⟨hc,per⟩ le)⟩

/-- Shrink neighborhoods of a compact closed cut while retaining the
    assigned parent neighborhoods and forcing the overlap into O. -/
lemma refine_open {P Q U V O : Set E} (p : IsCompact P) (q : IsCompact Q)
    (u : IsOpen U) (v : IsOpen V) (op : IsOpen O)
    (pu : P ⊆ U) (qv : Q ⊆ V) (overlap : P ∩ Q ⊆ O) :
    ∃ L R : Set E, IsOpen L ∧ IsOpen R ∧ P ⊆ L ∧ Q ⊆ R ∧ L ⊆ U ∧ R ⊆ V ∧
      L ∩ R ⊆ O := by
  have dis : Disjoint (P \ O) (Q \ O) := Set.disjoint_left.mpr
    fun _ hp hq => hp.2 (overlap ⟨hp.1,hq.1⟩)
  obtain ⟨A,B,ha,hb,pa,qb,ab⟩ := normal_separation (p.diff op).isClosed (q.diff op).isClosed dis
  refine ⟨U ∩ (A ∪ O),V ∩ (B ∪ O),u.inter (ha.union op),v.inter (hb.union op),
    ?_,?_,inter_subset_left,inter_subset_left,?_⟩
  · intro x hx
    exact ⟨pu hx,or_iff_not_imp_right.mpr fun h => pa ⟨hx,h⟩⟩
  · intro x hx
    exact ⟨qv hx,or_iff_not_imp_right.mpr fun h => qb ⟨hx,h⟩⟩
  rintro x ⟨⟨_,a⟩,_,b⟩
  by_contra h
  exact Set.disjoint_left.mp ab (a.resolve_right h) (b.resolve_right h)

end CompactCuts


section Geometry
open MvPolynomial
variable {n k : ℕ} {V : Set (HSpace n)}

/-- Cut the ambient variety by the homogeneous equations of one point
over a smaller field. All lifts of a point in the cut satisfy them. -/
lemma fibre (F : Subfield ℂ) (hV : ProjAlg n V) (z : Fin (n+1) → ℂ) :
    let K (u : Fin (n+1) → ℂ) := {p : MvPolynomial (Fin (n+1)) F |
      (∃ d, p.IsHomogeneous d) ∧ aeval u p = 0}
    ∃ T ⊆ V, ProjAlg n T ∧
      ∀ w : Fin (n+1) → ℂ, w ≠ 0 → (projPt w ∈ T ↔ projPt w ∈ V ∧ K z ⊆ K w) := by
  intro K
  obtain ⟨P,hom,defV⟩ := hV
  let S := P ∪ MvPolynomial.map (algebraMap F ℂ) '' K z
  let T := {x : HSpace n | ∃ u : Fin (n+1) → ℂ, u ≠ 0 ∧ projPt u = x ∧
    ∀ p ∈ S, eval u p = 0}
  have sub : T ⊆ V := by
    rintro x ⟨u,nu,ex,h⟩
    exact (defV x).mpr ⟨u,nu,ex,fun p hp => h p (.inl hp)⟩
  have hs (p) (hp : p ∈ S) : ∃ d, p.IsHomogeneous d := by
    rcases hp with h|⟨q,⟨⟨d,hd⟩,_⟩,rfl⟩
    · exact hom p h
    exact ⟨d,hd.map _⟩
  refine ⟨T,sub,⟨S,hs,fun _ => Iff.rfl⟩,?_⟩
  intro w nw
  constructor
  · intro h
    refine ⟨sub h,?_⟩
    obtain ⟨u,nu,e,van⟩ := h
    obtain ⟨a,_,eq⟩ := exists_smul_of_projPt_eq nw nu e.symm
    rintro p ⟨⟨d,hd⟩,hp⟩
    have zero := van _ (.inr ⟨p,⟨⟨d,hd⟩,hp⟩,rfl⟩)
    rw [eval_field] at zero
    exact ⟨⟨d,hd⟩,by rw [eq,homogeneous_scaled hd,zero,mul_zero]⟩
  rintro ⟨inV,le⟩
  obtain ⟨u,nu,e,van⟩ := (defV _).mp inV
  obtain ⟨a,_,eq⟩ := exists_smul_of_projPt_eq nw nu e.symm
  refine ⟨w,nw,rfl,?_⟩
  rintro p (hp|⟨q,hq,rfl⟩)
  · obtain ⟨d,hd⟩ := hom p hp
    rw [eq,eval_smul hd,van p hp,mul_zero]
  exact (eval_field _ _).trans (le hq).2


/-- All loci in the countable cover share the same avoiding rows.
Distinct loci can meet only at points of lower degree. -/
theorem split_profiles (metric : H2) (F : Subfield ℂ) (ct : Countable F)
    (hV : ProjAlg n V) (k : ℕ) :
    let low (z : Fin (n+1) → ℂ) := ∀ b, z b ≠ 0 →
      ∀ v : Fin (k+1+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)
    ∃ (G : ℕ → Set (HSpace n)) (A : Fin (k+1+1) × Fin (n+1) → ℂ),
      (∀ i, G i ⊆ V) ∧ (∀ i, ProjAlg n (G i)) ∧
      (∀ i, ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w ∈ G i →
        ∃ r, (∑ j, A (r,j) * w j) ≠ 0) ∧
      (∀ i j, i ≠ j → dimH (G i ∩ G j) < ((2*k+1 : ℕ) : ℝ≥0∞)) ∧
      ∀ z, z ≠ 0 → projPt z ∈ V → low z → projPt z ∈ ⋃ i, G i := by
  classical
  intro low
  let K (u : Fin (n+1) → ℂ) := {p : MvPolynomial (Fin (n+1)) F |
      (∃ d, p.IsHomogeneous d) ∧ aeval u p = 0}
  let _ : Countable ↥(Set.range K) := kinds_countable _ F
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat ↥(Set.range K)
  let idx (z : Fin (n+1) → ℂ) := f ⟨K z,Set.mem_range_self z⟩
  have key {z w} (h : idx z = idx w) : K z = K w :=
    congrArg Subtype.val (inj h)
  have family (z : Fin (n+1) → ℂ) : ∃ T ⊆ V, ProjAlg n T ∧
      ∀ w : Fin (n+1) → ℂ, w ≠ 0 → (projPt w ∈ T ↔ projPt w ∈ V ∧ K z ⊆ K w) :=
    fibre F hV z
  choose T inside alg rel using family
  let P (i : ℕ) := ∃ z, low z ∧ idx z = i
  let G (i : ℕ) := if h : P i then T (Classical.choose h) else ∅
  have get (i : ℕ) (x) (hx : x ∈ G i) :
      ∃ z, low z ∧ idx z = i ∧ G i = T z := by
    by_cases h : P i
    · obtain ⟨l,e⟩ := Classical.choose_spec h
      exact ⟨Classical.choose h,l,e,dif_pos h⟩
    rw [show G i = ∅ from dif_neg h] at hx
    exact hx.elim
  have sub (i) : G i ⊆ V := by
    intro x hx
    obtain ⟨z,_,_,eq⟩ := get i x hx
    exact inside z (eq ▸ hx)
  obtain ⟨A,avoidsAll⟩ := simultaneous F n (k+1)
  refine ⟨G,A,sub,?_,?_,?_,?_⟩
  · intro i
    unfold G
    split
    · exact alg _
    exact projAlg_empty' n
  · intro i w nw hw
    obtain ⟨z,l,_,e⟩ := get i _ hw
    rw [e] at hw
    exact avoidsAll w nw (level_of_le l ((rel z w nw).mp hw).2)
  · intro i j ne
    refine lt_of_le_of_lt ((dimH_mono ?_).trans (metric n k F ct))
      (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    rintro x ⟨hi,hj⟩
    have xv := sub i hi
    obtain ⟨z,lz,zi,ei⟩ := get i _ hi
    obtain ⟨v,lv,vj,ej⟩ := get j _ hj
    obtain ⟨_,_,desc⟩ := hV
    obtain ⟨w,nw,ew,_⟩ := (desc x).mp xv
    rw [ei,← ew] at hi
    rw [ej,← ew] at hj
    have left := ((rel z w nw).mp hi).2
    have right := ((rel v w nw).mp hj).2
    refine ⟨w,nw,ew,?_⟩
    by_cases h : K w ⊆ K z
    · refine strict_drop lv ⟨right,?_⟩
      intro r
      have eq := Set.Subset.antisymm (left.trans r) (right.trans h)
      have eq' : idx z = idx v := congrArg f (Subtype.ext eq)
      exact ne (zi.symm.trans (eq'.trans vj))
    exact strict_drop lz ⟨left,h⟩
  intro z nz hz lz
  have p : P (idx z) := ⟨z,lz,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨idx z,?_⟩
  rw [show G (idx z) = T (Classical.choose p) from dif_pos p]
  exact (rel _ z nz).mpr ⟨hz,le_of_eq (key (Classical.choose_spec p).2)⟩

end Geometry

section Detection
variable {n d m j : ℕ} {X K : Set (HSpace n)}

lemma bad_open {P : Set (HSpace n) → Prop} {S : Set (HSpace n)}
    (h : ¬ (∀ W, IsOpen W → S ⊆ W → P W)) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ¬ P U := by
  by_contra! all
  exact h all

/-- The carrier that is minimal for a nonzero pairing cannot cross
from one patch to another through a set of codimension at least two. -/
theorem localize (glue : H3) {L : Chain (m+2) (HSpace n) →ₗ[ℚ] ℚ}
    (hX : SmoothProj n d X)
    (closed : ∀ b, ChainIn X b → L (boundary (m+2) b) = 0)
    (F : ℕ → Set (HSpace n)) (cl : ∀ i, IsClosed (F i))
    (thin : ∀ i j, i ≠ j → dimH (F i ∩ F j) < ((m+1 : ℕ) : ℝ≥0∞))
    (hk : IsCompact K) (kx : K ⊆ X) (cov : ∀ x ∈ K, ∃ i, x ∈ F i) :
    let seen (W : Set (HSpace n)) := ∃ a, ChainIn (X ∩ W) a ∧ IsCycle a ∧ L a ≠ 0
    (∀ W, IsOpen W → K ⊆ W → seen W) →
      ∃ i, ∀ W, IsOpen W → F i ⊆ W → seen W := by
  intro seen per
  obtain ⟨T,tk,ct,pt,minT⟩ := min_persistent seen hk per
  by_contra none
  have nc (i) : ¬ T ⊆ F i :=
    fun tf => none ⟨i,fun W wo hw => pt W wo (tf.trans hw)⟩
  have cover (x) (hx : x ∈ T) := cov x (tk hx)
  obtain ⟨i,A,B,ao,bo,⟨a,at',aa⟩,⟨b,bt,bb⟩,left,right⟩ := compact_cut ct F cl cover nc
  obtain ⟨U,uo,tu,badU⟩ := bad_open (minT (T \ B) sdiff_subset (ct.diff bo)
    (fun sub => (sub bt).2 bb))
  obtain ⟨V,vo,tv,badV⟩ := bad_open (minT (T \ A) sdiff_subset (ct.diff ao)
    (fun sub => (sub at').2 aa))
  let D := T \ (A ∪ B)
  have dc : IsCompact D := ct.diff (ao.union bo)
  have hv : D ⊆ X ∩ (U ∩ V) := by
    rintro x ⟨h,w⟩
    exact ⟨kx (tk h),tu ⟨h,fun z => w (.inr z)⟩,tv ⟨h,fun z => w (.inl z)⟩⟩
  let J := {p : ℕ × ℕ // p.1 ≠ p.2}
  let S (p : J) := D ∩ F p.val.1 ∩ F p.val.2
  have cp (p : J) : IsCompact (S p) :=
    (dc.inter_right (cl _)).inter_right (cl _)
  have lo (p : J) : dimH (S p) < ((m+1 : ℕ) : ℝ≥0∞) :=
    lt_of_le_of_lt (dimH_mono (show S p ⊆ F p.val.1 ∩ F p.val.2 from fun _ h => ⟨h.1.2,h.2⟩)) (thin _ _ p.property)
  obtain ⟨O,oo,all,kill⟩ := glue n d X hX m U V D uo vo dc hv J S cp
    (fun _ _ h => h.1.1) lo
  obtain ⟨P,Q,pc,qc,pu,qv,eq,pq⟩ := shrink_overlap ct F cl cover i A B ao bo left right O oo
    (fun a b ne => all ⟨(a,b),ne⟩)
  obtain ⟨R,Z,ro,zo,pr,qz,ru,zv,rz⟩ :=
    refine_open pc qc uo vo oo (pu.trans tu) (qv.trans tv) pq
  apply kill L closed badU badV R Z ro zo ru zv rz
  exact pt _ (ro.union zo) (eq ▸ Set.union_subset_union pr qz)



/-- Singular chains have compact trace, even for a countable closed cover. -/
theorem compact_trace {E : Type} [TopologicalSpace E] {Y : Set E}
    {a : Chain j E} (ha : ChainIn Y a) :
    ∃ K ⊆ Y, IsCompact K ∧ ChainIn K a := by
  refine ⟨⋃ s ∈ a.support, range s,?_,a.support.isCompact_biUnion (fun s _ =>
    isCompact_range s.continuous),?_⟩
  · intro x hx
    obtain ⟨s,hs,y,rfl⟩ := mem_iUnion₂.mp hx
    exact ha s (Finsupp.mem_support_iff.mp hs) y
  intro s hs y
  exact mem_iUnion₂.mpr ⟨s,Finsupp.mem_support_iff.mpr hs,y,rfl⟩

theorem detect_piece (glue : H3) (nearby : H4) {L : Chain (m+2) (HSpace n) →ₗ[ℚ] ℚ}
    (hX : SmoothProj n d X)
    (closed : ∀ b, ChainIn X b → L (boundary (m+2) b) = 0)
    (F : ℕ → Set (HSpace n)) (sub : ∀ i, F i ⊆ X) (alg : ∀ i, ProjAlg n (F i))
    (thin : ∀ i j, i ≠ j → dimH (F i ∩ F j) < ((m+1 : ℕ) : ℝ≥0∞))
    {a : Chain (m+2) (HSpace n)} (ha : ChainIn (⋃ i, F i) a)
    (za : IsCycle a) (nz : L a ≠ 0) :
    ∃ i, ∃ c, ChainIn (F i) c ∧ IsCycle c ∧ L c ≠ 0 := by
  obtain ⟨T,hs,ct,it⟩ := compact_trace ha
  have hx := hs.trans (iUnion_subset sub)
  have cl (i) : IsClosed (F i) := (nearby n d X hX (F i) (sub i) (alg i)).1
  obtain ⟨i,hi⟩ := localize glue hX closed F cl thin ct hx
    (fun _ h => mem_iUnion.mp (hs h))
    (fun _ _ u => ⟨a,chainIn_mono (subset_inter hx u) it,za,nz⟩)
  obtain ⟨V,vo,fv,move⟩ := (nearby n d X hX (F i) (sub i) (alg i)).2
  obtain ⟨u,hu,zu,nu⟩ := hi V vo fv
  obtain ⟨c,hc,zc,b,hb,eb⟩ := move _ u hu zu
  refine ⟨i,c,hc,zc,?_⟩
  intro e
  have h := closed b hb
  rw [eb,map_sub,e,sub_zero] at h
  exact nu h

end Detection


lemma add_cycles {n r : ℕ} {a b : Chain r (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r b = 0 at hb
    change boundary r (a+b) = 0
    rw [map_add, ha, hb, add_zero]

lemma scale_cycle {n r : ℕ} {a : Chain r (HSpace n)} (q : ℚ) (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r (q • a) = 0
    rw [map_smul, ha, smul_zero]

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

/-- Finite unions of supports avoiding the same rows still avoid them.
This makes separation by rational functionals applicable before we have
found a single algebraic support for the input chain. -/
theorem separate {n t k : ℕ} (X : Set (HSpace n)) (c : Chain t (HSpace n))
    (M : Fin (k+1) × Fin (n+1) → ℂ) :
    let good (Y : Set (HSpace n)) := ProjAlg n Y ∧
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y → ∃ r, (∑ i, M (r,i)*z i) ≠ 0
    (∀ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary t b) = 0) →
      L c ≠ 0 → ∃ Y ⊆ X, good Y ∧ ∃ a, ChainIn Y a ∧ IsCycle a ∧ L a ≠ 0) →
    ∃ Y ⊆ X, SmallSupport n k Y ∧ ∃ a : Chain t (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = c-a := by
  intro good test
  have emp : good ∅ := ⟨projAlg_empty' n,fun _ _ h => h.elim⟩
  have join {A B : Set (HSpace n)} (a : good A) (b : good B) : good (A ∪ B) :=
    ⟨projAlg_union a.1 b.1,fun z nz hz => hz.elim (a.2 z nz) (b.2 z nz)⟩
  let W : Submodule ℚ (Chain t (HSpace n)) :=
    { carrier := {v | ∃ A : Set (HSpace n), A ⊆ X ∧ good A ∧
          ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
            ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = v-a}
      zero_mem' := ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
        0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ ⟨B,hB,sB,u,hu,zu,f,hf,ef⟩
        refine ⟨A ∪ B,Set.union_subset hA hB,join sA sB,a+u,?_,
          add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
        · exact chainIn_add (chainIn_mono Set.subset_union_left ha)
            (chainIn_mono Set.subset_union_right hu)
        · rw [map_add, eb, ef]
          abel
      smul_mem' := by
        rintro q v ⟨A,hA,sA,a,ha,za,b,hb,eb⟩
        refine ⟨A,hA,sA,q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
        rw [map_smul, eb, smul_sub] }
  by_cases mem : c ∈ W
  · obtain ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ := mem
    exact ⟨A,hA,⟨sA.1,fun r i => M (r,i),sA.2⟩,a,ha,za,b,hb,eb⟩
  obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem mem
  have closed (b : Chain (t+1) (HSpace n)) (hb : ChainIn X b) : L (boundary t b) = 0 :=
    hL ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',b,hb,(sub_zero _).symm⟩
  obtain ⟨A,hA,sA,a,ha,za,nz⟩ := test L closed ne
  exact (nz (hL ⟨A,hA,sA,a,ha,za,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩)).elim

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H1_R1.H2 := by
  intro input metric glue nearby n d X hX k hk hd c hc sc zc hod nf nb nc old
  obtain ⟨F,ct,hit⟩ := input n d X hX k hk hd c hc sc zc hod nf nb nc old
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨G,M,sub,alg,avoid,thin,cov⟩ := split_profiles metric F ct hX.1 k
    apply separate X c M
    intro L closed nz
    obtain ⟨a,ha,za,ne,low⟩ := hit L closed nz
    have hin : ChainIn (⋃ i, G i) a := by
      intro s hs x
      obtain ⟨w,nw,e,l⟩ := low s hs x
      rw [← e]
      exact cov w nw (by rw [e]; exact ha s hs x) l
    obtain ⟨i,u,hu,zu,nu⟩ :=
      detect_piece (m:=2*k) glue nearby hX closed G sub alg thin hin za ne
    exact ⟨_,sub i,⟨alg i,avoid i⟩,u,hu,zu,nu⟩

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1
end


section
/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H2_R1

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set
open scoped ENNReal BigOperators
open MvPolynomial Cardinal
open Topology Filter
open MvPolynomial

def H1 : Prop :=
  ∀ (n k : ℕ), n ≤ 300 → ∀ (F : Subfield ℂ), Countable F →
    dimH {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}
      ≤ ((2*k : ℕ) : ℝ≥0∞)

def H2 : Prop :=
  ∀ (n k : ℕ), 300 < n → ∀ (F : Subfield ℂ), Countable F →
    dimH {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}
      ≤ ((2*k : ℕ) : ℝ≥0∞)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n k
  by_cases h : n ≤ 300
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H2_R1
end


section
/-!
# Hausdorff dimension from a pointwise bound on polynomial independence

Step wp-hodge-conjecture.R2.H1.R1.H2.R1.H2.R1.H2 (the 300 < n case of the same bound; the proof does not use the bound on n). Credit: @William7743.
Original statement by @Hennyrick.

For every deletion of a coordinate the independence bound is inherited.
When there are too many coordinates, each point belongs to the zero set
of some nonzero polynomial from a fixed countable collection. On each
zero set, use the implicit function theorem at regular points and descend
in degree on the exceptional set. This gives a bound even on arbitrary
subsets of the affine space, with no measurability assumption.

The implicit sections and the projector computations are adapted from
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
with the projector computations building on @AnilAlapati and @matthewalbert-tech.
-/

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1 OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H2_R1
open Set Filter MeasureTheory MvPolynomial
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
namespace ProfileDimension
variable {n k : ℕ}

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

abbrev Base (k : ℕ) := Fin k → ℂ
abbrev Pol (k : ℕ) := MvPolynomial (Fin k) ℂ

theorem cont_eval (p : Pol k) :
    ContDiff ℂ ω (fun y : Base k => MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℂ ℂ i)

theorem simple_inverse {a : ℂ} (h : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℂ a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℂ a⁻¹)
  · apply ContinuousLinearMap.ext
    intro x
    change x * a⁻¹ * a = x
    rw [mul_assoc,inv_mul_cancel₀ h,mul_one]
  · apply ContinuousLinearMap.ext
    intro x
    change x * a * a⁻¹ = x
    rw [mul_assoc,mul_inv_cancel₀ h,mul_one]


namespace Partials
open MvPolynomial
variable {α I : Type}
lemma some_deriv (p : MvPolynomial α ℂ) (h : p ≠ C (coeff 0 p)) :
    ∃ i : α, pderiv i p ≠ 0 := by
  classical
  by_contra! hz
  apply h
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [← hm]
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hm)
  have hu := congrArg (coeff (m - Finsupp.single i 1)) (hz i)
  rw [coeff_pderiv,Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi),
    coeff_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_right (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

lemma lower (p : MvPolynomial α ℂ) (h : p ≠ C (coeff 0 p)) (i : α) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have pos : 0 < p.totalDegree :=
    Nat.pos_of_ne_zero (mt totalDegree_eq_zero_iff_eq_C.mp h)
  rw [totalDegree,Finset.sup_lt_iff pos]
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  have le := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at le
  exact le

lemma strict_poly [Fintype I] [DecidableEq I] (p : MvPolynomial I ℂ) (z : I → ℂ) :
    ∃ D : (I → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt (fun y => eval y p) D z ∧
      ∀ i, D (Pi.single i 1) = eval z (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,pderiv_C,map_zero]
    exact ⟨0,hasStrictFDerivAt_const _ _,fun _ => rfl⟩
  | add p q hp hq =>
    obtain ⟨P,dp,ep⟩ := hp
    obtain ⟨Q,dq,eq⟩ := hq
    simp only [map_add]
    exact ⟨_,dp.add dq,fun i => by rw [_root_.add_apply,ep,eq]⟩
  | mul_X p j hp =>
    obtain ⟨P,dp,ep⟩ := hp
    let Q : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have dq : HasStrictFDerivAt (fun y : I → ℂ => y j) Q z := Q.hasStrictFDerivAt
    simp only [pderiv_mul,pderiv_X,map_mul,map_add,eval_X]
    refine ⟨_,dp.mul dq,?_⟩
    intro i
    simp only [_root_.add_apply,_root_.smul_apply,ep,smul_eq_mul]
    change eval z p * (Pi.single (M := fun _ : I => ℂ) i 1 j) + _ = _
    by_cases h : j = i <;> simp [h] <;> ring

end Partials

def drop (i : Fin (n+1)) : Base (n+1) →L[ℂ] Base n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i.succAbove j)

def paste (i : Fin (n+1)) : (Base n × ℂ) →L[ℂ] Base (n+1) :=
  ContinuousLinearMap.pi <| Fin.insertNth (α := fun _ => (Base n × ℂ) →L[ℂ] ℂ) i
    (ContinuousLinearMap.snd ℂ (Base n) ℂ)
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Base n) ℂ))

theorem paste_same (i : Fin (n+1)) (v : Base n × ℂ) : paste i v i = v.2 := by
  simp [paste]

theorem paste_other (i : Fin (n+1)) (v : Base n × ℂ) (j : Fin n) :
    paste i v (i.succAbove j) = v.1 j := by
  simp [paste]

theorem paste_drop (i : Fin (n+1)) (z : Base (n+1)) : paste i (drop i z, z i) = z := by
  funext j
  cases j using Fin.succAboveCases i with
  | x => exact paste_same _ _
  | p j => exact paste_other _ _ _

theorem paste_unit (i : Fin (n+1)) (t : ℂ) :
    paste i (0,t) = t • Pi.single i (1 : ℂ) := by
  funext j
  cases j using Fin.succAboveCases i with
  | x => simp [paste_same]
  | p j => simp [paste_other,i.succAbove_ne j]

theorem implicit_section (p : Pol (n+1)) (i : Fin (n+1)) (z : Base (n+1))
    (hz : eval z p = 0) (reg : eval z (pderiv i p) ≠ 0) :
    ∃ b : Base n → Base (n+1), ContDiffAt ℂ ω b (drop i z) ∧
      (∀ᶠ v in 𝓝 z, eval v p = 0 → b (drop i v) = v) := by
  let F := (fun x => eval x p) ∘ paste i
  let u := (drop i z,z i)
  have ep : paste i u = z := paste_drop _ _
  have cur : F u = 0 := by simp only [F,Function.comp_apply,ep,hz]
  have dn : (ω : ℕ∞ω) ≠ 0 := by simp
  have cd : ContDiffAt ℂ ω F u := ((cont_eval p).comp (paste i).contDiff).contDiffAt
  obtain ⟨D,dD,hD⟩ := Partials.strict_poly p z
  have der : fderiv ℂ F u = D ∘L paste i := by
    have d₁ : HasFDerivAt (fun x => eval x p) D (paste i u) := by
      rw [ep]; exact dD.hasFDerivAt
    exact (d₁.comp u (paste i).hasFDerivAt).fderiv
  have inv : (fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ (Base n) ℂ).IsInvertible := by
    have eq : fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ (Base n) ℂ =
        ContinuousLinearMap.toSpanSingleton ℂ (eval z (pderiv i p)) := by
      apply ContinuousLinearMap.ext
      intro t
      rw [der]
      change D (paste i (0,t)) = t • _
      rw [paste_unit,map_smul,hD]
    rw [eq]
    exact simple_inverse reg
  let b := cd.implicitFunction dn inv
  refine ⟨fun x => paste i (x,b x),
    (paste i).contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk
      (cd.contDiffAt_implicitFunction dn inv)),?_⟩
  have c : Continuous (fun x => (drop i x,x i)) :=
    (drop i).continuous.prodMk (continuous_apply i)
  filter_upwards [(c.tendsto z).eventually
    (cd.eventually_apply_eq_iff_implicitFunction dn inv)] with v hv
  intro h
  have h₁ : b (drop i v) = v i :=
    hv.mp (by rw [cur]; simpa only [F,Function.comp_apply,paste_drop] using h)
  rw [h₁,paste_drop]


theorem local_bound {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    {q : ℝ≥0∞} {S : Set E}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, dimH (S ∩ U) ≤ q) : dimH S ≤ q := by
  choose U hu ht using h
  obtain ⟨a,c,hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hu
  let := c.to_subtype
  suffices S ⊆ ⋃ i : a, S ∩ U i.val i.val.property by
    apply (dimH_mono this).trans
    rw [dimH_iUnion]
    exact iSup_le fun i => ht _ _
  intro x hx
  obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion.mpr ⟨⟨z,hz⟩, hx,h⟩

theorem zeros {S : Set (Base (n+1))} {q : ℝ≥0∞}
    (hd : ∀ i, dimH (drop i '' S) ≤ q)
    (p : Pol (n+1)) (hp : p ≠ 0) (hz : ∀ z ∈ S, eval z p = 0) : dimH S ≤ q := by
  by_cases hc : p = C (coeff 0 p)
  · have hempty : S ⊆ ∅ := by
      intro z h
      have e := hz z h
      rw [hc,eval_C] at e
      exact (hp (hc.trans (by rw [e,map_zero]))).elim
    exact (dimH_mono hempty).trans (by rw [dimH_empty]; exact zero_le)
  obtain ⟨i,hi⟩ := Partials.some_deriv p hc
  let A := {z ∈ S | eval z (pderiv i p) = 0}
  have smallA : dimH A ≤ q := zeros
    (fun j => (dimH_mono (image_mono (show A ⊆ S from fun _ hx => hx.1))).trans (hd j))
    (pderiv i p) hi (fun _ hx => hx.2)
  suffices dimH (S \ A) ≤ q by
    apply (dimH_mono (show S ⊆ A ∪ (S \ A) from by grind)).trans
    rw [dimH_union]
    exact max_le smallA this
  apply local_bound
  intro x hx
  have reg : eval x (pderiv i p) ≠ 0 := fun he => hx.2 ⟨hx.1,he⟩
  obtain ⟨b,cb,eq⟩ := implicit_section p i x (hz x hx.1) reg
  obtain ⟨K,T,ht,lip⟩ := (cb.of_le (show (1 : ℕ∞ω) ≤ ω by simp)).exists_lipschitzOnWith
  have near : ∀ᶠ z in 𝓝 x, (eval z p = 0 → b (drop i z) = z) ∧ drop i z ∈ T :=
    eq.and ((drop i).continuous.tendsto x ht)
  refine ⟨_,near,?_⟩
  have sub : (S \ A) ∩ {z | (eval z p = 0 → b (drop i z) = z) ∧ drop i z ∈ T}
      ⊆ b '' (drop i '' S ∩ T) := by
    intro z hz'
    exact ⟨drop i z, ⟨⟨z,hz'.1.1,rfl⟩,hz'.2.2⟩,hz'.2.1 (hz z hz'.1.1)⟩
  exact (dimH_mono sub).trans ((lip.mono inter_subset_right).dimH_image_le.trans
    ((dimH_mono inter_subset_left).trans (hd i)))
termination_by p.totalDegree
decreasing_by exact Partials.lower _ hc _

variable (F : Subfield ℂ)

def Bounded (k : ℕ) (z : Base n) : Prop :=
  ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (z ∘ e)

theorem Bounded.forget {z : Base (n+1)} (h : Bounded F k z) (i : Fin (n+1)) :
    Bounded F k (drop i z) :=
  fun e => h (i.succAbove ∘ e)

theorem relation {z : Base n} (h : Bounded F k z) (le : k+1 ≤ n) :
    ∃ p : MvPolynomial (Fin n) F, p ≠ 0 ∧ aeval z p = 0 := by
  let e := Fin.castLE le
  have hn := h e
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨p,hp,ne⟩ := hn
  refine ⟨rename e p,?_,?_⟩
  · intro eq
    exact ne (rename_injective e (Fin.castLE_injective le) (eq.trans (map_zero _).symm))
  · rw [aeval_rename]
    exact hp

theorem low (S : Set (Base n)) (le : n ≤ k) : dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  apply (dimH_mono (subset_univ S)).trans
  rw [Real.dimH_univ_eq_finrank]
  apply Nat.cast_le.mpr
  simp only [Base, Module.finrank_pi_fintype,Complex.finrank_real_complex,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem affine [Countable F] {S : Set (Base n)}
    (h : ∀ z ∈ S, Bounded F k z) : dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero => exact low S (Nat.zero_le _)
  | succ n ih =>
    obtain le | lt := le_or_gt (n+1) k
    · exact low S le
    let P := {p : MvPolynomial (Fin (n+1)) F // p ≠ 0}
    let _ : Countable (MvPolynomial (Fin (n+1)) F) := polynomial_countable _ _
    let A : P → Set (Base (n+1)) := fun p => {z ∈ S | aeval z p.val = 0}
    have cov : S ⊆ ⋃ p : P, A p := by
      intro z hz
      obtain ⟨p,hp,eq⟩ := relation F (h z hz) lt
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,hz,eq⟩
    apply (dimH_mono cov).trans
    rw [dimH_iUnion]
    refine iSup_le (fun p => ?_)
    apply zeros (S := A p) _ (MvPolynomial.map (algebraMap F ℂ) p.val)
    · intro eq
      exact p.property (MvPolynomial.map_injective (algebraMap F ℂ)
        (algebraMap F ℂ).injective (eq.trans (map_zero _).symm))
    · intro z hz
      rw [eval_field]
      exact hz.2
    · intro i
      apply ih
      rintro _ ⟨z,hz,rfl⟩
      exact Bounded.forget F (h z hz.1) i

theorem smooth_projector {z : Base (n+1)} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (@projPt n) z := by
  have ap (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun v : Base (n+1) => v i) z :=
    (contDiff_apply ℝ ℂ i).contDiffAt
  have cnj (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun v : Base (n+1) => star (v i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (ap i)
  have ds : ContDiffAt ℝ 1 (fun v : Base (n+1) => ∑ j, v j * star (v j)) z :=
    ContDiffAt.sum (fun i _ => (ap i).mul (cnj i))
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt,div_eq_mul_inv]
  exact ((ap ij.1).mul (cnj ij.2)).mul (ds.inv (normSum_ne_zero' hz))

end ProfileDimension
open ProfileDimension

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro n k _ F count
  let A := {z : Base (n+1) | z ≠ 0 ∧ Bounded F k z}
  have small : dimH (projPt '' A) ≤ ((2*k : ℕ) : ℝ≥0∞) := by
    apply le_trans _ (affine F (S := A) (k := k) (fun _ hz => hz.2))
    apply dimH_image_le_of_locally_lipschitzOn
    intro z hz
    obtain ⟨C,t,ht,lip⟩ := (smooth_projector hz.1).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,lip⟩
  refine le_trans (dimH_mono ?_) small
  rintro x ⟨z,hz,rfl,h⟩
  obtain ⟨b,hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  let v := fun i => z i / z b
  have he : v = (z b)⁻¹ • z := by
    funext i
    simp [v,div_eq_mul_inv,mul_comm]
  refine ⟨v,⟨?_,?_⟩,by rw [he,projPt_smul z (inv_ne_zero hb)]⟩
  · rw [he]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · intro e
    have dep := h b hb (fun i => X (e i))
    have eq : (aeval v : MvPolynomial (Fin (n+1)) F →ₐ[F] ℂ) ∘
        (fun i => X (e i)) = v ∘ e := by
      funext i
      simp
    rw [← eq]
    exact dep
end
