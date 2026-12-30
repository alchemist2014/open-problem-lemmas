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
/-!
# Rational cocycles and support separation

A chain that cannot be moved onto a small algebraic set can be detected
by a rational cocycle. The key point is to separate from the actual set
of representable chains. Passing to its linear span without controlling
unions would only give a sum of separately supported representatives.

The geometric input is a polynomial certificate for generic avoidance.
The remaining period problem is dual. It asks for the values of a
cocycle on smooth cycles, with no choice of a homologous representative.
Rational linearity on the period side is important. Complex linearity
would impose extra restrictions on the rational annihilator.
-/

namespace OMA.R_wp_hodge_conjecture_R3

open OMA.S_wp_hodge_conjecture

/-- Good tuples of hyperplanes contain a nonempty principal open set. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (Y : Set (HSpace n)), SmallSupport n k Y →
    ∃ p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ, p ≠ 0 ∧
      ∀ L : Fin (k+1) × Fin (n+1) → ℂ, MvPolynomial.eval L p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ j, (∑ i, L (j, i) * z i) ≠ 0

/-- A rational cocycle annihilating cycles on small supports is represented
on smooth cycles by rational linear readings of finitely many off-diagonal
periods. The first condition is the cocycle equation on individual simplices. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    ∀ φ : Simplex (2*k) (HSpace n) → ℚ,
      (∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
        (∑ i : Fin (2*k+2), (-1 : ℚ) ^ i.val * φ (simplexFace s i)) = 0) →
      (∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n k Y →
        ∀ a : Chain (2*k) (HSpace n), ChainIn Y a → IsCycle a →
          Finsupp.linearCombination ℚ φ a = 0) →
      ∃ (r : ℕ) (ω : Fin r → AmbientForm (HSpace n) (2*k))
        (f : Fin r → (ℂ →ₗ[ℚ] ℚ)),
        (∀ j, OffDiagonalTest X d k (ω j)) ∧
        ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
          Finsupp.linearCombination ℚ φ c = ∑ j, f j (period (ω j) c)

lemma common_projection (generic : H1) {n k : ℕ} {Y Z : Set (HSpace n)}
    (hy : SmallSupport n k Y) (hz : SmallSupport n k Z) :
    SmallSupport n k (Y ∪ Z) := by
  obtain ⟨p, hp, yp⟩ := generic n k Y hy
  obtain ⟨q, hq, zq⟩ := generic n k Z hz
  have existsL : ∃ L, MvPolynomial.eval L (p * q) ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro L
    rw [he L, map_zero]
  obtain ⟨L, hL⟩ := existsL
  rw [map_mul] at hL
  refine ⟨?_, fun j i => L (j, i), ?_⟩
  · obtain ⟨A, hA, a⟩ := hy.1
    obtain ⟨B, hB, b⟩ := hz.1
    refine ⟨Set.image2 (· * ·) A B, ?_, ?_⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      obtain ⟨i, hi⟩ := hA u hu
      obtain ⟨j, hj⟩ := hB v hv
      exact ⟨i+j, hi.mul hj⟩
    intro x
    rw [Set.mem_union, a, b]
    constructor
    · rintro (⟨z, hn, e, h⟩ | ⟨z, hn, e, h⟩)
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, hu, v, _, rfl⟩
        rw [map_mul, h u hu, zero_mul]
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, _, v, hv, rfl⟩
        rw [map_mul, h v hv, mul_zero]
    · rintro ⟨z, hn, e, h⟩
      by_cases ha : ∀ u ∈ A, MvPolynomial.eval z u = 0
      · exact .inl ⟨z, hn, e, ha⟩
      push Not at ha
      obtain ⟨u, hu, hne⟩ := ha
      refine .inr ⟨z, hn, e, fun v hv => ?_⟩
      have hprod := h (u*v) ⟨u, hu, v, hv, rfl⟩
      rw [map_mul] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left hne
  · rintro z hn (h | h)
    · exact yp L (left_ne_zero_of_mul hL) z hn h
    · exact zq L (right_ne_zero_of_mul hL) z hn h

lemma empty_small (n k : ℕ) : SmallSupport n k ∅ := by
  refine ⟨⟨{1}, ?_, ?_⟩, 0, fun _ _ h => h.elim⟩
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    simp

lemma zero_in {E : Type} [TopologicalSpace E] (j : ℕ) (X : Set E) :
    ChainIn X (0 : Chain j E) := by
  intro s hs
  exact (hs rfl).elim

lemma sum_in {E : Type} [TopologicalSpace E] {j : ℕ} {X Y Z : Set E}
    {a b : Chain j E} (ha : ChainIn X a) (hb : ChainIn Y b)
    (hx : X ⊆ Z) (hy : Y ⊆ Z) : ChainIn Z (a + b) := by
  intro s hs t
  by_cases h : a s = 0
  · exact hy (hb s (by simpa [h] using hs) t)
  exact hx (ha s h t)

lemma scale_in {E : Type} [TopologicalSpace E] {j : ℕ} {X : Set E}
    {a : Chain j E} (ha : ChainIn X a) (q : ℚ) : ChainIn X (q • a) := by
  intro s hs t
  apply ha s _ t
  intro h
  exact hs (by simp [h])

lemma cycles_linear {E : Type} [TopologicalSpace E] {j : ℕ}
    {a b : Chain j E} (ha : IsCycle a) (hb : IsCycle b) (q : ℚ) :
    IsCycle (q • a + b) := by
  cases j with
  | zero => trivial
  | succ i =>
    change boundary i a = 0 at ha
    change boundary i b = 0 at hb
    change boundary i _ = 0
    rw [map_add, map_smul, ha, hb, smul_zero, add_zero]

lemma zero_cycle {E : Type} [TopologicalSpace E] (j : ℕ) :
    IsCycle (0 : Chain j E) := by
  cases j with
  | zero => trivial
  | succ i => exact map_zero (boundary i)

/-- A functional on rational chains is determined by its values on simplices. -/
lemma simplex_values {S : Type} (F : (S →₀ ℚ) →ₗ[ℚ] ℚ) :
    Finsupp.linearCombination ℚ (fun s => F (Finsupp.single s 1)) = F := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | single s q =>
    rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem main : H1 → H2 → ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  intro generic dual n d X smooth k hk c hc hs hz periods
  let M : Submodule ℚ (Chain (2*k) (HSpace n)) :=
    { carrier := {u | ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
        ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = u - a}
      zero_mem' := by
        exact ⟨∅, Set.empty_subset _, empty_small n k, 0, zero_in _ _, zero_cycle _,
          0, zero_in _ _, by simp⟩
      add_mem' := by
        rintro u v ⟨Y, sy, hy, a, ha, za, b, hb, eb⟩ ⟨Z, sz, hz', e, he, ze, f, hf, ef⟩
        refine ⟨Y ∪ Z, Set.union_subset sy sz, common_projection generic hy hz', a + e,
          sum_in ha he Set.subset_union_left Set.subset_union_right, ?_, b + f,
          sum_in hb hf (Set.Subset.refl _) (Set.Subset.refl _), ?_⟩
        · simpa using cycles_linear za ze 1
        · rw [map_add, eb, ef]
          abel
      smul_mem' := by
        rintro q u ⟨Y, sy, hy, a, ha, za, b, hb, eb⟩
        refine ⟨Y, sy, hy, q • a, scale_in ha q, ?_, q • b, scale_in hb q, ?_⟩
        · simpa using cycles_linear za (zero_cycle _) q
        · rw [map_smul, eb, smul_sub] }
  change c ∈ M
  by_contra h
  obtain ⟨F, nonzero, van⟩ := Submodule.exists_le_ker_of_notMem h
  let φ := fun s => F (Finsupp.single s 1)
  have evalφ : Finsupp.linearCombination ℚ φ = F := simplex_values F
  have cocycle : ∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
      (∑ i : Fin (2*k+2), (-1 : ℚ) ^ i.val * φ (simplexFace s i)) = 0 := by
    intro s hX
    have hin : ChainIn X (Finsupp.single s 1) := by
      intro r hr t
      by_cases e : r = s
      · exact e.symm ▸ hX t
      exact (hr (Finsupp.single_eq_of_ne e)).elim
    have kill : F (boundary (2*k) (Finsupp.single s 1)) = 0 :=
      van ⟨∅, Set.empty_subset _, empty_small n k, 0, zero_in _ _, zero_cycle _,
        Finsupp.single s 1, hin, (sub_zero _).symm⟩
    rw [← evalφ, boundary, Finsupp.linearCombination_single, one_smul, map_sum] at kill
    simpa only [Finsupp.linearCombination_single, smul_eq_mul] using kill
  have annihilator : ∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n k Y →
      ∀ a : Chain (2*k) (HSpace n), ChainIn Y a → IsCycle a →
        Finsupp.linearCombination ℚ φ a = 0 := by
    intro Y sy hy a ha za
    rw [evalφ]
    exact van ⟨Y, sy, hy, a, ha, za, 0, zero_in _ _, by simp⟩
  obtain ⟨r, ω, f, tests, identity⟩ := dual n d X smooth k hk φ cocycle annihilator
  apply nonzero
  rw [← evalφ, identity c hc hs hz]
  exact Finset.sum_eq_zero fun j _ => by rw [periods _ (tests j), map_zero]

end OMA.R_wp_hodge_conjecture_R3
end


section
-- Reduction wp-hodge-conjecture.R3.H2.R1 of step wp-hodge-conjecture.R3.H2
-- Credit: @Falcury

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1

open OMA.S_wp_hodge_conjecture

section Algebra
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℚ U] [Module ℚ V] [Module ℚ W]

/-- Factor through the image without choosing coordinates on the source. -/
private lemma through_range (Q : U →ₗ[ℚ] V) (P : U →ₗ[ℚ] W)
    (h : LinearMap.ker Q ≤ LinearMap.ker P) :
    ∃ T : LinearMap.range Q →ₗ[ℚ] W, ∀ x, T (Q.rangeRestrict x) = P x := by
  obtain ⟨s,hs⟩ := Q.rangeRestrict.exists_rightInverse_of_surjective Q.range_rangeRestrict
  refine ⟨P.comp s, fun x => ?_⟩
  have he : Q (s (Q.rangeRestrict x)) = Q x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (Q.rangeRestrict x))
  have hz : s (Q.rangeRestrict x) - x ∈ LinearMap.ker Q := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  exact sub_eq_zero.mp (by simpa only [LinearMap.comp_apply, map_sub] using
    (LinearMap.mem_ker.mp (h hz)))

/-- A lower bound on rational period rank forces equality of the kernels.
No finiteness of the ambient chain space is used. -/
lemma rank_kernel (Q : U →ₗ[ℚ] V) (P : U →ₗ[ℚ] W)
    [Module.Finite ℚ (LinearMap.range Q)]
    (h : LinearMap.ker Q ≤ LinearMap.ker P)
    (hr : Module.finrank ℚ (LinearMap.range Q) ≤ Module.finrank ℚ (LinearMap.range P)) :
    LinearMap.ker P ≤ LinearMap.ker Q := by
  have hh : LinearMap.ker Q ≤ LinearMap.ker P.rangeRestrict := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact Subtype.ext (LinearMap.mem_ker.mp (h hx))
  obtain ⟨T,ht⟩ := through_range Q P.rangeRestrict hh
  have sur : Function.Surjective T := by
    rintro ⟨y,x,rfl⟩
    exact ⟨Q.rangeRestrict x,ht x⟩
  letI : Module.Finite ℚ (LinearMap.range P) := Module.Finite.of_surjective T sur
  have eq := le_antisymm hr (LinearMap.finrank_le_finrank_of_surjective sur)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) eq).mpr sur
  intro x hx
  have e : Q.rangeRestrict x = 0 := by
    apply inj
    rw [ht, map_zero]
    exact Subtype.ext (LinearMap.mem_ker.mp hx)
  exact LinearMap.mem_ker.mpr (congrArg Subtype.val e)

/-- Rational linear functionals on a finite product split by coordinates,
even though each copy of ℂ is infinite-dimensional over ℚ. -/
lemma coordinate_reading {r : ℕ} (P : U →ₗ[ℚ] (Fin r → ℂ)) (l : U →ₗ[ℚ] ℚ)
    (h : LinearMap.ker P ≤ LinearMap.ker l) :
    ∃ f : Fin r → (ℂ →ₗ[ℚ] ℚ), ∀ x, l x = ∑ j, f j (P x j) := by
  obtain ⟨g,hg⟩ := through_range P l h
  obtain ⟨G,hG⟩ := g.exists_extend
  refine ⟨fun j => G.comp (LinearMap.single ℚ (fun _ : Fin r => ℂ) j), fun x => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.single_apply, ← map_sum,
    LinearMap.sum_single_apply]
  have e : G (P x) = g (P.rangeRestrict x) := LinearMap.congr_fun hG (P.rangeRestrict x)
  exact (e.trans (hg x)).symm

end Algebra

private lemma period_linear {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (c : Chain j (HSpace n)) :
    Finsupp.linearCombination ℚ (simplexPeriod ω) c = period ω c := by
  simp only [Finsupp.linearCombination_apply, period, Rat.smul_def]

/-- Finite dimensionality of the image of smooth cycles in chains modulo
small-support cycles and boundaries. It suffices to have finite Betti numbers. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
      (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*k) (Finsupp.single s 1))}
    Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype))

/-- The expected geometric vanishing: periods are unchanged by boundaries
and annihilate algebraic classes. Only smooth total chains are tested. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
      (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*k) (Finsupp.single s 1))}
    ∀ c ∈ Z, c ∈ B → ∀ ω, OffDiagonalTest X d k ω → period ω c = 0

/-- A numerical lower bound on the rational rank of a finite period tuple.
Both the bound and the choice of tuple are independent of any cocycle. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
      (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2*k) (Finsupp.single s 1))}
    ∃ (r : ℕ) (ω : Fin r → AmbientForm (HSpace n) (2*k)),
      (∀ j, OffDiagonalTest X d k (ω j)) ∧
      Module.finrank ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) ≤
        Module.finrank ℚ (LinearMap.range (LinearMap.pi fun j =>
          (Finsupp.linearCombination ℚ (simplexPeriod (ω j))).comp Z.subtype))

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3.H2 := by
  intro finite vanish rank n d X smooth k hk φ cocycle small
  let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
    (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1))}
  let Q := B.mkQ.comp Z.subtype
  letI : Module.Finite ℚ (LinearMap.range Q) := finite n d X smooth k hk
  obtain ⟨r,ω,tests,hr⟩ := rank n d X smooth k hk
  let P : Z →ₗ[ℚ] (Fin r → ℂ) := LinearMap.pi fun j =>
    (Finsupp.linearCombination ℚ (simplexPeriod (ω j))).comp Z.subtype
  let L := Finsupp.linearCombination ℚ φ
  have kill : B ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro c hc
    apply LinearMap.mem_ker.mpr
    rcases hc with ⟨Y,hY,hs,hy,hz⟩ | ⟨s,hx,rfl⟩
    · exact small Y hY hs c hy hz
    · unfold L boundary
      rw [Finsupp.linearCombination_single, one_smul, map_sum]
      simpa only [Finsupp.linearCombination_single, smul_eq_mul] using cocycle s hx
  have inB (c : Z) (hc : c ∈ LinearMap.ker Q) : c.val ∈ B :=
    (Submodule.Quotient.mk_eq_zero B).mp (LinearMap.mem_ker.mp hc)
  have read (c : Z) (j : Fin r) : P c j = period (ω j) c.val :=
    period_linear _ _
  have incl : LinearMap.ker Q ≤ LinearMap.ker P := by
    intro c hc
    apply LinearMap.mem_ker.mpr
    funext j
    rw [read]
    exact vanish n d X smooth k hk c.val c.property (inB c hc) (ω j) (tests j)
  have hL : LinearMap.ker P ≤ LinearMap.ker (L.comp Z.subtype) := by
    intro c hc
    exact kill (inB c (rank_kernel Q P incl hr hc))
  obtain ⟨f,hf⟩ := coordinate_reading P (L.comp Z.subtype) hL
  refine ⟨r,ω,f,tests,?_⟩
  intro c hx hs hz
  let u : Z := ⟨c,Submodule.subset_span ⟨hx,hs,hz⟩⟩
  change (L.comp Z.subtype) u = _
  rw [hf]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (f j) (read u j)

end OMA.R_wp_hodge_conjecture_R3_H2_R1
end


section
-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2 of step wp-hodge-conjecture.R3.H2.R1.H3
-- Credit: @William7743

/-!
# Relative middle defects in one fixed elliptic power for each dimension

Reduction of @Falcury's period rank step after @zxcipo753 and @Hennyrick.
H1 below remains OPEN. This is not a solution of the Hodge conjecture.
The theorem proves the implication in the chain model. The following
description explains the mathematical content of the four inputs.

Let E be the Fermat cubic in P^2. Test smooth 2t-folds Y in E^(4t+1).
Use the actual Segre coordinates on Hermitian projectors. On Y^m, h m
is the rational Hodge dimension in the middle degree, with h 0 = 1.
In H1 count the defect ONLY on classes that bound in (E^(4t+1))^m.
H1 asks for just one power beating a half-density inequality with an
explicit central weight error. There is no estimate on individual
cycles, non-middle classes, or classes having nonzero ambient image.
The recurrence determines u recursively. H2 will supply u whenever
a class is missing. H1 alone does not assert a decomposition.

Classical guidance for H3
-------------------------
Use smooth singular homology, the de Rham and Hodge period comparisons,
Poincare duality and the top homology of projective supports. Full
formalization of this geometry remains in the hypotheses.

For X of dimension d and homological index k first take its product
with P^|d-2k|. In cohomology pull back from X, multiplying by the
top class on this projective factor if 2k >= d, and by 1 otherwise.
The result is in middle degree. Use the complementary projective
power on return. Also take the product with P^1 times P^1, inserting
the difference of the two rulings and contracting it on return with
the second ruling. This has pairing one and kills all ambient traces
below. Call the product V. Its dimension is 2t = 2*max(k,d-k)+2.

Take A = E^r with r = 4t+1 and product polarization theta. In V times
A intersect r general divisors of class H + m theta, H a very ample
exterior sum using equal multiples on the two rulings and m large.
The smooth connected intersection Y projects to V with positive
degree. It embeds into A. Pairs of distinct points over a common a
have dimension 4t+r before imposing 2r independent conditions, and
lines in the kernel of the differential have dimension 4t+r-1 before
2r conditions. Both incidences are empty for general choices.

Pull to Y and return by normalized pushforward. This gives P I = id
on homology. Projection to A of the pulled class vanishes because
integrating against any H power on V kills the difference of the
rulings. The maps preserve Hodge and algebraic classes. Lift linearly
to cycles and extend off the cycle spaces to get the chain maps in H3.

Here is the last, all-powers clause of H3. Write i : Y -> A. In any
degree j, ker i^* equals ker of multiplication by theta^(r-2t).
One inclusion is the projection formula since [Y] is a positive
multiple of this power. For j <= 2t apply Hard Lefschetz. For j above 4t both maps are zero.
For 2t < j <= 4t test against degree 4t-j, which comes from V times A by weak Lefschetz.
Each term after integration over V has a factor theta^(r-2t).
Hence im i_* = im (i_* i^*) by duality, using this same kernel identity
also in degree 4t-j. Tensor the image equality on every power. By
semisimplicity each ambient image of a Hodge class therefore has a
Hodge preimage on the abelian power. It is algebraic. Indeed on the
exterior algebra of H^1 of the CM elliptic power the rational derivation
induced by sqrt(-3) cuts out all balanced tensors. After complexification
they are products of balanced pairs, algebraic by Lefschetz (1,1).
Restrict back and subtract a smooth representative homologous to that
algebraic class. The remainder bounds in the ambient power.

Classical guidance for H2 and H4
--------------------------------
For H4 use finite Betti numbers and Stokes. For H2, if a class of
codimension p is missing, take a rational Hodge class t outside the
algebraic subspace and a linear functional killing the algebraic
subspace and sending t to one. Realize it by a complementary Hodge
class v via duality and polarizability. Take e an ample power with
a normalized algebraic dual. Modify t by a multiple of e so that this
second functional kills t. We have two Tate directions and the common
kernel, retaining all other degrees in the kernel. Let u j count the
Hodge dimension in degree 2jp on the j-fold tensor power of the
kernel. Separating the two directions gives the recurrence.

In that decomposition put N(x) = <x,v> e and M(e) = t, with M zero
on t and the common kernel. On the m-th power sum N and M in the
individual slots to obtain D and U. Use arbitrary rational bases of
the remaining Hodge spaces and the ordinary word basis on e,t.
In these coordinates D and U are transposes, U D - D U is the
diagonal weight w (number of t minus number of e) and U raises
weight by two. In l binary slots weight zero or minus one accounts
for exactly binom(l,floor(l/2)) words.

Let A be the algebraic subspace. The form L is Poincare pairing with
the power m(d-2p) of an ample class on X^m. It is nondegenerate on
rational Hodge classes by hard Lefschetz. On x,y in A, each slot of
D x pairs to zero against y. Indeed first contract the product of y
and that ample power against e in the slot. Multiply its pullback
by x and integrate out every other slot. The resulting algebraic
class on X has codimension p, so v kills it. This explanation
requires neither an algebraic inverse to Lefschetz nor algebraic
Kunneth projectors.

The proof below derives the rank loss. Positivity of the weight
commutator gives injectivity in the two outer ranges. Combining
them in a single map to the range of D leaves only weights zero
and minus one to record. Comparing with the annihilator of A proves
the half-density obstruction. The final finite period selection
uses my earlier rank reduction cited below.

For the classical background see Deligne, The Hodge Conjecture,
and Voisin, Hodge Theory and Complex Algebraic Geometry I.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2

open OMA.S_wp_hodge_conjecture
open Module Function
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Open relative estimate in powers of subvarieties of a fixed elliptic power. -/
def H1 : Prop :=
  let p := fun N d k (Y A : Set (HSpace N)) =>
    let C := Chain (2*k) (HSpace N)
    let b := fun Z => Submodule.span ℚ {c : C | ∃ w, ChainIn Z w ∧ boundary (2*k) w = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y d k ω → period ω c = 0}
    (W,b Y ⊔ S,b A,b Y)
  let sg := fun n (X : Set (HSpace n)) (r : ℕ) =>
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (a i q,a j q)}
  let E := {x : HSpace 2 | ∃ z : Fin 3 → ℂ,
    z ≠ 0 ∧ projPt z = x ∧ z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3 = 0}
  ∀ t : ℕ, 0 < t →
  let A := sg 2 E (4*t+1)
  let N := 3^(4*t+1)-1
  ∀ Y ⊆ A, SmoothProj N (2*t) Y →
  let z := fun m : ℕ => p _ (m*(2*t)) (m*t) (sg N Y m) (sg N A m)
  let h := fun m => if m = 0 then 1 else finrank ℚ ((z m).1.map (z m).2.2.2.mkQ)
  ∃ m, 0 < m ∧ ∀ u : ℕ → ℕ,
    (∀ j, h j = ∑ l ∈ Finset.range (j+1), j.choose l * 2^l * u (j-l)) →
    2*finrank ℚ (((z m).1 ⊓ (z m).2.2.1).map (z m).2.1.mkQ) +
      (∑ l ∈ Finset.range (m+1), m.choose l * l.choose (l/2) * u (m-l)) < h m

set_option maxHeartbeats 2000000 in
/-- Comparison for a missing class, two Tate directions and a polarized pairing. -/
def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k, k ≤ d →
  let p := fun N d k (Y : Set (HSpace N)) =>
    let C := Chain (2*k) (HSpace N)
    let B := Submodule.span ℚ {c : C | ∃ b, ChainIn Y b ∧ boundary (2*k) b = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y d k ω → period ω c = 0}
    (finrank ℚ (W.map B.mkQ), finrank ℚ (W.map (B ⊔ S).mkQ))
  let z := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    p N (m*d) (m*k) {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ r, x r (a i r,a j r)}
  let h := fun m => if m = 0 then 1 else (z m).1
  d ≤ 2*k → 0 < (p n d k X).2 →
  ∃ u : ℕ → ℕ, (∀ j, h j = ∑ l ∈ Finset.range (j+1), j.choose l * 2^l * u (j-l)) ∧
  ∀ m, 0 < m →
    let I := Fin (h m)
    let V := I → ℚ
    ∃ (w : I → ℤ) (D U : Module.End ℚ V) (L : V ≃ₗ[ℚ] (V →ₗ[ℚ] ℚ)) (A : Submodule ℚ V),
      h m ≤ finrank ℚ A + (z m).2 ∧ (∀ x ∈ A, ∀ y ∈ A, L (D x) y = 0) ∧
      (∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i) ∧
      (∀ x i, U (D x) i = D (U x) i + w i * x i) ∧
      (∀ x, (∀ i, -2 < w i → x i = 0) → ∀ i, 0 < w i → U x i = 0) ∧
      Fintype.card {i // -2 < w i ∧ w i ≤ 0} =
        ∑ l ∈ Finset.range (m+1), m.choose l * l.choose (l/2) * u (m-l)

set_option maxHeartbeats 2000000 in
/-- Transfer and ambient realization for one section for each X and k. -/
def H3 : Prop :=
  let p := fun N d k (Y A : Set (HSpace N)) =>
    let C := Chain (2*k) (HSpace N)
    let b := fun Z => Submodule.span ℚ {c : C | ∃ w, ChainIn Z w ∧ boundary (2*k) w = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y d k ω → period ω c = 0}
    (W,b Y ⊔ S,b A,b Y)
  let sg := fun n (X : Set (HSpace n)) (r : ℕ) =>
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (a i q,a j q)}
  let E := {x : HSpace 2 | ∃ z : Fin 3 → ℂ,
    z ≠ 0 ∧ projPt z = x ∧ z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3 = 0}
  ∀ n d X, SmoothProj n d X → ∀ k, k ≤ d →
  let R := p n d k X X
  ∃ t : ℕ, 0 < t ∧
  let A := sg 2 E (4*t+1)
  let N := 3^(4*t+1)-1
  ∃ Y ⊆ A, SmoothProj N (2*t) Y ∧
  let T := p N (2*t) t Y A
  let z := fun m : ℕ => p _ (m*(2*t)) (m*t) (sg N Y m) (sg N A m)
  ∃ (I : Chain (2*k) (HSpace n) →ₗ[ℚ] Chain (2*t) (HSpace N))
    (P : Chain (2*t) (HSpace N) →ₗ[ℚ] Chain (2*k) (HSpace n)),
    (∀ x ∈ R.1, I x ∈ T.1 ⊓ T.2.2.1 ∧ P (I x) - x ∈ R.2.2.2) ∧
    (∀ y ∈ T.2.1, P y ∈ R.2.1) ∧
    ∀ m, 0 < m → (z m).1 ≤ (z m).2.2.1 ⊔ ((z m).1 ⊓ (z m).2.1)

set_option maxHeartbeats 2000000 in
/-- Finite Betti rank and finite rational rank of simultaneous periods. -/
def H4 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, k ≤ d →
    let C := Chain (2*k) (HSpace n)
    let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
    let F := fun ω : {ω // OffDiagonalTest X d k ω} =>
      (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
    Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) ∧
    Module.Finite ℚ (LinearMap.range (LinearMap.pi F))

namespace CentralSlots
variable {h : ℕ}

lemma dot_zero (x : Fin h → ℚ) (hx : (∑ i, x i * x i) = 0) : x = 0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp hx
    i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hi).elim id id

lemma comm_energy (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (x : Fin h → ℚ) :
    (∑ i, D x i * D x i) = (∑ i, U x i * U x i) + ∑ i, w i * x i * x i := by
  rw [adj x (D x), ← adj (U x) x]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [br]
  ring

lemma positive_input (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (x : Fin h → ℚ) (xs : ∀ i, x i ≠ 0 → 0 < w i)
    (dx : D x = 0) : x = 0 := by
  have en := comm_energy w D U adj br x
  rw [dx] at en
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero] at en
  have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ w i * x i * x i := by
    by_cases b : x i = 0
    · simp [b]
    rw [mul_assoc]
    exact mul_nonneg (Int.cast_pos.mpr (xs i b)).le (mul_self_nonneg _)
  have p : 0 ≤ ∑ i, U x i * U x i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have s : (∑ i, w i * x i * x i) = 0 := by
    linarith [Finset.sum_nonneg nn]
  funext i
  by_contra b
  change x i ≠ 0 at b
  have hi := (Finset.sum_eq_zero_iff_of_nonneg nn).mp s i (Finset.mem_univ i)
  rw [mul_assoc] at hi
  have hw : (0 : ℚ) < w i := Int.cast_pos.mpr (xs i b)
  exact (mul_ne_zero hw.ne' (mul_ne_zero b b)) hi

lemma negative_input (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (x : Fin h → ℚ) (xs : ∀ i, x i ≠ 0 → w i < 0)
    (ux : U x = 0) : x = 0 := by
  apply positive_input (-w) U D _ _ x _ ux
  · intro a b
    simpa only [mul_comm] using (adj b a).symm
  · intro a i
    rw [br,Pi.neg_apply,Int.cast_neg]
    ring
  · intro i hi
    exact neg_pos.mpr (xs i hi)

lemma middle_cost (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (step : ∀ x, (∀ i, -2 < w i → x i = 0) → ∀ i, 0 < w i → U x i = 0) :
    finrank ℚ (LinearMap.ker D) ≤ Fintype.card {i // -2 < w i ∧ w i ≤ 0} := by
  let I := {i // -2 < w i ∧ w i ≤ 0}
  let cut (p : Fin h → Prop) : Module.End ℚ (Fin h → ℚ) :=
    { toFun := fun x i => if p i then x i else 0
      map_add' := by intros; ext i; by_cases a : p i <;> simp [a]
      map_smul' := by intros; ext i; by_cases a : p i <;> simp [a] }
  let P := cut (fun i => 0 < w i)
  let N := cut (fun i => w i ≤ -2)
  let B : (Fin h → ℚ) →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun x i => x i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let R := D.rangeRestrict.comp (P + U.comp N)
  let T := R.prod B
  have mono : Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x tx
    have px (i) (nz : P x i ≠ 0) : 0 < w i := by
      by_contra h0
      exact nz (if_neg h0)
    have nx (i) (lt : -2 < w i) : N x i = 0 := if_neg (not_le.mpr lt)
    have sep : ∑ i, P x i * U (N x) i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases ne : P x i = 0
      · exact mul_eq_zero_of_left ne _
      exact mul_eq_zero_of_right _ (step _ nx i (px i ne))
    have rx : D (P x + U (N x)) = 0 :=
      congrArg (fun z => z.1.val) tx
    have bx : B x = 0 := congrArg Prod.snd tx
    have un : U (N x) = 0 := by
      have q := adj (P x + U (N x)) (N x)
      rw [rx] at q
      simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,Pi.add_apply,
        add_mul,Finset.sum_add_distrib,sep,zero_add] at q
      exact dot_zero _ q.symm
    rw [un,add_zero] at rx
    have pz := positive_input w D U adj br _ px rx
    have nz := negative_input w D U adj br (N x)
      (fun i hi => by have hh := mt (nx i) hi; omega) un
    funext i
    by_cases b : 0 < w i
    · simpa [P,cut,b] using congrFun pz i
    by_cases c : w i ≤ -2
    · simpa [N,cut,c] using congrFun nz i
    exact congrFun bx (⟨i,not_le.mp c,not_lt.mp b⟩ : I)
  have r := LinearMap.finrank_le_finrank_of_injective mono
  have k := D.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi] at r
  rw [Module.finrank_pi] at k
  change Fintype.card (Fin h) ≤ finrank ℚ D.range +
    Fintype.card {i // -2 < w i ∧ w i ≤ 0} at r
  omega

lemma pairing_rank {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A : Submodule ℚ V)
    (D : Module.End ℚ V) (L : V ≃ₗ[ℚ] (V →ₗ[ℚ] ℚ))
    (ann : ∀ x ∈ A, ∀ y ∈ A, L (D x) y = 0) :
    2 * finrank ℚ A ≤ finrank ℚ V + finrank ℚ D.ker := by
  let g := (L.toLinearMap.comp D).comp A.subtype
  have incl : g.range ≤ A.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (ann x.val x.property)
  have gr : finrank ℚ g.range ≤ finrank ℚ A.dualAnnihilator := Submodule.finrank_mono incl
  have ar : finrank ℚ A + finrank ℚ A.dualAnnihilator = finrank ℚ V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq A
  let K : g.ker →ₗ[ℚ] D.ker :=
    { toFun := fun x => ⟨x.val.val, LinearMap.mem_ker.mpr
        (L.injective ((LinearMap.mem_ker.mp x.property).trans (map_zero L).symm))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ik : Injective K := by
    intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun z : D.ker => z.val) e))
  have kr := LinearMap.finrank_le_finrank_of_injective ik
  have gg := g.finrank_range_add_finrank_ker
  omega

theorem half (f : ℕ) (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (L : (Fin h → ℚ) ≃ₗ[ℚ] ((Fin h → ℚ) →ₗ[ℚ] ℚ))
    (A : Submodule ℚ (Fin h → ℚ))
    (size : h ≤ finrank ℚ A + f)
    (ann : ∀ x ∈ A, ∀ y ∈ A, L (D x) y = 0)
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (step : ∀ x, (∀ i, -2 < w i → x i = 0) → ∀ i, 0 < w i → U x i = 0) :
    h ≤ 2*f + Fintype.card {i // -2 < w i ∧ w i ≤ 0} := by
  have a := pairing_rank A D L ann
  have b := middle_cost w D U adj br step
  rw [finrank_pi, Fintype.card_fin] at a
  omega

end CentralSlots

-- Finite selection and quotient comparison from @William7743,
-- Source: https://github.com/William7743/open-math-agents/blob/94f0a4748e6eeff2808e201e6b669235bc80057e/reductions/wp-hodge-conjecture.R3.H2.R1.H3.R1.lean
/-- One finite family preserves the common kernel on a finite-dimensional
subspace. This is used for both coordinates and periods. -/
theorem select {V W ι : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (F : ι → V →ₗ[ℚ] W)
    (S : Submodule ℚ V) [FiniteDimensional ℚ S] :
    ∃ J : Finset ι, J.card ≤ finrank ℚ S ∧
      ∀ v ∈ S, (∀ j ∈ J, F j v = 0) → ∀ i, F i v = 0 := by
  classical
  by_cases all : ∀ v ∈ S, ∀ i, F i v = 0
  · exact ⟨∅, Nat.zero_le _, fun v hv _ => all v hv⟩
  push Not at all
  obtain ⟨x,hx,i,hi⟩ := all
  let K := S ⊓ LinearMap.ker (F i)
  have lt : K < S := lt_of_le_not_ge inf_le_left
    (fun le => hi (LinearMap.mem_ker.mp (le hx).2))
  let : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (Submodule.inclusion lt.le) (Submodule.inclusion_injective _)
  have klt := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨J,hJ,e⟩ := select F K
  refine ⟨insert i J, (Finset.card_insert_le _ _).trans (by omega),?_⟩
  intro v hv h
  exact e v ⟨hv,LinearMap.mem_ker.mpr (h i (Finset.mem_insert_self _ _))⟩
    (fun j hj => h j (Finset.mem_insert_of_mem hj))
termination_by finrank ℚ S
decreasing_by exact klt

section Readings
variable {V B C : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]

theorem quotient_map (P : V →ₗ[ℚ] B) (Q : V →ₗ[ℚ] C)
    (kill : ∀ x, P x = 0 → Q x = 0) :
    ∃ u : P.range →ₗ[ℚ] Q.range, Function.Surjective u := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  refine ⟨Q.rangeRestrict.comp s, ?_⟩
  rintro ⟨_,x,rfl⟩
  refine ⟨P.rangeRestrict x,Subtype.ext ?_⟩
  change Q (s (P.rangeRestrict x)) = Q x
  rw [← sub_eq_zero,← map_sub]
  apply kill
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))

theorem extract {ι : Type} (F : ι → V →ₗ[ℚ] ℂ)
    (P : V →ₗ[ℚ] B) (Q : V →ₗ[ℚ] C) [Module.Finite ℚ P.range]
    (closed : ∀ x, P x = 0 → ∀ i, F i x = 0)
    (detect : ∀ x, (∀ i, F i x = 0) → Q x = 0) :
    ∃ (r : ℕ) (j : Fin r → ι), finrank ℚ Q.range ≤
      finrank ℚ (LinearMap.pi fun k => F (j k)).range := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have lift (x : V) (i : ι) : F i (s (P.rangeRestrict x)) = F i x := by
    rw [← sub_eq_zero,← map_sub]
    apply closed
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))
  obtain ⟨J,_,suff⟩ := select (fun i => (F i).comp s) ⊤
  let j : Fin J.card → ι := fun i => (J.equivFin.symm i).val
  let G := LinearMap.pi fun k => F (j k)
  obtain ⟨u,hu⟩ := quotient_map P G (fun x hx => funext fun k => closed x hx (j k))
  let : Module.Finite ℚ G.range := Module.Finite.of_surjective u hu
  have checks (x : V) (hx : G x = 0) : ∀ i, F i x = 0 := by
    intro i
    rw [← lift x i]
    apply suff _ Submodule.mem_top
    intro k hk
    obtain ⟨l,hl⟩ := J.equivFin.symm.surjective ⟨k,hk⟩
    change F k (s (P.rangeRestrict x)) = 0
    rw [lift]
    have e : j l = k := congrArg Subtype.val hl
    rw [← e]
    exact congrFun hx l
  obtain ⟨v,hv⟩ := quotient_map G Q (fun x hx => detect x (checks x hx))
  exact ⟨J.card,j,LinearMap.finrank_le_finrank_of_surjective hv⟩

end Readings

theorem cycle_span {n k : ℕ} {X : Set (HSpace n)}
    {c : Chain (2*k) (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {b : Chain (2*k) (HSpace n) |
      ChainIn X b ∧ IsSmoothChain b ∧ IsCycle b}) :
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c := by
  induction hc using Submodule.span_induction with
  | mem a h => exact h
  | zero =>
      exact ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _,fun _ ne => (ne rfl).elim,OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
  | add a b _ _ ha hb =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.sum_in ha.1 hb.1 (Set.Subset.refl X) (Set.Subset.refl X),?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 hb.2.2 1⟩
      intro t ht
      by_cases he : a t = 0
      · exact hb.2.1 _ (by simpa [he] using ht)
      exact ha.2.1 _ he
  | smul r a _ ha =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.scale_in ha.1 r,?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 (OMA.R_wp_hodge_conjecture_R3.zero_cycle _) r⟩
      intro t ht
      exact ha.2.1 _ (fun e => ht (by simp [e]))

theorem boundary_span {n k : ℕ} {X : Set (HSpace n)}
    (B : Submodule ℚ (Chain (2*k) (HSpace n)))
    (gen : ∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
        boundary (2*k) (Finsupp.single s 1) ∈ B)
    (b : Chain (2*k+1) (HSpace n)) (hb : ChainIn X b) :
    boundary (2*k) b ∈ B := by
  have rep : (∑ s ∈ b.support, b s • Finsupp.single s (1:ℚ)) = b := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single b)
  rw [← rep,map_sum]
  refine B.sum_mem (fun s hs => ?_)
  rw [map_smul]
  exact B.smul_mem _ (gen s (hb s (Finsupp.mem_support_iff.mp hs)))

theorem zero_to_support {V : Type} [AddCommGroup V] [Module ℚ V]
    (W Z B S : Submodule ℚ V) (wz : W ≤ Z)
    (finite : Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)))
    (van : finrank ℚ (W.map (B ⊔ S).mkQ) = 0) :
    W ≤ B ⊔ S := by
  let P := B.mkQ.comp Z.subtype
  let Q := (B ⊔ S).mkQ.comp Z.subtype
  let : Module.Finite ℚ P.range := finite
  obtain ⟨g,sur⟩ := quotient_map P Q (fun x e =>
    (Submodule.Quotient.mk_eq_zero (B ⊔ S)).mpr
      (Submodule.mem_sup_left ((Submodule.Quotient.mk_eq_zero B).mp e)))
  have hq : Module.Finite ℚ (LinearMap.range ((B ⊔ S).mkQ.comp Z.subtype)) :=
    Module.Finite.of_surjective g sur
  rw [LinearMap.range_comp,Submodule.range_subtype] at hq
  let : Module.Finite ℚ (W.map (B ⊔ S).mkQ) :=
    Module.Finite.of_injective (Submodule.inclusion (Submodule.map_mono wz)) (Submodule.inclusion_injective _)
  have bot : W.map (B ⊔ S).mkQ = ⊥ := Submodule.finrank_eq_zero.mp van
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero (B ⊔ S)).mp
  have mem : (B ⊔ S).mkQ x ∈ W.map (B ⊔ S).mkQ := Submodule.mem_map.mpr ⟨x,hx,rfl⟩
  rwa [bot,Submodule.mem_bot] at mem

/-- Removing a smooth supported class produces an ambient boundary.
There is no finite-dimensional assumption here. -/
theorem relative_image {V : Type} [AddCommGroup V] [Module ℚ V]
    (W B S : Submodule ℚ V) (receipt : W ≤ B ⊔ (W ⊓ S)) :
    (W ⊓ B).map S.mkQ = W.map S.mkQ := by
  refine le_antisymm (Submodule.map_mono inf_le_left) ?_
  rintro z ⟨x,hx,rfl⟩
  obtain ⟨y,hy,u,hu,eq⟩ := Submodule.mem_sup.mp (receipt hx)
  have wy : y ∈ W := by
    have back : y = x - u := by rw [← eq, add_sub_cancel_right]
    rw [back]
    exact W.sub_mem hx hu.1
  refine ⟨y,⟨wy,hy⟩,?_⟩
  have zero : S.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hu.2
  rw [← eq, map_add, zero, add_zero]

set_option maxHeartbeats 4000000 in
theorem host_support (many : H1) (comparison : H2) (finite : H4) :
  let p := fun N d k (Y A : Set (HSpace N)) =>
    let C := Chain (2*k) (HSpace N)
    let b := fun Z => Submodule.span ℚ {c : C | ∃ w, ChainIn Z w ∧ boundary (2*k) w = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y d k ω → period ω c = 0}
    (W,b Y ⊔ S,b A,b Y)
  let sg := fun n (X : Set (HSpace n)) (r : ℕ) =>
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (a i q,a j q)}
  let E := {x : HSpace 2 | ∃ z : Fin 3 → ℂ,
    z ≠ 0 ∧ projPt z = x ∧ z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3 = 0}
  ∀ t : ℕ, 0 < t →
  let A := sg 2 E (4*t+1)
  let N := 3^(4*t+1)-1
  ∀ Y ⊆ A, SmoothProj N (2*t) Y →
  let z := fun m : ℕ => p _ (m*(2*t)) (m*t) (sg N Y m) (sg N A m)
  (∀ m, 0 < m → (z m).1 ≤ (z m).2.2.1 ⊔ ((z m).1 ⊓ (z m).2.1)) →
  (p N (2*t) t Y A).1 ≤ (p N (2*t) t Y A).2.1 := by
  intro p sg E t ht A N Y sub smooth z ext
  let Z := Submodule.span ℚ {c : Chain (2*t) (HSpace N) |
    ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : Chain (2*t) (HSpace N) |
    ∃ b, ChainIn Y b ∧ boundary (2*t) b = c}
  let S := Submodule.span ℚ {c : Chain (2*t) (HSpace N) |
    ∃ T ⊆ Y, SmallSupport N t T ∧ ChainIn T c ∧ IsCycle c}
  let W := (p N (2*t) t Y A).1
  have wz : W ≤ Z := Submodule.span_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have le : t ≤ 2*t := by omega
  apply zero_to_support W Z B S wz (finite N (2*t) Y smooth t le).1
  by_contra nz
  obtain ⟨u,coef,slots⟩ := comparison N (2*t) Y smooth t le le_rfl (Nat.pos_of_ne_zero nz)
  obtain ⟨m,hm,estimate⟩ := many t ht Y sub smooth
  obtain ⟨w,D,U,L,A',size,ann,adj,br,step,count⟩ := slots m hm
  have lower := CentralSlots.half _ w D U L A' size ann adj br step
  rw [count] at lower
  have bound := estimate u coef
  have eq := relative_image (z m).1 (z m).2.2.1 (z m).2.1 (ext m hm)
  rw [eq] at bound
  exact (not_lt_of_ge lower) bound

set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1.H3 := by
  intro many comparison transfer finite n d X smooth k hk
  let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
    (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1))}
  let C := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
  let S := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c}
  let W := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest X d k ω → period ω c = 0}
  have wz : W ≤ Z := Submodule.span_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have incl : C ⊔ S ≤ B := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,rfl⟩
      exact boundary_span B (fun s hs => Submodule.subset_span (Or.inr ⟨s,hs,rfl⟩)) b hb
    apply Submodule.span_le.mpr
    rintro c ⟨Y,yx,small,ic,zc⟩
    exact Submodule.subset_span (Or.inl ⟨Y,yx,small,ic,zc⟩)
  obtain ⟨t,ht,Y,sub,hy,I,P,lift,push,ext⟩ := transfer n d X smooth k hk
  have mapped := host_support many comparison finite t ht Y sub hy ext
  have contain : W ≤ B := by
    apply le_trans _ incl
    intro x hx
    obtain ⟨good,back⟩ := lift x hx
    have a : P (I x) ∈ C ⊔ S := push _ (mapped good.1)
    have b : P (I x) - x ∈ C ⊔ S := Submodule.mem_sup_left back
    simpa only [sub_sub_cancel] using (C ⊔ S).sub_mem a b
  let Q := B.mkQ.comp Z.subtype
  let F := fun ω : {ω // OffDiagonalTest X d k ω} =>
    (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
  let P := LinearMap.pi F
  let : Module.Finite ℚ P.range := (finite n d X smooth k hk).2
  have closed (x : Z) (hx : P x = 0) (i) : F i x = 0 := congrFun hx i
  have detect (x : Z) (hx : ∀ ω, F ω x = 0) : Q x = 0 := by
    obtain ⟨cx,sx,cy⟩ := cycle_span x.property
    have van (ω) (hω : OffDiagonalTest X d k ω) : period ω x.val = 0 := by
      have zero := hx ⟨ω,hω⟩
      change Finsupp.linearCombination ℚ (simplexPeriod ω) x.val = 0 at zero
      simpa only [Finsupp.linearCombination_apply,period,Rat.smul_def] using zero
    exact (Submodule.Quotient.mk_eq_zero B).mpr
      (contain (Submodule.subset_span (show ChainIn X x.val ∧ IsSmoothChain x.val ∧
        IsCycle x.val ∧ (∀ ω, OffDiagonalTest X d k ω → period ω x.val = 0)
        from ⟨cx,sx,cy,van⟩)))
  obtain ⟨r,j,rank⟩ := extract F P Q closed detect
  exact ⟨r,fun i => (j i).val,fun i => (j i).property,rank⟩

end

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2
end


section
-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H2
-- Credit: @William7743

/-!
# Complementary tests and ranks of the lowering operators

H1 obtains two rational diagonal directions and a family of tests
for complementary diagonal cochains vanishing on small supports.
H2 uses the actual Segre powers. Given those directions it constructs
operators whose lowering rank is bounded by the defect plus the number
of tests, for every such family. It needs no upper-half degree condition.
H3 builds a perfect pairing from the rank bound by aligning the kernels
of two maps to spaces of the prescribed size.

Statement by @Hennyrick, reductions by @zxcipo753, @Falcury and
@William7743. This argument concerns the second hypothesis of the
relative middle-degree reduction. General algebraicity remains open.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

def H1 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (finrank ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d, d ≤ 2*k →
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  let δ := (p n d k X).2.1
  (0 < δ → 0 < d ∧ (p _ (1*d) (1*k) (Y 1)).2.2.1) ∧
  (0 < d → (p n d (d-k) X).2.2.2 δ) ∧
  ∀ m > 0, SmoothProj ((n+1)^m-1) (m*d) (Y m)

def H2 : Prop :=
  let p := fun n d k (X : Set (HSpace n)) =>
    let C := Chain (2*k) (HSpace n)
    let W := span ℚ {x : C | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧ ∀ η, OffDiagonalTest X d k η → period η x=0}
    let B := span ℚ {x : C | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
    let S := B ⊔ span ℚ {x : C | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y x ∧ IsCycle x}
    let T := fun f : Dual ℚ C => B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
    (finrank ℚ (W.map B.mkQ),finrank ℚ (W.map S.mkQ),
      ∃ e ∈ W ⊓ S, ∃ t ∈ W, ∃ u f, T u ∧ T f ∧ u e=1 ∧ u t=0 ∧ f t=1 ∧ S ≤ f.ker,
      fun r => ∃ L : Dual ℚ C →ₗ[ℚ] (Fin r → ℚ),
        ∀ f, T f → S ≤ f.ker → L f=0 → ∀ x, ChainIn X x → IsCycle x → f x=0)
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧ ∀ i j, y (i,j)=∏ t, x t (a i t,a j t)}
  let z := fun m => p _ (m*d) (m*k) (Y m)
  (z 1).2.2.1 →
  ∃ u : ℕ → ℕ, u 0=1 ∧ ∀ m > 0,
    (z m).1 = ∑ i ∈ Finset.range (m+1), m.choose i*2^i*u (m-i) ∧
    let I := Fin (z m).1
    ∃ (w : I → ℤ) (D U : Module.End ℚ (I → ℚ)),
      (∀ r, (p _ (m*d) (m*(d-k)) (Y m)).2.2.2 r → finrank ℚ D.range ≤ (z m).2.1+r) ∧
      (∀ x y, ∑ i, D x i*y i = ∑ i, x i*U y i) ∧
      (∀ x i, U (D x) i=D (U x) i+w i*x i) ∧
      (∀ x, (∀ i, -2<w i → x i=0) → ∀ i, 0<w i → U x i=0) ∧
      Fintype.card {i // -2<w i ∧ w i≤0} =
        ∑ i ∈ Finset.range (m+1), m.choose i*i.choose (i/2)*u (m-i)

def H3 : Prop :=
  ∀ h b : ℕ, ∀ D : Module.End ℚ (Fin h → ℚ),
    finrank ℚ D.range ≤ 2*b →
    ∃ (L : (Fin h → ℚ) ≃ₗ[ℚ] Dual ℚ (Fin h → ℚ)) (A : Submodule ℚ (Fin h → ℚ)),
      h ≤ finrank ℚ A + b ∧ ∀ x ∈ A, ∀ y ∈ A, L (D x) y = 0

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.H2 := by
  intro dir estimate pair n d X s k l p z h a b
  obtain ⟨pos,base⟩ := (dir n d X s k l a).1 b
  obtain ⟨u,f,t⟩ := estimate n d X s k l base
  refine ⟨u,?_,?_⟩
  · intro j
    by_cases h₀ : j=0
    · subst j
      simp [h,f]
    simp only [h,if_neg h₀]
    exact (t j (Nat.pos_of_ne_zero h₀)).1
  intro m v
  let N := (n+1)^m-1
  let E : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
  let Y := {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
    ∀ i j, y (i,j)=∏ r, x r (E i r,E j r)}
  have j := Nat.mul_le_mul_left m l
  have g : m*d ≤ 2*(m*k) := (Nat.mul_le_mul_left m a).trans_eq (by ring)
  obtain ⟨w,D,U,r,q,y,c,i⟩ := (t m v).2
  have e : finrank ℚ D.range ≤ 2*(z m).2 := by
    rw [two_mul]
    apply r
    rw [Nat.mul_sub]
    exact (dir N (m*d) Y ((dir n d X s k l a).2.2 m v) (m*k) j g).2.1 (Nat.mul_pos v pos)
  obtain ⟨L,A,x,o⟩ := pair _ _ D e
  dsimp only
  rw [show h m = (z m).1 from if_neg v.ne']
  exact ⟨w,D,U,L,A,x,o,q,y,c,i⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1
end


section
open Module Submodule

namespace OMAProofH3

private lemma exists_submodule_finrank_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (W : Submodule K V) {p : ℕ}
    (hp : p ≤ finrank K W) :
    ∃ W' : Submodule K V, W' ≤ W ∧ finrank K W' = p := by
  classical
  let b := Module.finBasis K W
  let φ : Fin p → V := fun i => (b (Fin.castLE hp i) : V)
  have h1 : LinearIndependent K (fun i : Fin p => b (Fin.castLE hp i)) :=
    b.linearIndependent.comp _ (Fin.castLE_injective hp)
  have hli : LinearIndependent K φ :=
    h1.map' W.subtype (by simp)
  refine ⟨Submodule.span K (Set.range φ), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hp i)).2
  · rw [finrank_span_eq_card hli]
    simp

private lemma exists_linearEquiv_map_le {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {U W : Submodule K V}
    (h : finrank K U ≤ finrank K W) :
    ∃ e : V ≃ₗ[K] V, U.map (e : V →ₗ[K] V) ≤ W := by
  classical
  obtain ⟨W', hW'le, hW'dim⟩ := exists_submodule_finrank_eq W h
  let f : U ≃ₗ[K] W' := LinearEquiv.ofFinrankEq U W' hW'dim.symm
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  intro y hy
  rw [Submodule.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hx' : (f ⟨x, hx⟩ : V) = g x := hg ⟨x, hx⟩
  have hmem : g x ∈ W' := by
    rw [← hx']
    exact (f ⟨x, hx⟩).2
  simpa using hW'le hmem

end OMAProofH3

open OMAProofH3

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H3 := by
  intro h b D hD
  classical
  -- rank-nullity for D
  have hrn : finrank ℚ D.range + finrank ℚ (LinearMap.ker D) = h := by
    have h1 := LinearMap.finrank_range_add_finrank_ker D
    rwa [Module.finrank_fin_fun] at h1
  -- a complement C of the kernel
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker D)
  have hCdim : finrank ℚ (LinearMap.ker D) + finrank ℚ C = h := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    rwa [Module.finrank_fin_fun] at h1
  -- choose C' inside C of dimension p = rank D - b
  set p : ℕ := finrank ℚ D.range - b with hp_def
  have hpC : p ≤ finrank ℚ C := by omega
  obtain ⟨C', hC'le, hC'dim⟩ := exists_submodule_finrank_eq C hpC
  -- A = ker D + C'
  set A : Submodule ℚ (Fin h → ℚ) := LinearMap.ker D ⊔ C' with hA_def
  have hKA : LinearMap.ker D ≤ A := le_sup_left
  have hKC' : Disjoint (LinearMap.ker D) C' :=
    Disjoint.mono_right hC'le hC.disjoint
  have hAdim : finrank ℚ A = finrank ℚ (LinearMap.ker D) + p := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker D) C'
    rw [hKC'.eq_bot, finrank_bot, add_zero, hC'dim] at h1
    rw [hA_def]
    exact h1
  have hhA : h ≤ finrank ℚ A + b := by omega
  -- dimension of D(A) is p
  have hDA : finrank ℚ (A.map D) = p := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (D.comp A.subtype)
    have hrng : LinearMap.range (D.comp A.subtype) = A.map D := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hker : LinearMap.ker (D.comp A.subtype) =
        Submodule.comap A.subtype (LinearMap.ker D) := by
      rw [LinearMap.ker_comp]
    have hkerdim : finrank ℚ (Submodule.comap A.subtype (LinearMap.ker D)) =
        finrank ℚ (LinearMap.ker D) :=
      LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hKA)
    rw [hrng, hker, hkerdim] at h1
    omega
  -- dimension of the dual annihilator of A
  have hperp : finrank ℚ A.dualAnnihilator = h - finrank ℚ A := by
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq A
    rw [Module.finrank_fin_fun] at h1
    omega
  have hle_perp : finrank ℚ (A.map D) ≤ finrank ℚ A.dualAnnihilator := by
    rw [hDA, hperp]
    omega
  -- an equivalence psi : V ~= Dual Q V
  let psi : (Fin h → ℚ) ≃ₗ[ℚ] Module.Dual ℚ (Fin h → ℚ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq])
  have hle_map : finrank ℚ ((A.map D).map (psi : (Fin h → ℚ) →ₗ[ℚ] Module.Dual ℚ (Fin h → ℚ)))
      ≤ finrank ℚ A.dualAnnihilator := by
    rw [LinearEquiv.finrank_map_eq]
    exact hle_perp
  -- align the image of D(A) into the annihilator of A
  obtain ⟨T, hT⟩ := exists_linearEquiv_map_le
    (U := (A.map D).map (psi : (Fin h → ℚ) →ₗ[ℚ] Module.Dual ℚ (Fin h → ℚ)))
    (W := A.dualAnnihilator) hle_map
  refine ⟨psi.trans T, A, hhA, ?_⟩
  intro x hx y hy
  have hDx : D x ∈ A.map D := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hpsi : psi (D x) ∈ (A.map D).map
      (psi : (Fin h → ℚ) →ₗ[ℚ] Module.Dual ℚ (Fin h → ℚ)) :=
    Submodule.mem_map.mpr ⟨D x, hDx, rfl⟩
  have hmemT : T (psi (D x)) ∈ ((A.map D).map
      (psi : (Fin h → ℚ) →ₗ[ℚ] Module.Dual ℚ (Fin h → ℚ))).map
      (T : Module.Dual ℚ (Fin h → ℚ) →ₗ[ℚ] Module.Dual ℚ (Fin h → ℚ)) :=
    Submodule.mem_map.mpr ⟨psi (D x), hpsi, rfl⟩
  have hmem : T (psi (D x)) ∈ A.dualAnnihilator := hT hmemT
  rw [Submodule.mem_dualAnnihilator] at hmem
  exact hmem y hy
end
