module

public import Mathlib

@[expose] public section

/-!
# L6g: towards the truncated explicit formula for `ψ`

The target of `L6e_theta_rate.lean` is the named predicate

```
ExplicitFormulaBound : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → ∃ S : Finset ℂ,
    (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T) ∧
    (∑ ρ ∈ S, (1 : ℝ) / ‖ρ‖) ≤ B * (Real.log (T + 2)) ^ 2 ∧
    |Chebyshev.psi x - x| ≤ A * (x * (Real.log (x * T)) ^ 2 / T
      + ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖)
```

## What is proved here (all unconditional, no `sorry`)

* `zeroBox_finite` / `zeroFinset`: for every `T` the zeros of `ζ` in the critical strip with
  `|Im ρ| ≤ T` form a finite set (from Mathlib's discreteness of the zero set,
  `IsCompact.inter_riemannZetaZeros_finite`).  This is the "the set `S` exists" half of
  `ExplicitFormulaBound`, with no control on its size.
* `ExplicitFormulaBound` (restated in this file), `ZeroCountBound`, `HarmonicZeroBound`,
  `PerronTruncationBound`: the three analytic inputs, stated separately.
* `explicitFormulaBound_of_perron_harmonic`: `PerronTruncationBound → HarmonicZeroBound →
  ExplicitFormulaBound` (gluing: the harmonic bound applies to the zero set produced by the
  Perron truncation).
* `harmonicZeroBound_of_finsetSum`: a harmonic bound on the full zero set `zeroFinset T`
  implies the harmonic bound for every admissible `Finset` of zeros.
* `harmonicFinsetSum_of_zeroCount` and `harmonicZeroBound_of_zeroCount`: the classical dyadic
  reduction `N(T) = O(T log T) → ∑_{|γ| ≤ T} 1/|ρ| ≪ (log T)^2`, proved here in full.
  Zeros with `|Im ρ| ≤ 1` contribute a fixed finite sum `K`; zeros with `|Im ρ| > 1` are
  grouped in dyadic bands `(2^j, 2^{j+1}]` (`j < J`, `2^{J-1} ≤ T < 2^J`), where
  `∑_{band j} 1/‖ρ‖ ≤ #band j · 2^{-j} ≤ 2 C log(2^{j+1} + 2) ≤ 2 C (j + 2)`,
  and `∑_{j < J} (j + 2) ≤ (J + 2)^2 ≤ 25 (log(T + 2))^2`.

## The missing step (named)

Two independent analytic inputs are not proved here:

1. `ZeroCountBound`: `N(T) ≤ C T log(T + 2)` for the number of zeros with `0 < Re ρ < 1`,
   `|Im ρ| ≤ T` (Jensen's formula / the argument principle applied to the completed zeta
   function, using its order-1 growth and the functional equation; Mathlib has
   `Complex.jensen` but not the functional equation of `ζ`).
2. `PerronTruncationBound`: the truncated explicit formula
   `|ψ x - x| ≤ A (x (log xT)^2 / T + ∑_{ρ ∈ S} x^{Re ρ}/‖ρ‖)` from Perron's formula
   `ψ x = (1/2πi) ∫_{c-iT}^{c+iT} (-ζ'/ζ)(s) x^s/s ds`, shifting the contour to
   `Re s = -∞` (or `1/2`), picking up the pole at `s = 1` and the zeros `ρ` as residues
   `-x^ρ/ρ`, and bounding the horizontal/left-hand parts by `O(x log^2(xT)/T)`.

Everything in `ExplicitFormulaBound` except these two inputs is proved below.
-/

open Complex Filter Topology
open scoped BigOperators

namespace Erdos950L6g

noncomputable section

/-- The zeros of `ζ` in the critical strip with `|Im ρ| ≤ T`. -/
def zeroBox (T : ℝ) : Set ℂ :=
  {ρ : ℂ | riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

lemma re_lt_one_of_riemannZeta_eq_zero {ρ : ℂ} (hzero : riemannZeta ρ = 0)
    (hne : ρ ≠ 1) : ρ.re < 1 := by
  by_contra h
  push_neg at h
  exact (riemannZeta_ne_zero_of_one_le_re h) hzero

lemma zeroBox_finite (T : ℝ) : (zeroBox T).Finite := by
  have hsub : zeroBox T ⊆ Metric.closedBall (0 : ℂ) (T + 1) ∩ riemannZetaZeros := by
    intro ρ hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := hρ
    refine ⟨?_, h1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm := Complex.norm_le_abs_re_add_abs_im ρ
    have hre : |ρ.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have him : |ρ.im| ≤ T := h5
    linarith [norm_nonneg ρ]
  exact (isCompact_closedBall (0 : ℂ) (T + 1)).inter_riemannZetaZeros_finite.subset hsub

/-- The finite set of zeros of `ζ` in the critical strip with `|Im ρ| ≤ T`. -/
noncomputable def zeroFinset (T : ℝ) : Finset ℂ := (zeroBox_finite T).toFinset

lemma mem_zeroFinset {T : ℝ} {ρ : ℂ} :
    ρ ∈ zeroFinset T ↔ riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
  simp [zeroFinset, Set.Finite.mem_toFinset, zeroBox]

/-- The target predicate of `L6e_theta_rate.lean`. -/
def ExplicitFormulaBound : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → ∃ S : Finset ℂ,
    (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T) ∧
    (∑ ρ ∈ S, (1 : ℝ) / ‖ρ‖) ≤ B * (Real.log (T + 2)) ^ 2 ∧
    |Chebyshev.psi x - x| ≤ A * (x * (Real.log (x * T)) ^ 2 / T
      + ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖)

/-- `N(T) = O(T log T)` for the zeros in the critical strip. -/
def ZeroCountBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ((zeroFinset T).card : ℝ) ≤ C * T * Real.log (T + 2)

/-- The harmonic zero-count bound, uniformly for every finite set of zeros in the strip. -/
def HarmonicZeroBound : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 2 ≤ T → ∀ S : Finset ℂ,
    (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T) →
    ∑ ρ ∈ S, (1 : ℝ) / ‖ρ‖ ≤ B * (Real.log (T + 2)) ^ 2

/-- The truncated explicit formula for `ψ` (Perron's formula plus contour shift and
truncation), without the harmonic bound on the zero set. -/
def PerronTruncationBound : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → ∃ S : Finset ℂ,
    (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T) ∧
    |Chebyshev.psi x - x| ≤ A * (x * (Real.log (x * T)) ^ 2 / T
      + ∑ ρ ∈ S, Real.rpow x ρ.re / ‖ρ‖)

/-- Gluing step: Perron truncation plus the uniform harmonic zero bound give
`ExplicitFormulaBound`. -/
theorem explicitFormulaBound_of_perron_harmonic
    (hper : PerronTruncationBound) (hharm : HarmonicZeroBound) : ExplicitFormulaBound := by
  obtain ⟨A, hA, hper'⟩ := hper
  obtain ⟨B, hB, hharm'⟩ := hharm
  refine ⟨A, B, hA, hB, ?_⟩
  intro x T hx hT
  obtain ⟨S, hS, hpsi⟩ := hper' x T hx hT
  exact ⟨S, hS, hharm' T hT S hS, hpsi⟩

/-- A harmonic bound on the full zero set `zeroFinset T` implies the uniform harmonic
bound for every admissible finite set of zeros. -/
theorem harmonicZeroBound_of_finsetSum
    (h : ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ zeroFinset T, (1 : ℝ) / ‖ρ‖ ≤ B * (Real.log (T + 2)) ^ 2) :
    HarmonicZeroBound := by
  obtain ⟨B, hB, hb⟩ := h
  refine ⟨B, hB, ?_⟩
  intro T hT S hS
  have hsub : S ⊆ zeroFinset T := by
    intro ρ hρ
    rw [mem_zeroFinset]
    obtain ⟨h1, h2, h3, h4⟩ := hS ρ hρ
    exact ⟨h1, h2, h3, re_lt_one_of_riemannZeta_eq_zero h1 h2, h4⟩
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ => by positivity) (hb T hT)

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (u v : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ u ∪ v, f x ≤ ∑ x ∈ u, f x + ∑ x ∈ v, f x := by
  conv_lhs => rw [← Finset.union_sdiff_self_eq_union (s := u) (t := v)]
  rw [Finset.sum_union Finset.disjoint_sdiff]
  have hle : ∑ x ∈ v \ u, f x ≤ ∑ x ∈ v, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x)
  linarith

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 := sum_union_le_of_nonneg (t a) (s.biUnion t) (f := f) hf
      have h2 : ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x
          ≤ ∑ x ∈ t a, f x + ∑ i ∈ s, ∑ x ∈ t i, f x := by
        linarith
      exact le_trans h1 h2

/-- Covering lemma: every zero in the strip with `|Im ρ| > 1` and `|Im ρ| < 2^J` lies in
the dyadic band `2^j ≤ |Im ρ| < 2^{j+1}` for some `j < J`. -/
lemma mem_band_of_im_gt_one {J : ℕ} {ρ : ℂ} {S : Finset ℂ}
    (hρS : ρ ∈ S) (hlo1 : 1 < |ρ.im|) (hhi : |ρ.im| < (2 : ℝ) ^ J) :
    ∃ j ∈ Finset.range J, (2 : ℝ) ^ j ≤ |ρ.im| ∧ |ρ.im| < (2 : ℝ) ^ (j + 1) := by
  have hex : ∃ n : ℕ, |ρ.im| < (2 : ℝ) ^ n := ⟨J, hhi⟩
  let j0 := Nat.find hex
  have hj0spec : |ρ.im| < (2 : ℝ) ^ j0 := Nat.find_spec hex
  have hj0le : j0 ≤ J := Nat.find_min' hex hhi
  have hj0pos : 1 ≤ j0 := by
    by_contra h0
    push_neg at h0
    interval_cases j0
    simp at hj0spec
    linarith
  refine ⟨j0 - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
  · have hnot : ¬ |ρ.im| < (2 : ℝ) ^ (j0 - 1) :=
      fun hlt => Nat.find_min hex (by omega : j0 - 1 < j0) hlt
    exact not_lt.mp hnot
  · have hpow : (2 : ℝ) ^ (j0 - 1 + 1) = (2 : ℝ) ^ j0 := by congr 1; omega
    rw [hpow]
    exact hj0spec

/-- Dyadic harmonic summation: `N(T) = O(T log T)` implies `∑_{|γ| ≤ T} 1/|ρ| ≪ (log T)^2`
for the zeros in the critical strip. -/
theorem harmonicFinsetSum_of_zeroCount (h : ZeroCountBound) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ zeroFinset T, (1 : ℝ) / ‖ρ‖ ≤ B * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨C, hC, hcount⟩ := h
  set K : ℝ := ∑ ρ ∈ zeroFinset 1, (1 : ℝ) / ‖ρ‖ with hKdef
  have hKnonneg : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨K + 50 * C + 1, by positivity, ?_⟩
  intro T hT
  set S : Finset ℂ := zeroFinset T with hSdef
  have hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T := by
    intro ρ hρ
    rw [hSdef, mem_zeroFinset] at hρ
    exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.2⟩
  -- the exponent `J` with `2^{J-1} ≤ T < 2^J`
  have hexT : ∃ n : ℕ, T < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt T
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    have h : n < 2 ^ n := n.lt_two_pow_self
    exact_mod_cast h.le
  let J := Nat.find hexT
  have hTJ : T < (2 : ℝ) ^ J := Nat.find_spec hexT
  have hJ1 : 1 ≤ J := by
    by_contra h0
    push_neg at h0
    interval_cases J
    simp at hTJ
    linarith
  have hTlow : (2 : ℝ) ^ (J - 1) ≤ T := by
    have hnot : ¬ T < (2 : ℝ) ^ (J - 1) :=
      fun hlt => Nat.find_min hexT (by omega : J - 1 < J) hlt
    exact not_lt.mp hnot
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hL1 : (1 : ℝ) ≤ Real.log (T + 2) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hle : Real.log 4 ≤ Real.log (T + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hJbound : (J : ℝ) ≤ 2 * Real.log (T + 2) + 1 := by
    have h1 : ((J : ℝ) - 1) * Real.log 2 ≤ Real.log (T + 2) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (J - 1) := by positivity
      have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
        rw [Nat.cast_sub hJ1]
        norm_num
      calc ((J : ℝ) - 1) * Real.log 2 = ((J - 1 : ℕ) : ℝ) * Real.log 2 := by rw [hcast]
        _ = Real.log ((2 : ℝ) ^ (J - 1)) := (Real.log_pow 2 (J - 1)).symm
        _ ≤ Real.log (T + 2) := Real.log_le_log hpos (by linarith)
    have h3 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
    have h2 : ((J : ℝ) - 1) * (1 / 2) ≤ ((J : ℝ) - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2half (by linarith)
    linarith
  -- split off the zeros with `|Im ρ| ≤ 1`
  set S1 : Finset ℂ := S.filter (fun ρ => |ρ.im| ≤ 1) with hS1def
  set S2 : Finset ℂ := S.filter (fun ρ => ¬ |ρ.im| ≤ 1) with hS2def
  have hsplit : ∑ ρ ∈ S, (1 : ℝ) / ‖ρ‖
      = ∑ ρ ∈ S1, (1 : ℝ) / ‖ρ‖ + ∑ ρ ∈ S2, (1 : ℝ) / ‖ρ‖ :=
    (Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im| ≤ 1)
      (fun ρ => (1 : ℝ) / ‖ρ‖)).symm
  have hS1sub : S1 ⊆ zeroFinset 1 := by
    intro ρ hρ
    rw [hS1def, Finset.mem_filter] at hρ
    obtain ⟨hρS, him⟩ := hρ
    obtain ⟨h1, h2, h3, h4⟩ := hS ρ hρS
    rw [mem_zeroFinset]
    exact ⟨h1, h2, h3, re_lt_one_of_riemannZeta_eq_zero h1 h2, by simpa using him⟩
  have hS1le : ∑ ρ ∈ S1, (1 : ℝ) / ‖ρ‖ ≤ K := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hS1sub
    intro ρ _ _
    positivity
  -- the dyadic bands for the zeros with `|Im ρ| > 1`
  let band : ℕ → Finset ℂ := fun j =>
    S.filter (fun ρ => (2 : ℝ) ^ j ≤ |ρ.im| ∧ |ρ.im| < (2 : ℝ) ^ (j + 1))
  have hcover : S2 ⊆ Finset.biUnion (Finset.range J) band := by
    intro ρ hρ
    rw [hS2def, Finset.mem_filter] at hρ
    obtain ⟨hρS, him1⟩ := hρ
    have him1' : 1 < |ρ.im| := by
      rcases lt_or_ge |ρ.im| 1 with hlt | hge
      · exact absurd hlt.le him1
      · have hne : |ρ.im| ≠ 1 := fun he => him1 (by linarith)
        linarith
    have hhi : |ρ.im| < (2 : ℝ) ^ J := lt_of_le_of_lt (hS ρ hρS).2.2.2 hTJ
    obtain ⟨j, hj, hlo, hhi'⟩ := mem_band_of_im_gt_one hρS him1' hhi
    rw [Finset.mem_biUnion]
    exact ⟨j, hj, by
      simp only [band, Finset.mem_filter]
      exact ⟨hρS, hlo, hhi'⟩⟩
  have hS2le : ∑ ρ ∈ S2, (1 : ℝ) / ‖ρ‖
      ≤ ∑ j ∈ Finset.range J, ∑ ρ ∈ band j, (1 : ℝ) / ‖ρ‖ := by
    calc ∑ ρ ∈ S2, (1 : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ Finset.biUnion (Finset.range J) band, (1 : ℝ) / ‖ρ‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun ρ _ _ => by positivity)
      _ ≤ ∑ j ∈ Finset.range J, ∑ ρ ∈ band j, (1 : ℝ) / ‖ρ‖ :=
          sum_biUnion_le_of_nonneg _ _ (fun ρ => by positivity)
  -- bound on each band
  have hband : ∀ j ∈ Finset.range J,
      ∑ ρ ∈ band j, (1 : ℝ) / ‖ρ‖ ≤ 2 * C * ((j : ℝ) + 2) := by
    intro j hj
    have hjJ : j < J := Finset.mem_range.mp hj
    have h2jpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hbandsub : band j ⊆ zeroFinset ((2 : ℝ) ^ (j + 1)) := by
      intro ρ hρ
      simp only [band, Finset.mem_filter] at hρ
      obtain ⟨hρS, _, hhi⟩ := hρ
      obtain ⟨h1, h2, h3, h4⟩ := hS ρ hρS
      rw [mem_zeroFinset]
      exact ⟨h1, h2, h3, re_lt_one_of_riemannZeta_eq_zero h1 h2, hhi.le⟩
    have hcardR : ((band j).card : ℝ) ≤ (zeroFinset ((2 : ℝ) ^ (j + 1))).card := by
      exact_mod_cast Finset.card_le_card hbandsub
    have hcardj := hcount ((2 : ℝ) ^ (j + 1)) h2ge
    have hcardle : ((band j).card : ℝ) ≤
        C * (2 : ℝ) ^ (j + 1) * Real.log ((2 : ℝ) ^ (j + 1) + 2) :=
      le_trans hcardR hcardj
    have hbandsum : ∑ ρ ∈ band j, (1 : ℝ) / ‖ρ‖
        ≤ ((band j).card : ℝ) * (1 / (2 : ℝ) ^ j) := by
      calc ∑ ρ ∈ band j, (1 : ℝ) / ‖ρ‖
          ≤ ∑ _ρ ∈ band j, 1 / (2 : ℝ) ^ j := by
            apply Finset.sum_le_sum
            intro ρ hρ
            simp only [band, Finset.mem_filter] at hρ
            obtain ⟨_, hlo, _⟩ := hρ
            have hle : (2 : ℝ) ^ j ≤ ‖ρ‖ := le_trans hlo (Complex.abs_im_le_norm ρ)
            exact one_div_le_one_div_of_le h2jpos hle
        _ = ((band j).card : ℝ) * (1 / (2 : ℝ) ^ j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hLle : Real.log ((2 : ℝ) ^ (j + 1) + 2) ≤ (j : ℝ) + 2 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) + 2 := by positivity
      have hle : (2 : ℝ) ^ (j + 1) + 2 ≤ (2 : ℝ) ^ (j + 2) := by
        have h2 : (2 : ℝ) ^ (j + 2) = (2 : ℝ) ^ (j + 1) * 2 := by rw [pow_succ]
        linarith
      have hlog2le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      calc Real.log ((2 : ℝ) ^ (j + 1) + 2) ≤ Real.log ((2 : ℝ) ^ (j + 2)) :=
            Real.log_le_log hpos hle
        _ = ((j : ℝ) + 2) * Real.log 2 := by
            rw [Real.log_pow]
            push_cast
            ring
        _ ≤ ((j : ℝ) + 2) * 1 := by
            apply mul_le_mul_of_nonneg_left hlog2le (by positivity)
        _ = (j : ℝ) + 2 := mul_one _
    calc ∑ ρ ∈ band j, (1 : ℝ) / ‖ρ‖
        ≤ ((band j).card : ℝ) * (1 / (2 : ℝ) ^ j) := hbandsum
      _ ≤ (C * (2 : ℝ) ^ (j + 1) * Real.log ((2 : ℝ) ^ (j + 1) + 2))
            * (1 / (2 : ℝ) ^ j) := by
          apply mul_le_mul_of_nonneg_right hcardle (by positivity)
      _ ≤ (C * (2 : ℝ) ^ (j + 1) * ((j : ℝ) + 2)) * (1 / (2 : ℝ) ^ j) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left hLle (by positivity)
      _ = 2 * C * ((j : ℝ) + 2) := by
          have hpow : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := by rw [pow_succ]
          rw [hpow]
          field_simp
  have hsumj : ∑ j ∈ Finset.range J, ((j : ℝ) + 2) ≤ ((J : ℝ) + 2) ^ 2 := by
    calc ∑ j ∈ Finset.range J, ((j : ℝ) + 2)
        ≤ ∑ _j ∈ Finset.range J, ((J : ℝ) + 2) := by
          apply Finset.sum_le_sum
          intro j hj
          have : (j : ℝ) < J := by exact_mod_cast Finset.mem_range.mp hj
          linarith
      _ = (J : ℝ) * ((J : ℝ) + 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((J : ℝ) + 2) ^ 2 := by
          have hJnn : (0 : ℝ) ≤ (J : ℝ) := by positivity
          nlinarith
  have hS2bound : ∑ ρ ∈ S2, (1 : ℝ) / ‖ρ‖ ≤ 2 * C * ((J : ℝ) + 2) ^ 2 := by
    calc ∑ ρ ∈ S2, (1 : ℝ) / ‖ρ‖
        ≤ ∑ j ∈ Finset.range J, ∑ ρ ∈ band j, (1 : ℝ) / ‖ρ‖ := hS2le
      _ ≤ ∑ j ∈ Finset.range J, 2 * C * ((j : ℝ) + 2) := Finset.sum_le_sum hband
      _ = 2 * C * ∑ j ∈ Finset.range J, ((j : ℝ) + 2) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * C * ((J : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsumj (by positivity)
  have hJ2 : (J : ℝ) + 2 ≤ 5 * Real.log (T + 2) := by linarith
  have hL2 : ((J : ℝ) + 2) ^ 2 ≤ 25 * (Real.log (T + 2)) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (J : ℝ) + 2 := by positivity
    calc ((J : ℝ) + 2) ^ 2 ≤ (5 * Real.log (T + 2)) ^ 2 :=
          pow_le_pow_left₀ hnn hJ2 2
      _ = 25 * (Real.log (T + 2)) ^ 2 := by ring
  have hLsq : (1 : ℝ) ≤ (Real.log (T + 2)) ^ 2 := by nlinarith
  calc ∑ ρ ∈ S, (1 : ℝ) / ‖ρ‖
      = ∑ ρ ∈ S1, (1 : ℝ) / ‖ρ‖ + ∑ ρ ∈ S2, (1 : ℝ) / ‖ρ‖ := hsplit
    _ ≤ K + 2 * C * ((J : ℝ) + 2) ^ 2 := add_le_add hS1le hS2bound
    _ ≤ K + 2 * C * (25 * (Real.log (T + 2)) ^ 2) := by
        gcongr
    _ ≤ (K + 50 * C + 1) * (Real.log (T + 2)) ^ 2 := by
        nlinarith [hKnonneg, hC, hLsq]

/-- `N(T) = O(T log T)` implies the harmonic zero bound. -/
theorem harmonicZeroBound_of_zeroCount (h : ZeroCountBound) : HarmonicZeroBound :=
  harmonicZeroBound_of_finsetSum (harmonicFinsetSum_of_zeroCount h)

/-- Both analytic inputs together give `ExplicitFormulaBound`. -/
theorem explicitFormulaBound_of_zeroCount_perron
    (hN : ZeroCountBound) (hper : PerronTruncationBound) : ExplicitFormulaBound :=
  explicitFormulaBound_of_perron_harmonic hper (harmonicZeroBound_of_zeroCount hN)

end

end Erdos950L6g
