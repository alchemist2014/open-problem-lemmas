module

public import Mathlib

@[expose] public section

/-!
# Z8: holomorphic branches of `log ζ` on the zero-free region

The zero-free region Z4 says that for every fixed `T` there is `c > 0` with `ζ` nonvanishing
on `{s : 1 - c ≤ s.re, |s.im| ≤ T, s ≠ 1}`.  This file proves that `ζ` has a holomorphic
logarithm on the simply connected open rectangle `{s : 1 - c < s.re < 1, |s.im| < T}`
(and on any open ball avoiding `1` and the zeros of `ζ`).

The main analytic inputs are:

* `differentiableWithinAt_of_exp_eq`: if `exp ∘ f = g`, `f` is continuous and `g` is
  holomorphic and nonvanishing, then `f` is holomorphic (by the local inverse of `exp`
  at `f x`).
* `exists_differentiableOn_exp_eq`: on an open simply connected set, every holomorphic
  nonvanishing function has a holomorphic logarithm (combining Mathlib's continuous
  logarithm branch `Complex.exists_continuousOn_eqOn_exp_comp` with the local result).

Note on the exact strip `{s : 1 - c < s.re, |s.im| < T, s ≠ 1}`: this punctured strip is
*not* simply connected, and `ζ` has a simple pole at `1`.  A loop around `1` inside the
strip changes any local logarithm by `-2π i` (the residue of `ζ'/ζ` at `1` is `-1`), so
no single-valued holomorphic branch of `log ζ` can exist on the punctured strip itself.
One must remove a cut from `1` (for instance the horizontal ray `{s.re ≥ 1, s.im = 0}`,
or work on the open rectangle `1 - c < s.re < 1` proved here, or on `Re s > 1` and glue
across `Re s = 1, Im s ≠ 0`).  The missing step for the full slit strip is the
simply-connectedness / gluing argument for that slit domain; the rectangle and disc
versions below are complete.
-/

open Complex Filter Topology Set Metric

namespace PowerfulDensityZ8

noncomputable section

/-- Local differentiability of a continuous logarithm: if `exp (f z) = g z` on `U`,
`f` is continuous at `x` within `U`, `g` is holomorphic at `x` within `U` and
`g x ≠ 0`, then `f` is holomorphic at `x` within `U`. -/
theorem differentiableWithinAt_of_exp_eq {U : Set ℂ} {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContinuousWithinAt f U x) (hg : DifferentiableWithinAt ℂ g U x)
    (hg0 : g x ≠ 0) (hexp : ∀ z ∈ U, Complex.exp (f z) = g z) (hx : x ∈ U) :
    DifferentiableWithinAt ℂ f U x := by
  have hexpx : Complex.exp (f x) = g x := hexp x hx
  have hd : HasStrictDerivAt Complex.exp (Complex.exp (f x)) (f x) :=
    Complex.hasStrictDerivAt_exp (f x)
  have hne : Complex.exp (f x) ≠ 0 := Complex.exp_ne_zero (f x)
  let ψ : ℂ → ℂ :=
    HasStrictDerivAt.localInverse Complex.exp (Complex.exp (f x)) (f x) hd hne
  have hψ : HasStrictDerivAt ψ (Complex.exp (f x))⁻¹ (Complex.exp (f x)) :=
    HasStrictDerivAt.to_localInverse hd hne
  have hleft : ∀ᶠ y : ℂ in 𝓝 (f x), ψ (Complex.exp y) = y := by
    simpa [ψ] using hd.eventually_left_inverse hne
  have hcont : Tendsto f (𝓝[U] x) (𝓝 (f x)) := hf
  have hev : ∀ᶠ z : ℂ in 𝓝[U] x, ψ (g z) = f z := by
    have h1 : ∀ᶠ z : ℂ in 𝓝[U] x, ψ (Complex.exp (f z)) = f z :=
      hcont.eventually hleft
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hzU
    rwa [hexp z hzU] at hz
  have hψdiff : DifferentiableAt ℂ ψ (g x) := by
    have h : DifferentiableAt ℂ ψ (Complex.exp (f x)) := hψ.hasDerivAt.differentiableAt
    rwa [hexpx] at h
  have hcomp : DifferentiableWithinAt ℂ (ψ ∘ g) U x :=
    hψdiff.comp_differentiableWithinAt x hg
  have hcongr : f =ᶠ[𝓝[U] x] (ψ ∘ g) := by
    filter_upwards [hev] with z hz
    simpa [Function.comp_def] using hz.symm
  exact hcomp.congr_of_eventuallyEq_of_mem hcongr hx

/-- On an open simply connected set, a holomorphic nonvanishing function has a holomorphic
logarithm. -/
theorem exists_differentiableOn_exp_eq {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hg0 : ∀ z ∈ U, g z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ z ∈ U, Complex.exp (f z) = g z := by
  have hnot : (0 : ℂ) ∉ g '' U := by
    rintro ⟨z, hz, h0⟩
    exact hg0 z hz h0
  obtain ⟨f, hfc, hfexp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn hnot
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    have hexp : ∀ z ∈ U, Complex.exp (f z) = g z := by
      intro z hz
      have h := hfexp hz
      simpa [Function.comp_def] using h
    exact differentiableWithinAt_of_exp_eq (hfc x hx) (hg x hx) (hg0 x hx) hexp hx
  · intro z hz
    have h := hfexp hz
    simpa [Function.comp_def] using h

/-- A nonempty convex subset of `ℂ` is simply connected. -/
theorem isSimplyConnected_of_convex {U : Set ℂ} (hU : Convex ℝ U) (hne : U.Nonempty) :
    IsSimplyConnected U := by
  haveI : ContractibleSpace U := hU.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible U

/-- **Ball version**: on any open ball avoiding `1` and the zeros of `ζ`, `ζ` has a
holomorphic logarithm. -/
theorem exists_log_branch_ball (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hzero : ∀ z ∈ Metric.ball c r, riemannZeta z ≠ 0)
    (hpole : (1 : ℂ) ∉ Metric.ball c r) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c r) ∧
      ∀ z ∈ Metric.ball c r, Complex.exp (g z) = riemannZeta z := by
  have hconv : Convex ℝ (Metric.ball c r) := convex_ball c r
  have hne : (Metric.ball c r).Nonempty := ⟨c, Metric.mem_ball_self hr⟩
  have hUo : IsOpen (Metric.ball c r) := Metric.isOpen_ball
  have hUc : IsSimplyConnected (Metric.ball c r) := isSimplyConnected_of_convex hconv hne
  have hdiff : DifferentiableOn ℂ riemannZeta (Metric.ball c r) := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => hpole (h ▸ hz)
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  exact exists_differentiableOn_exp_eq hUo hUc hdiff hzero

/-- The open rectangle `1 - c < Re s < 1`, `|Im s| < T` is convex. -/
lemma convex_rect (c T : ℝ) :
    Convex ℝ {s : ℂ | 1 - c < s.re ∧ s.re < 1 ∧ |s.im| < T} := by
  intro x hx y hy a b ha hb hab
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by
    simp [Complex.add_re]
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    simp [Complex.add_im]
  have hlower : 1 - c < a * x.re + b * y.re := by
    have h1 : a * (1 - c) ≤ a * x.re :=
      mul_le_mul_of_nonneg_left (le_of_lt hx.1) ha
    have h2 : b * (1 - c) ≤ b * y.re :=
      mul_le_mul_of_nonneg_left (le_of_lt hy.1) hb
    have hstrict : a * (1 - c) + b * (1 - c) < a * x.re + b * y.re := by
      rcases lt_or_eq_of_le ha with ha' | ha0
      · have hlt : a * (1 - c) < a * x.re := mul_lt_mul_of_pos_left hx.1 ha'
        linarith
      · have ha0' : a = 0 := ha0.symm
        have hb1 : b = 1 := by linarith
        rw [ha0', hb1]
        simpa using hy.1
    have heq : a * (1 - c) + b * (1 - c) = 1 - c := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hupper : a * x.re + b * y.re < 1 := by
    have h1 : a * x.re ≤ a * 1 := mul_le_mul_of_nonneg_left (le_of_lt hx.2.1) ha
    have h2 : b * y.re ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt hy.2.1) hb
    have hstrict : a * x.re + b * y.re < a * 1 + b * 1 := by
      rcases lt_or_eq_of_le ha with ha' | ha0
      · have hlt : a * x.re < a * 1 := mul_lt_mul_of_pos_left hx.2.1 ha'
        linarith
      · have ha0' : a = 0 := ha0.symm
        have hb1 : b = 1 := by linarith
        rw [ha0', hb1]
        simpa using hy.2.1
    have heq : a * 1 + b * 1 = 1 := by linarith
    linarith
  refine ⟨by rw [hre]; exact hlower, by rw [hre]; exact hupper, ?_⟩
  · rw [him]
    have h1 : |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    have h2 : |a * x.im| = a * |x.im| := by rw [abs_mul, abs_of_nonneg ha]
    have h3 : |b * y.im| = b * |y.im| := by rw [abs_mul, abs_of_nonneg hb]
    have h4 : a * |x.im| + b * |y.im| < a * T + b * T := by
      have hxa : a * |x.im| ≤ a * T :=
        mul_le_mul_of_nonneg_left (le_of_lt hx.2.2) ha
      have hyb : b * |y.im| ≤ b * T :=
        mul_le_mul_of_nonneg_left (le_of_lt hy.2.2) hb
      rcases lt_or_eq_of_le ha with ha' | ha0
      · have hlt : a * |x.im| < a * T := mul_lt_mul_of_pos_left hx.2.2 ha'
        nlinarith
      · have ha0' : a = 0 := ha0.symm
        have hb1 : b = 1 := by linarith
        rw [ha0', hb1]
        simpa using hy.2.2
    have h5 : a * T + b * T = T := by rw [← add_mul, hab, one_mul]
    linarith [h1, h2, h3, h4, h5]

/-- **Rectangle version**: given Z4's fixed-`T` zero-free strip
`1 - c ≤ Re s`, `|Im s| ≤ T` (with `s ≠ 1`), `ζ` has a holomorphic logarithm on the
simply connected open rectangle `{s : 1 - c < Re s < 1, |Im s| < T}`. -/
theorem exists_log_branch_rectangle (T c : ℝ) (hc : 0 < c) (hT : 0 < T)
    (hzero : ∀ s : ℂ, s ≠ 1 → 1 - c ≤ s.re → |s.im| ≤ T → riemannZeta s ≠ 0) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g {s : ℂ | 1 - c < s.re ∧ s.re < 1 ∧ |s.im| < T} ∧
      ∀ s : ℂ, 1 - c < s.re → s.re < 1 → |s.im| < T → Complex.exp (g s) = riemannZeta s := by
  set U : Set ℂ := {s : ℂ | 1 - c < s.re ∧ s.re < 1 ∧ |s.im| < T} with hUdef
  have hconv : Convex ℝ U := convex_rect c T
  have hne : U.Nonempty := by
    refine ⟨((1 - c / 2 : ℝ) : ℂ), ?_⟩
    simp only [hUdef, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨by linarith, by linarith, hT⟩
  have hUo : IsOpen U := by
    rw [hUdef]
    have h1 : IsOpen {s : ℂ | 1 - c < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {s : ℂ | s.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {s : ℂ | |s.im| < T} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact h1.inter (h2.inter h3)
  have hUc : IsSimplyConnected U := isSimplyConnected_of_convex hconv hne
  have hdiff : DifferentiableOn ℂ riemannZeta U := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h
      have hre : s.re = 1 := by rw [h]; simp
      linarith [hs.2.1, hre]
    exact (differentiableAt_riemannZeta hs1).differentiableWithinAt
  have hz : ∀ s ∈ U, riemannZeta s ≠ 0 := by
    intro s hs
    apply hzero s
    · intro h
      have hre : s.re = 1 := by rw [h]; simp
      linarith [hs.2.1, hre]
    · exact le_of_lt hs.1
    · exact le_of_lt hs.2.2
  obtain ⟨g, hgdiff, hgexp⟩ := exists_differentiableOn_exp_eq hUo hUc hdiff hz
  refine ⟨g, hgdiff, ?_⟩
  intro s h1 h2 h3
  exact hgexp s ⟨h1, h2, h3⟩

end

end PowerfulDensityZ8
