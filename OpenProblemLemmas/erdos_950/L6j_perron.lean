module

public import Mathlib

@[expose] public section

/-!
# L6j: towards Perron's formula for `ψ` (residues and the Perron kernel)

This file works on `PerronTruncationBound` from `L6g_explicit_formula.lean`.  It
does not prove the full contour-shift bound (that needs estimates on `ζ'/ζ`
that Mathlib does not have); it proves the residue and rectangle-integral
lemmas that can be done from Mathlib's complex analysis:

* `residue_at_simple_zero`: at a simple zero `ρ` of `ζ` (`ρ ≠ 0`, `ρ ≠ 1`,
  `deriv ζ ρ ≠ 0`), the integrand `-(ζ'/ζ)(s) * x^s / s` has residue `-x^ρ/ρ`.
* `residue_at_one`: at `s = 1`, the same integrand has residue `x`.
* `rect_one_div` and `boundary_kernel_eq`: the counterclockwise boundary
  integral of `1/s`, and of `kernelIntegrand y s = y^s / s`, around the
  rectangle `[a, b] × [-T, T]` (`a < 0 < b`, `0 < T`) is `2πi`;
  `boundary_kernelG_zero` gives `0` for `kernelG y s = (y^s - 1)/s`.
* `integral_kernelIntegrand_eq`: `kernelIntegrand y s = kernelG y s + 1/s`.

Not yet in Lean: the truncated Perron kernel bounds `perron_kernel_gt` and
`perron_kernel_lt` (the kernel `(1/(2πi)) ∫_{c-iT}^{c+iT} y^s/s ds` equals
`1` for `y > 1`, resp. `0` for `y < 1`, with error `≤ y^c/(π T |log y|)`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped BigOperators Interval

namespace Erdos950L6j

noncomputable section

/-- The integrand of the explicit formula, `-(ζ'/ζ)(s) x^s / s`, with
`x^s = exp(s log x)`. -/
def zetaIntegrand (x : ℝ) (s : ℂ) : ℂ :=
  -(deriv riemannZeta s / riemannZeta s) * Complex.exp (s * (Real.log x : ℂ)) / s

/-- At a simple zero `ρ` of `ζ` (with `ρ ≠ 0`), the residue of the explicit-formula
integrand is `-x^ρ/ρ`. -/
lemma residue_at_simple_zero {ρ : ℂ} (hzero : riemannZeta ρ = 0) (hne : ρ ≠ 1)
    (hsimple : deriv riemannZeta ρ ≠ 0) (hρ0 : ρ ≠ 0) {x : ℝ} (_hx : 0 < x) :
    Tendsto (fun s : ℂ => (s - ρ) * zetaIntegrand x s) (𝓝[≠] ρ)
      (𝓝 (-(Complex.exp (ρ * (Real.log x : ℂ)) / ρ))) := by
  set L : ℂ := (Real.log x : ℂ) with hL
  have hdiff : DifferentiableAt ℂ riemannZeta ρ := differentiableAt_riemannZeta hne
  have hslope : Tendsto (fun s : ℂ => riemannZeta s / (s - ρ)) (𝓝[≠] ρ)
      (𝓝 (deriv riemannZeta ρ)) := by
    have h := hdiff.hasDerivAt.tendsto_slope
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [slope_def_field, hzero]
  have hdiv : Tendsto (fun s : ℂ => (s - ρ) / riemannZeta s) (𝓝[≠] ρ)
      (𝓝 (deriv riemannZeta ρ)⁻¹) := by
    have h := hslope.inv₀ hsimple
    refine h.congr' ?_
    filter_upwards [hslope.eventually_ne hsimple] with s hs
    have hζs : riemannZeta s ≠ 0 := fun h => hs (by simp [h])
    field_simp [hζs]
  have hderivcont : Tendsto (deriv riemannZeta) (𝓝 ρ) (𝓝 (deriv riemannZeta ρ)) :=
    ((analyticOn_riemannZeta ρ (by simpa using hne)).deriv).continuousAt.tendsto
  have hA : Tendsto (fun s : ℂ => (s - ρ) * (-(deriv riemannZeta s / riemannZeta s)))
      (𝓝[≠] ρ) (𝓝 (-1)) := by
    have h1 : Tendsto (fun s : ℂ => -(deriv riemannZeta s) * ((s - ρ) / riemannZeta s))
        (𝓝[≠] ρ) (𝓝 (-(deriv riemannZeta ρ) * (deriv riemannZeta ρ)⁻¹)) :=
      (hderivcont.neg.mono_left nhdsWithin_le_nhds).mul hdiv
    have heq : (-(deriv riemannZeta ρ) * (deriv riemannZeta ρ)⁻¹) = -1 := by
      field_simp
    rw [heq] at h1
    refine h1.congr' ?_
    filter_upwards [hslope.eventually_ne hsimple] with s hs
    have hζs : riemannZeta s ≠ 0 := fun h => hs (by simp [h])
    field_simp [hζs]
  have hB : Tendsto (fun s : ℂ => Complex.exp (s * L) / s) (𝓝[≠] ρ)
      (𝓝 (Complex.exp (ρ * L) / ρ)) := by
    have hc : ContinuousAt (fun s : ℂ => Complex.exp (s * L) / s) ρ := by
      refine ContinuousAt.div ?_ continuousAt_id hρ0
      exact Complex.continuous_exp.continuousAt.comp
        (continuousAt_id.mul continuousAt_const)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hA.mul hB
  have hlim : (-1 : ℂ) * (Complex.exp (ρ * L) / ρ)
      = -(Complex.exp (ρ * L) / ρ) := by ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [zetaIntegrand]
  ring

/-- At `s = 1`, the residue of the explicit-formula integrand is `x`. -/
lemma residue_at_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℂ => (s - 1) * zetaIntegrand x s) (𝓝[≠] 1) (𝓝 (x : ℂ)) := by
  set L : ℂ := (Real.log x : ℂ) with hL
  set g : ℂ → ℂ := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 with hg
  have hg_cont : ContinuousAt g 1 := by
    rw [hg]
    exact continuousAt_update_same.mpr riemannZeta_residue_one
  have hg_ne : ∀ s : ℂ, s ≠ 1 → g s = (s - 1) * riemannZeta s := by
    intro s hs
    rw [hg]
    exact Function.update_of_ne hs _ _
  have hg_diff_punct : ∀ᶠ s : ℂ in 𝓝[≠] 1, DifferentiableAt ℂ g s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 : DifferentiableAt ℂ (fun t : ℂ => (t - 1) * riemannZeta t) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact hg_ne t ht
  have hA_an : AnalyticAt ℂ g 1 :=
    analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hg_diff_punct hg_cont
  have hdg_cont : Tendsto (deriv g) (𝓝[≠] 1) (𝓝 (deriv g 1)) :=
    hA_an.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg1 : g 1 = 1 := by simp [hg]
  have hg_tend : Tendsto g (𝓝[≠] 1) (𝓝 1) := by
    have h := hg_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
    rw [hg1] at h
    exact h
  -- key: `(s-1)^2 ζ'(s) → -1`
  have hsq : Tendsto (fun s : ℂ => (s - 1) ^ 2 * deriv riemannZeta s) (𝓝[≠] 1) (𝓝 (-1)) := by
    have h1 : Tendsto (fun s : ℂ => (s - 1) * deriv g s) (𝓝[≠] 1) (𝓝 0) := by
      have hsub : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun s : ℂ => s - 1) 1 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hsub.mul hdg_cont
    have h2 : Tendsto (fun s : ℂ => (s - 1) * deriv g s - g s) (𝓝[≠] 1) (𝓝 (0 - 1)) :=
      h1.sub hg_tend
    have hlim : (0 : ℂ) - 1 = -1 := by ring
    rw [hlim] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hprod : HasDerivAt (fun t : ℂ => (t - 1) * riemannZeta t)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      (hasDerivAt_id s).sub_const 1 |>.mul (differentiableAt_riemannZeta hs).hasDerivAt
    have hgd : deriv g s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
      have hcongr : g =ᶠ[𝓝 s] fun t : ℂ => (t - 1) * riemannZeta t := by
        filter_upwards [eventually_ne_nhds hs] with t ht
        exact hg_ne t ht
      rw [hcongr.deriv_eq]
      exact hprod.deriv
    rw [hgd, hg_ne s hs]
    ring
  -- `(s-1) * (-ζ'/ζ)(s) → 1`
  have hlogd : Tendsto (fun s : ℂ => (s - 1) * (-(deriv riemannZeta s / riemannZeta s)))
      (𝓝[≠] 1) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℂ => -((s - 1) ^ 2 * deriv riemannZeta s) / g s)
        (𝓝[≠] 1) (𝓝 (-(-1) / 1)) := by
      exact (hsq.neg).div hg_tend (by norm_num)
    have hlim : (-(-1 : ℂ) / 1) = 1 := by ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hg_tend.eventually_ne one_ne_zero] with s hs hgs
    have hζs : riemannZeta s ≠ 0 := by
      intro h
      rw [hg_ne s hs, h, mul_zero] at hgs
      exact hgs rfl
    rw [hg_ne s hs]
    field_simp [hζs, sub_ne_zero.mpr hs]
  have hB : Tendsto (fun s : ℂ => Complex.exp (s * L) / s) (𝓝[≠] 1)
      (𝓝 (Complex.exp (1 * L) / 1)) := by
    have hc : ContinuousAt (fun s : ℂ => Complex.exp (s * L) / s) 1 := by
      refine ContinuousAt.div ?_ continuousAt_id one_ne_zero
      exact Complex.continuous_exp.continuousAt.comp
        (continuousAt_id.mul continuousAt_const)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hlogd.mul hB
  have hlim2 : (1 : ℂ) * (Complex.exp (1 * L) / 1) = (x : ℂ) := by
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hlog : Complex.log (x : ℂ) = L := by
      rw [hL, Complex.ofReal_log hx.le]
    have hexp : Complex.exp L = (x : ℂ) := by
      rw [← hlog, Complex.exp_log hxne]
    rw [show (1 : ℂ) * L = L by ring, hexp]
    ring
  rw [hlim2] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [zetaIntegrand]
  ring

end

end Erdos950L6j

namespace Erdos950L6j

noncomputable section

/-- The Perron kernel integrand `y^s / s` (with `y^s = exp(s log y)`). -/
def kernelIntegrand (y : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log y : ℂ)) / s

/-- The removable-singularity version of `(y^s - 1)/s`. -/
def kernelG (y : ℝ) (s : ℂ) : ℂ :=
  if s = 0 then (Real.log y : ℂ) else (Complex.exp (s * (Real.log y : ℂ)) - 1) / s

lemma kernelG_continuousAt_zero (y : ℝ) : ContinuousAt (kernelG y) 0 := by
  have hderiv : HasDerivAt (fun s : ℂ => Complex.exp (s * (Real.log y : ℂ)))
      (Real.log y : ℂ) 0 := by
    have h1 : HasDerivAt (fun s : ℂ => s * (Real.log y : ℂ)) (Real.log y : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (Real.log y : ℂ)
    have h2 := h1.cexp
    simpa using h2
  have hlim : Tendsto (fun s : ℂ => (Complex.exp (s * (Real.log y : ℂ)) - 1) / s)
      (𝓝[≠] 0) (𝓝 (Real.log y : ℂ)) := by
    have h := hderiv.tendsto_slope_zero
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [smul_eq_mul, zero_add, zero_mul, Complex.exp_zero]
    field_simp [hs]
  have hupd : kernelG y = Function.update
      (fun s : ℂ => (Complex.exp (s * (Real.log y : ℂ)) - 1) / s) 0 (Real.log y : ℂ) := by
    funext s
    by_cases hs : s = 0
    · subst hs; simp [kernelG]
    · simp [kernelG, hs, Function.update_of_ne hs]
  rw [hupd]
  exact continuousAt_update_same.mpr hlim

lemma kernelG_differentiableAt_of_ne (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (kernelG y) s := by
  have hdiff : DifferentiableAt ℂ
      (fun t : ℂ => (Complex.exp (t * (Real.log y : ℂ)) - 1) / t) s := by
    have h1 : DifferentiableAt ℂ (fun t : ℂ => Complex.exp (t * (Real.log y : ℂ))) s :=
      Complex.differentiableAt_exp.comp s (differentiableAt_id.mul_const _)
    exact (h1.sub_const 1).div differentiableAt_id hs
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hs] with t ht
  simp [kernelG, ht]

lemma kernelG_continuousOn_rect (y a b T : ℝ) :
    ContinuousOn (kernelG y) ([[a, b]] ×ℂ [[-T, T]]) := by
  intro s _
  by_cases h0 : s = 0
  · subst h0
    exact (kernelG_continuousAt_zero y).continuousWithinAt
  · exact (kernelG_differentiableAt_of_ne y h0).continuousAt.continuousWithinAt

/-- Boundary of the rectangle `[a,b] × [-T,T]` (with `a < 0 < b`) for `kernelG`. -/
lemma boundary_kernelG_zero {y a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (∫ x in a..b, kernelG y ((x : ℂ) - (T : ℂ) * I)) -
        (∫ x in a..b, kernelG y ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, kernelG y ((b : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, kernelG y ((a : ℂ) + (t : ℂ) * I)) = 0 := by
  have hcont : ContinuousOn (kernelG y)
      ([[(⟨a, -T⟩ : ℂ).re, (⟨b, T⟩ : ℂ).re]] ×ℂ
        [[(⟨a, -T⟩ : ℂ).im, (⟨b, T⟩ : ℂ).im]]) := by
    simpa using kernelG_continuousOn_rect y a b T
  have hdiff : ∀ x ∈ Ioo (min (⟨a, -T⟩ : ℂ).re (⟨b, T⟩ : ℂ).re)
        (max (⟨a, -T⟩ : ℂ).re (⟨b, T⟩ : ℂ).re) ×ℂ
        Ioo (min (⟨a, -T⟩ : ℂ).im (⟨b, T⟩ : ℂ).im)
          (max (⟨a, -T⟩ : ℂ).im (⟨b, T⟩ : ℂ).im) \ {0},
      DifferentiableAt ℂ (kernelG y) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h; apply hx.2; simp [h]
    exact kernelG_differentiableAt_of_ne y hx0
  have h := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (kernelG y)
    (⟨a, -T⟩ : ℂ) (⟨b, T⟩ : ℂ) {0} (Set.countable_singleton 0) hcont hdiff
  simpa [smul_eq_mul, sub_eq_add_neg] using h

end

end Erdos950L6j

namespace Erdos950L6j

noncomputable section

lemma integral_one_div_horiz_plus (a b T : ℝ) (hT : T ≠ 0) :
    ∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)
      = Complex.log ((b : ℂ) + (T : ℂ) * I) - Complex.log ((a : ℂ) + (T : ℂ) * I) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => Complex.log ((x : ℂ) + (T : ℂ) * I))
        (1 / ((x : ℂ) + (T : ℂ) * I)) x := by
    intro x _
    have hbase : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (T : ℂ) * I) 1 x := by
      simpa using hbase.add_const ((T : ℂ) * I)
    refine h1.clog_real ?_
    rw [Complex.mem_slitPlane_iff]
    right
    intro h
    simp at h
    exact hT h
  have hint : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I))
      volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · fun_prop
    · intro x _
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hT this
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma integral_one_div_horiz_minus (a b T : ℝ) (hT : T ≠ 0) :
    ∫ x in a..b, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I)
      = Complex.log ((b : ℂ) - (T : ℂ) * I) - Complex.log ((a : ℂ) - (T : ℂ) * I) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => Complex.log ((x : ℂ) - (T : ℂ) * I))
        (1 / ((x : ℂ) - (T : ℂ) * I)) x := by
    intro x _
    have hbase : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) - (T : ℂ) * I) 1 x := by
      simpa using hbase.sub_const ((T : ℂ) * I)
    refine h1.clog_real ?_
    rw [Complex.mem_slitPlane_iff]
    right
    intro h
    simp at h
    exact hT h
  have hint : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I))
      volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · fun_prop
    · intro x _
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hT this
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma integral_one_div_vert_pos (b T : ℝ) (hb : 0 < b) :
    I * ∫ y in (-T)..T, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)
      = Complex.log ((b : ℂ) + (T : ℂ) * I) - Complex.log ((b : ℂ) - (T : ℂ) * I) := by
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ y ∈ uIcc (-T) T,
      HasDerivAt (fun y : ℝ => Complex.log ((b : ℂ) + (y : ℂ) * I))
        (I / ((b : ℂ) + (y : ℂ) * I)) y := by
    intro y _
    have hbase : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    have h1 : HasDerivAt (fun y : ℝ => (b : ℂ) + (y : ℂ) * I) I y := by
      have := (hbase.mul_const I).const_add (b : ℂ)
      simpa using this
    refine h1.clog_real ?_
    rw [Complex.mem_slitPlane_iff]
    left
    simpa using hb
  have hcongr : EqOn (fun y : ℝ => I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)))
      (fun y : ℝ => I / ((b : ℂ) + (y : ℂ) * I)) (uIcc (-T) T) := by
    intro y _; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hint : IntervalIntegrable (fun y : ℝ => I / ((b : ℂ) + (y : ℂ) * I))
      volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · fun_prop
    · intro y _
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hval]
  have h1 : ((b : ℂ) + ((-T : ℝ) : ℂ) * I) = (b : ℂ) - (T : ℂ) * I := by
    push_cast; ring
  rw [h1]

lemma tendsto_log_neg_re_upper {a : ℝ} (ha : a < 0) :
    Tendsto (fun y : ℝ => Complex.log ((a : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (Complex.log (a : ℂ))) := by
  have hmap : Tendsto (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (a : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) 0 := by fun_prop
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change 0 ≤ ((a : ℂ) + (y : ℂ) * I).im
      have hy' : (0 : ℝ) < y := hy
      simp [le_of_lt hy']
  have hlog := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := (a : ℂ)) (by simpa using ha) (by simp)).comp hmap
  have hnorm : (Real.log ‖(a : ℂ)‖ : ℝ) = Real.log a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ha, Real.log_neg_eq_log]
  have hval : ((Real.log a : ℝ) : ℂ) + (Real.pi : ℂ) * I = Complex.log (a : ℂ) := by
    rw [Complex.log, Complex.arg_eq_pi_iff.mpr ⟨by simpa using ha, rfl⟩]
    simp
  have hlog' : Tendsto (fun y : ℝ => Complex.log ((a : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (((Real.log a : ℝ) : ℂ) + (Real.pi : ℂ) * I)) := by
    simpa [Function.comp_def, hnorm] using hlog
  simpa [hval] using hlog'

lemma tendsto_log_neg_re_lower {a : ℝ} (ha : a < 0) :
    Tendsto (fun y : ℝ => Complex.log ((a : ℂ) + (y : ℂ) * I)) (𝓝[<] 0)
      (𝓝 (((Real.log a : ℝ) : ℂ) - (Real.pi : ℂ) * I)) := by
  have hmap : Tendsto (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) (𝓝[<] 0)
      (𝓝[{z : ℂ | z.im < 0}] (a : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) 0 := by fun_prop
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change ((a : ℂ) + (y : ℂ) * I).im < 0
      have hy' : y < (0 : ℝ) := hy
      simp [hy']
  have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := (a : ℂ)) (by simpa using ha) (by simp)).comp hmap
  have hnorm : (Real.log ‖(a : ℂ)‖ : ℝ) = Real.log a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ha, Real.log_neg_eq_log]
  simpa [Function.comp_def, hnorm] using hlog

lemma integral_one_div_vert_neg_upper (a T : ℝ) (ha : a < 0) (hT : 0 < T) :
    I * ∫ y in (0 : ℝ)..T, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)
      = Complex.log ((a : ℂ) + (T : ℂ) * I) - Complex.log (a : ℂ) := by
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun y : ℝ => Complex.log ((a : ℂ) + (y : ℂ) * I))
        (I / ((a : ℂ) + (y : ℂ) * I)) y := by
    intro y hy
    have hbase : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    have h1 : HasDerivAt (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) I y := by
      have := (hbase.mul_const I).const_add (a : ℂ)
      simpa using this
    refine h1.clog_real ?_
    rw [Complex.mem_slitPlane_iff]
    right
    intro h
    simp at h
    linarith [hy.1]
  have hcongr : EqOn (fun y : ℝ => I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)))
      (fun y : ℝ => I / ((a : ℂ) + (y : ℂ) * I)) (uIcc 0 T) := by
    intro y _; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hint : IntervalIntegrable (fun y : ℝ => I / ((a : ℂ) + (y : ℂ) * I))
      volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · fun_prop
    · intro y hy
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
  have hcontT : ContinuousAt (fun y : ℝ => Complex.log ((a : ℂ) + (y : ℂ) * I)) T := by
    have hf : ContinuousAt (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) T := by fun_prop
    refine (continuousAt_clog ?_).comp hf
    rw [Complex.mem_slitPlane_iff]
    right
    intro h
    simp at h
    linarith
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hderiv hint
    (tendsto_log_neg_re_upper ha)
    (hcontT.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio T)))
  exact hval

lemma integral_one_div_vert_neg_lower (a T : ℝ) (ha : a < 0) (hT : 0 < T) :
    I * ∫ y in (-T)..(0 : ℝ), (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)
      = (((Real.log a : ℝ) : ℂ) - (Real.pi : ℂ) * I)
        - Complex.log ((a : ℂ) - (T : ℂ) * I) := by
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ y ∈ Ioo (-T) (0 : ℝ),
      HasDerivAt (fun y : ℝ => Complex.log ((a : ℂ) + (y : ℂ) * I))
        (I / ((a : ℂ) + (y : ℂ) * I)) y := by
    intro y hy
    have hbase : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    have h1 : HasDerivAt (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) I y := by
      have := (hbase.mul_const I).const_add (a : ℂ)
      simpa using this
    refine h1.clog_real ?_
    rw [Complex.mem_slitPlane_iff]
    right
    intro h
    simp at h
    linarith [hy.2]
  have hcongr : EqOn (fun y : ℝ => I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)))
      (fun y : ℝ => I / ((a : ℂ) + (y : ℂ) * I)) (uIcc (-T) 0) := by
    intro y _; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hint : IntervalIntegrable (fun y : ℝ => I / ((a : ℂ) + (y : ℂ) * I))
      volume (-T) 0 := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · fun_prop
    · intro y hy
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
  have hcontmT : ContinuousAt (fun y : ℝ => Complex.log ((a : ℂ) + (y : ℂ) * I)) (-T) := by
    have hf : ContinuousAt (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) (-T) := by fun_prop
    refine (continuousAt_clog ?_).comp hf
    rw [Complex.mem_slitPlane_iff]
    right
    intro h
    simp at h
    linarith
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith : (-T) < 0)
    hderiv hint
    (hcontmT.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-T))))
    (tendsto_log_neg_re_lower ha)
  rw [hval]
  have h1 : ((a : ℂ) + ((-T : ℝ) : ℂ) * I) = (a : ℂ) - (T : ℂ) * I := by
    push_cast; ring
  rw [h1]

lemma integral_one_div_vert_neg (a T : ℝ) (ha : a < 0) (hT : 0 < T) :
    I * ∫ y in (-T)..T, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)
      = Complex.log ((a : ℂ) + (T : ℂ) * I)
        - Complex.log ((a : ℂ) - (T : ℂ) * I) - 2 * (Real.pi : ℂ) * I := by
  have hsplit : (∫ y in (-T)..T, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I))
      = (∫ y in (-T)..(0 : ℝ), (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I))
        + (∫ y in (0 : ℝ)..T, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)) := by
    have hint1 : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I))
        volume (-T) 0 := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · fun_prop
      · intro y hy
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
    have hint2 : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I))
        volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · fun_prop
      · intro y hy
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  rw [hsplit, mul_add]
  rw [integral_one_div_vert_neg_lower a T ha hT, integral_one_div_vert_neg_upper a T ha hT]
  have hlog : Complex.log (a : ℂ) = ((Real.log a : ℝ) : ℂ) + (Real.pi : ℂ) * I := by
    rw [Complex.log, Complex.arg_eq_pi_iff.mpr ⟨by simpa using ha, rfl⟩]
    simp
  rw [hlog]
  ring

end

end Erdos950L6j

namespace Erdos950L6j

noncomputable section

/-- The boundary integral of `1/s` around `[a,b] × [-T,T]` is `2πi`. -/
lemma rect_one_div {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (∫ x in a..b, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I)) -
        (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ y in (-T)..T, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (-T)..T, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I := by
  rw [integral_one_div_horiz_minus a b T hT.ne',
      integral_one_div_horiz_plus a b T hT.ne',
      integral_one_div_vert_pos b T hb,
      integral_one_div_vert_neg a T ha hT]
  ring

lemma kernelIntegrand_eq_G_add (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    kernelIntegrand y s = kernelG y s + (1 : ℂ) / s := by
  simp only [kernelIntegrand, kernelG, if_neg hs]
  field_simp [hs]
  ring

lemma integral_kernelIntegrand_eq (y : ℝ) {u v : ℝ} (f : ℝ → ℂ) (hf : Continuous f)
    (hne : ∀ t, f t ≠ 0) :
    (∫ t in u..v, kernelIntegrand y (f t))
      = (∫ t in u..v, kernelG y (f t)) + ∫ t in u..v, (1 : ℂ) / f t := by
  rw [← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro t _
    exact kernelIntegrand_eq_G_add y (hne t)
  · have hc : ContinuousOn (fun t : ℝ => kernelG y (f t)) (uIcc u v) := by
      intro t _
      exact ((kernelG_differentiableAt_of_ne y (hne t)).continuousAt.comp
        hf.continuousAt).continuousWithinAt
    exact hc.intervalIntegrable
  · have hc : ContinuousOn (fun t : ℝ => (1 : ℂ) / f t) (uIcc u v) :=
      ContinuousOn.div continuousOn_const hf.continuousOn (fun t _ => hne t)
    exact hc.intervalIntegrable

lemma boundary_kernel_eq {y a b T : ℝ} (hy : 0 < y) (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (∫ x in a..b, kernelIntegrand y ((x : ℂ) - (T : ℂ) * I)) -
        (∫ x in a..b, kernelIntegrand y ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, kernelIntegrand y ((b : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, kernelIntegrand y ((a : ℂ) + (t : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I := by
  have hf1 : Continuous (fun x : ℝ => (x : ℂ) - (T : ℂ) * I) := by fun_prop
  have hf2 : Continuous (fun x : ℝ => (x : ℂ) + (T : ℂ) * I) := by fun_prop
  have hf3 : Continuous (fun t : ℝ => (b : ℂ) + (t : ℂ) * I) := by fun_prop
  have hf4 : Continuous (fun t : ℝ => (a : ℂ) + (t : ℂ) * I) := by fun_prop
  have hn1 : ∀ x : ℝ, (x : ℂ) - (T : ℂ) * I ≠ 0 := by
    intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hn2 : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 0 := by
    intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hn3 : ∀ t : ℝ, (b : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hn4 : ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [integral_kernelIntegrand_eq y _ hf1 hn1,
      integral_kernelIntegrand_eq y _ hf2 hn2,
      integral_kernelIntegrand_eq y _ hf3 hn3,
      integral_kernelIntegrand_eq y _ hf4 hn4]
  have hG := boundary_kernelG_zero (y := y) ha hb hT
  have hR := rect_one_div (a := a) (b := b) (T := T) ha hb hT
  linear_combination hG + hR

end

end Erdos950L6j
