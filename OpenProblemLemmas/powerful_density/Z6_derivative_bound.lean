module

public import Mathlib

@[expose] public section

/-!
# Z6: Borel–Carathéodory derivative estimate

The missing analytic input for the full quantitative zero-free region of `ζ` is a uniform
bound on `ζ'(s)/ζ(s)` near a hypothetical zero on `Re s = 1`.  The classical route applies
the Borel–Carathéodory theorem to a holomorphic logarithm and differentiates the resulting
growth bound.  Mathlib (`Mathlib.Analysis.Complex.BorelCaratheodory`) provides the value
bound `Complex.borelCaratheodory_zero`, but not the derivative corollary.

This file proves the derivative corollary with the sharp constant:

* `borelCaratheodory_deriv`:
  if `f` is holomorphic on the open ball `‖w‖ < R` and `Re (f w) < M` there, then for
  every `z` in the ball
  `‖deriv f z‖ ≤ 2 * (M - (f z).re) / (R - ‖z‖)`.

* `borelCaratheodory_deriv_center`: the centred form at the centre `a` of the ball
  `‖w - a‖ < R`:
  `‖deriv f a‖ ≤ 2 * (M - (f a).re) / R`.

Both are proved from `Complex.borelCaratheodory_zero` applied to the translated function
`w ↦ f (z + w) - f z`, followed by passing to the limit in the difference quotient.
-/

open Complex Metric Filter Topology

namespace PowerfulDensityZ6

noncomputable section

/-- **Borel–Carathéodory derivative estimate.**  If `f` is holomorphic on the open ball
`‖w‖ < R`, satisfies `Re (f w) < M` on that ball, and `z` lies in the ball, then
`‖deriv f z‖ ≤ 2 * (M - (f z).re) / (R - ‖z‖)`. -/
theorem borelCaratheodory_deriv {f : ℂ → ℂ} {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hf₁ : ∀ x ∈ ball 0 R, (f x).re < M) {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖deriv f z‖ ≤ 2 * (M - (f z).re) / (R - ‖z‖) := by
  have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
  set ρ : ℝ := R - ‖z‖ with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  set M' : ℝ := M - (f z).re with hM'def
  have hM' : 0 < M' := sub_pos.mpr (hf₁ z hz)
  set g : ℂ → ℂ := fun w => f (z + w) - f z with hgdef
  -- `g` is holomorphic on the ball of radius `ρ`
  have hg_deriv : ∀ w ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ g w := by
    intro w hw
    have hwR : ‖w‖ < ρ := mem_ball_zero_iff.mp hw
    have hmem : z + w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
        _ < ‖z‖ + ρ := by linarith
        _ = R := by rw [hρdef]; ring
    have hfd : DifferentiableAt ℂ f (z + w) :=
      hf.differentiableAt (isOpen_ball.mem_nhds hmem)
    have hlin : DifferentiableAt ℂ (fun w : ℂ => z + w) w :=
      (differentiableAt_const z).add differentiableAt_id
    exact (hfd.comp w hlin).sub_const (f z)
  -- `g` maps the ball into the half-plane `Re ≤ M'`
  have hg_maps : Set.MapsTo g (ball (0 : ℂ) ρ) {w : ℂ | w.re ≤ M'} := by
    intro w hw
    simp only [Set.mem_ofPred_eq, hgdef, sub_re]
    have hwR : ‖w‖ < ρ := mem_ball_zero_iff.mp hw
    have hmem : z + w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
        _ < ‖z‖ + ρ := by linarith
        _ = R := by rw [hρdef]; ring
    have hlt := hf₁ (z + w) hmem
    have : (f (z + w)).re - (f z).re ≤ M - (f z).re := by linarith
    exact this
  -- Borel–Carathéodory value bound for `g`
  have hbc : ∀ w ∈ ball (0 : ℂ) ρ, ‖g w‖ ≤ 2 * M' * ‖w‖ / (ρ - ‖w‖) := by
    intro w hw
    refine Complex.borelCaratheodory_zero (f := g) (R := ρ) (M := M') hM' ?_ hg_maps hρ hw ?_
    · intro x hx
      exact (hg_deriv x hx).differentiableWithinAt
    · simp [hgdef]
  -- derivative of `g` at `0`
  have hfd0 : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_ball.mem_nhds hz)
  have hlin : HasDerivAt (fun w : ℂ => z + w) (1 : ℂ) 0 :=
    (hasDerivAt_id' (x := (0 : ℂ))).const_add z
  have hcomp : HasDerivAt (fun w : ℂ => f (z + w)) (deriv f z) 0 := by
    have h1 : HasDerivAt f (deriv f z) (z + 0) := by simpa using hfd0.hasDerivAt
    have h := HasDerivAt.comp (0 : ℂ) h1 hlin
    simpa [Function.comp_def] using h
  have hg_hasDeriv : HasDerivAt g (deriv f z) 0 := by
    simpa [hgdef] using hcomp.sub_const (f z)
  have hg0 : g 0 = 0 := by simp [hgdef]
  have htend : Tendsto (fun w : ℂ => g w / w) (𝓝[≠] 0) (𝓝 (deriv f z)) := by
    have h := hg_hasDeriv.tendsto_slope_zero
    have heq : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ),
        w⁻¹ • (g (0 + w) - g 0) = g w / w :=
      Eventually.of_forall fun w => by
        simp [hg0, smul_eq_mul, div_eq_inv_mul, mul_comm]
    exact h.congr' heq
  -- the comparison bound tends to `2 * M' / ρ`
  have hnorm_tend : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hcont : Tendsto (fun w : ℂ => ‖w‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ))
    exact hcont.mono_left nhdsWithin_le_nhds
  have hden_tend : Tendsto (fun w : ℂ => ρ - ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x := ρ) (f := 𝓝[≠] (0 : ℂ))).sub hnorm_tend
  have hH_tend : Tendsto (fun w : ℂ => 2 * M' / (ρ - ‖w‖)) (𝓝[≠] (0 : ℂ))
      (𝓝 (2 * M' / ρ)) := by
    have h := (tendsto_const_nhds (x := 2 * M') (f := 𝓝[≠] (0 : ℂ))).div hden_tend hρ.ne'
    have hfun : ((fun _ : ℂ => 2 * M') / fun w : ℂ => ρ - ‖w‖) =
        fun w : ℂ => 2 * M' / (ρ - ‖w‖) := by
      funext w; rfl
    rwa [hfun] at h
  have hev : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), ‖g w / w‖ ≤ 2 * M' / (ρ - ‖w‖) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
      with w hw hw0
    have hgw := hbc w hw
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hden : 0 < ρ - ‖w‖ := by linarith [mem_ball_zero_iff.mp hw]
    rw [norm_div]
    calc ‖g w‖ / ‖w‖ ≤ (2 * M' * ‖w‖ / (ρ - ‖w‖)) / ‖w‖ := by gcongr
      _ = 2 * M' / (ρ - ‖w‖) := by
        field_simp
  have hle : ‖deriv f z‖ ≤ 2 * M' / ρ :=
    le_of_tendsto_of_tendsto htend.norm hH_tend hev
  simpa [hM'def, hρdef] using hle

/-- **Centred Borel–Carathéodory derivative estimate.**  If `f` is holomorphic on the ball
`‖w - a‖ < R` and `Re (f w) < M` there, then `‖deriv f a‖ ≤ 2 * (M - (f a).re) / R`. -/
theorem borelCaratheodory_deriv_center {f : ℂ → ℂ} {a : ℂ} {M R : ℝ} (hM : 0 < M)
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball a R))
    (hf₁ : ∀ x ∈ ball a R, (f x).re < M) :
    ‖deriv f a‖ ≤ 2 * (M - (f a).re) / R := by
  set F : ℂ → ℂ := fun w => f (a + w) with hFdef
  have hF_diff : DifferentiableOn ℂ F (ball 0 R) := by
    intro w hw
    have hmem : a + w ∈ ball a R := by
      rw [mem_ball]
      have h := mem_ball_zero_iff.mp hw
      simpa [add_sub_cancel_left] using h
    have hfd : DifferentiableAt ℂ f (a + w) :=
      hf.differentiableAt (isOpen_ball.mem_nhds hmem)
    have hlin : DifferentiableAt ℂ (fun w : ℂ => a + w) w :=
      (differentiableAt_const a).add differentiableAt_id
    exact (hfd.comp w hlin).differentiableWithinAt
  have hF_re : ∀ x ∈ ball (0 : ℂ) R, (F x).re < M := by
    intro x hx
    have hmem : a + x ∈ ball a R := by
      rw [mem_ball]
      have h := mem_ball_zero_iff.mp hx
      simpa [add_sub_cancel_left] using h
    exact hf₁ (a + x) hmem
  have hmain := borelCaratheodory_deriv hM hR hF_diff hF_re (mem_ball_self hR)
  have hderiv : deriv F 0 = deriv f a := by
    have hfd0 : DifferentiableAt ℂ f a := hf.differentiableAt (ball_mem_nhds a hR)
    have hlin : HasDerivAt (fun w : ℂ => a + w) (1 : ℂ) 0 :=
      (hasDerivAt_id' (x := (0 : ℂ))).const_add a
    have hcomp : HasDerivAt F (deriv f a) 0 := by
      have h1 : HasDerivAt f (deriv f a) (a + 0) := by simpa using hfd0.hasDerivAt
      have h := HasDerivAt.comp (0 : ℂ) h1 hlin
      simpa [hFdef, Function.comp_def] using h
    simpa using hcomp.deriv
  rw [hderiv] at hmain
  simpa [hFdef, norm_zero] using hmain

end

end PowerfulDensityZ6
