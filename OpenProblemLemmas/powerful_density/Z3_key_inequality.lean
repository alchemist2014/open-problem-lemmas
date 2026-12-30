module

public import Mathlib

@[expose] public section

open Complex
open scoped LSeries.notation

namespace PowerfulDensityZ3

/-- Z3: the key 3-4-1 inequality of the classical zero-free region.
For `sigma > 1` and real `t`,
`3 log |zeta(sigma)| + 4 log |zeta(sigma + i t)| + log |zeta(sigma + 2 i t)| >= 0`.
(Here `|z|` is the complex norm `‖z‖`; Mathlib v4.33.1 has no `Complex.abs`.)
The proof takes the public Mathlib inequality
`DirichletCharacter.norm_LSeries_product_ge_one` for the trivial character
mod 1, rewrites its L-series as `riemannZeta` via `LSeries_modOne_eq` and
`LSeries_one_eq_riemannZeta`, and takes logarithms. -/
theorem zeta_key_inequality (sigma : ℝ) (hsigma : 1 < sigma) (t : ℝ) :
    0 ≤ 3 * Real.log ‖riemannZeta (sigma : ℂ)‖ +
        4 * Real.log ‖riemannZeta ((sigma : ℂ) + Complex.I * (t : ℂ))‖ +
        Real.log ‖riemannZeta ((sigma : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
  set x : ℝ := sigma - 1 with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have h := DirichletCharacter.norm_LSeries_product_ge_one (N := 1)
    (χ := (1 : DirichletCharacter ℂ 1)) hx0 t
  simp only [one_pow] at h
  rw [DirichletCharacter.LSeries_modOne_eq] at h
  have hre0 : 1 < ((1 : ℂ) + (x : ℂ)).re := by
    simp only [add_re, one_re, ofReal_re]; linarith
  have hre1 : 1 < ((1 : ℂ) + (x : ℂ) + Complex.I * (t : ℂ)).re := by
    simp only [add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_self,
      add_zero, zero_mul]; linarith
  have hre2 : 1 < ((1 : ℂ) + (x : ℂ) + 2 * Complex.I * (t : ℂ)).re := by
    simp only [add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_self,
      add_zero, zero_mul, re_ofNat, im_ofNat, mul_one]; linarith
  rw [LSeries_one_eq_riemannZeta hre0, LSeries_one_eq_riemannZeta hre1,
    LSeries_one_eq_riemannZeta hre2] at h
  have h_eq0 : (1 : ℂ) + (x : ℂ) = (sigma : ℂ) := by
    rw [hx]; push_cast; ring
  rw [h_eq0] at h
  have hlog : 0 ≤ Real.log ‖riemannZeta (sigma : ℂ) ^ 3 *
      riemannZeta ((sigma : ℂ) + Complex.I * (t : ℂ)) ^ 4 *
      riemannZeta ((sigma : ℂ) + 2 * Complex.I * (t : ℂ))‖ := Real.log_nonneg h
  have ha : ‖riemannZeta (sigma : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hsigma))
  have hb : ‖riemannZeta ((sigma : ℂ) + Complex.I * (t : ℂ))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, add_zero]; linarith))
  have hc : ‖riemannZeta ((sigma : ℂ) + 2 * Complex.I * (t : ℂ))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_self,
        re_ofNat, im_ofNat, mul_one]; linarith))
  simp only [norm_mul, norm_pow] at hlog
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 4 hb)) hc,
    Real.log_mul (pow_ne_zero 3 ha) (pow_ne_zero 4 hb),
    Real.log_pow, Real.log_pow] at hlog
  simpa using hlog

end PowerfulDensityZ3
