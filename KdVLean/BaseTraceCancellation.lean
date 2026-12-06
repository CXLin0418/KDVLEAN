import KdVLean.PolarizedSandwichTrace

/-!
# The exceptional degree-one and degree-two trace cancellations

The degree-two calculation uses the proved full complex polarized trace formula,
the real-profile Fourier symmetry, and absolute integrability. Degree one uses
the exceptional trace-class formula and Schwartz integration by parts.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap ComplexConjugate

namespace KdV

/-- The polarized Airy integrand is the source imaginary multiple of a real odd function. -/
theorem airy_polarized_integrand (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (ξ : ℝ) :
    conj (angularFourierSchwartz (schwartzComplexify q) ξ) *
      angularFourierSchwartz
        (schwartzComplexify (-schwartz_deriv (schwartz_deriv (schwartz_deriv q)))) ξ /
          ((ξ ^ 2 + 4 * κ ^ 2 : ℝ) : ℂ) =
      Complex.I * ((ξ ^ 3 * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
        (ξ ^ 2 + 4 * κ ^ 2) : ℝ) : ℂ) := by
  rw [angularFourierSchwartz_airy_pairing]
  simp [mul_div_assoc, mul_assoc]

/-- For positive kappa the scalar odd Airy integrand is absolutely integrable. -/
theorem integrable_airy_fourier (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    Integrable (fun ξ : ℝ => ξ ^ 3 * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
      (ξ ^ 2 + 4 * κ ^ 2)) := by
  have hi := (integrable_polarized_schwartz_resolvent κ hκ q
    (-schwartz_deriv (schwartz_deriv (schwartz_deriv q)))).im
  change Integrable (fun ξ : ℝ =>
    (conj (angularFourierSchwartz (schwartzComplexify q) ξ) *
      angularFourierSchwartz
        (schwartzComplexify (-schwartz_deriv (schwartz_deriv (schwartz_deriv q)))) ξ /
          ((ξ ^ 2 + 4 * κ ^ 2 : ℝ) : ℂ)).im) at hi
  simpa only [airy_polarized_integrand, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add] using hi

/-- The actual degree-two Airy trace has exactly the source Fourier coefficient and sign. -/
theorem ofReal_T_two_airy_fourier (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    (T κ hκ q 2 (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) : ℂ) =
      Complex.I / (κ : ℂ) *
        ((∫ ξ : ℝ, ξ ^ 3 * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
          (ξ ^ 2 + 4 * κ ^ 2) : ℝ) : ℂ) := by
  rw [ofReal_T_two_fourier]
  simp_rw [airy_polarized_integrand]
  rw [integral_const_mul, integral_complex_ofReal]
  ring

/-- K08: the degree-two Airy trace vanishes for every real Schwartz profile. -/
theorem T_two_airy_eq_zero (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    T κ hκ q 2 (-schwartz_deriv (schwartz_deriv (schwartz_deriv q))) = 0 := by
  apply Complex.ofReal_injective
  rw [ofReal_T_two_airy_fourier, integral_airy_fourier_eq_zero, Complex.ofReal_zero, mul_zero]

/-- K08: the exceptional degree-one nonlinear trace vanishes by Schwartz integration by parts. -/
theorem T_one_nonlinear_eq_zero (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    T κ hκ q 1 (schwartzNonlinearKdV q) = 0 := by
  simp [schwartzNonlinearKdV, integral_const_mul,
    schwartz_integral_mul_deriv_self_eq_zero]

end KdV
