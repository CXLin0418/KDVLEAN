import KdVLean.SchwartzFourier
import KdVLean.SchwartzCalculus
import Mathlib.MeasureTheory.Group.Integral

/-!
# Reality symmetry in the source Fourier convention

Real Schwartz profiles have conjugate-reflected angular Fourier transforms.
This supplies the even squared modulus and the odd Fourier integral in the
degree-two Airy trace calculation, with the normalization kept explicit.
-/

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap ComplexConjugate

namespace KdV

/-- Real-valuedness gives conjugate reflection in the exact angular Fourier convention. -/
theorem angularFourierSchwartz_real_neg (q : 𝓢(ℝ, ℝ)) (ξ : ℝ) :
    angularFourierSchwartz (schwartzComplexify q) (-ξ) =
      conj (angularFourierSchwartz (schwartzComplexify q) ξ) := by
  simp [angularFourierSchwartz_eq_integral, Complex.real_smul, ← integral_conj,
    ← Complex.exp_conj]

/-- The squared Fourier modulus of a real Schwartz profile is even. -/
theorem angularFourierSchwartz_real_norm_sq_even (q : 𝓢(ℝ, ℝ)) :
    Function.Even (fun ξ => ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2) := by
  intro ξ
  simp [angularFourierSchwartz_real_neg]

/-- The Airy direction has the source positive i-xi-cubed Fourier multiplier. -/
theorem angularFourierSchwartz_airy (q : 𝓢(ℝ, ℝ)) (ξ : ℝ) :
    angularFourierSchwartz
      (schwartzComplexify (-schwartz_deriv (schwartz_deriv (schwartz_deriv q)))) ξ =
      Complex.I * (ξ : ℂ) ^ 3 * angularFourierSchwartz (schwartzComplexify q) ξ := by
  simp [schwartz_deriv, fourier_deriv_schwartz]
  ring_nf
  simp

/-- The polarized Airy numerator is exactly i times xi cubed times the squared modulus. -/
theorem angularFourierSchwartz_airy_pairing (q : 𝓢(ℝ, ℝ)) (ξ : ℝ) :
    conj (angularFourierSchwartz (schwartzComplexify q) ξ) *
      angularFourierSchwartz
        (schwartzComplexify (-schwartz_deriv (schwartz_deriv (schwartz_deriv q)))) ξ =
      Complex.I * (ξ : ℂ) ^ 3 * (‖angularFourierSchwartz (schwartzComplexify q) ξ‖ : ℂ) ^ 2 := by
  rw [angularFourierSchwartz_airy, mul_left_comm, Complex.conj_mul']

/-- The real Fourier integrand in the Airy trace is odd. -/
theorem airy_fourier_integrand_odd (κ : ℝ) (q : 𝓢(ℝ, ℝ)) :
    Function.Odd (fun ξ : ℝ => ξ ^ 3 * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
      (ξ ^ 2 + 4 * κ ^ 2)) := by
  intro ξ
  simp [angularFourierSchwartz_real_neg, pow_succ, neg_div]

/-- Reflection cancels the odd scalar Fourier integral used in the Airy trace. -/
theorem integral_airy_fourier_eq_zero (κ : ℝ) (q : 𝓢(ℝ, ℝ)) :
    (∫ ξ : ℝ, ξ ^ 3 * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
      (ξ ^ 2 + 4 * κ ^ 2)) = 0 := by
  have hr := integral_neg_eq_self
    (fun ξ : ℝ => ξ ^ 3 * ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
      (ξ ^ 2 + 4 * κ ^ 2)) volume
  have ho := integral_congr_ae (μ := (volume : Measure ℝ))
    (Eventually.of_forall (airy_fourier_integrand_odd κ q))
  rw [integral_neg] at ho
  linarith

end KdV
