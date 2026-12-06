import KdVLean.FourierNormalization
import Mathlib.Analysis.Fourier.Convolution

/-!
# Products in the source angular Fourier normalization

The Schwartz product formula is obtained from the pinned convolution theorem,
with the source amplitude and frequency rescaling accounted for explicitly.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Convolution

namespace KdV

private theorem pinned_fourier_twice (q : 𝓢(ℝ, ℂ)) (x : ℝ) :
    𝓕 (𝓕 q) x = q (-x) := by
  simpa [SchwartzMap.fourierInv_apply_eq, -fourierInv_fourier_eq] using
    congrArg (fun p : 𝓢(ℝ, ℂ) => p (-x)) (fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) q)

private theorem pinned_fourier_mul (q f : 𝓢(ℝ, ℂ)) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) q f) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 q) := by
  apply (fourierCLE ℂ 𝓢(ℝ, ℂ)).injective
  ext x
  simp [SchwartzMap.fourier_convolution, pinned_fourier_twice, mul_comm]

private theorem angularRescale_convolution (q f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularRescale (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f q) ξ =
      (Real.sqrt (2 * Real.pi))⁻¹ •
        ∫ η : ℝ, angularRescale q (ξ - η) * angularRescale f η := by
  simp only [angularRescale_apply, SchwartzMap.convolution_apply, convolution_def,
    ContinuousLinearMap.mul_apply', smul_mul_assoc, mul_smul_comm, smul_smul, integral_smul]
  simp_rw [sub_div]
  rw [Measure.integral_comp_div (fun η => q (ξ / (2 * Real.pi) - η) * f η) (2 * Real.pi),
    abs_of_pos Real.two_pi_pos, smul_smul, ← pow_two, inv_pow,
    Real.sq_sqrt Real.two_pi_pos.le, mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', mul_one]
  simp [mul_comm]

/-- The exact angular-frequency product formula, including its normalization. -/
theorem angularFourierSchwartz_mul (q f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularFourierSchwartz (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) q f) ξ =
      (Real.sqrt (2 * Real.pi))⁻¹ •
        ∫ η : ℝ, angularFourierSchwartz q (ξ - η) * angularFourierSchwartz f η := by
  simpa [angularFourierSchwartz, pinned_fourier_mul] using
    angularRescale_convolution (𝓕 q) (𝓕 f) ξ

/-- The convolution integrand in the product formula is integrable at every frequency. -/
theorem integrable_angularFourier_product (q f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    Integrable (fun η : ℝ => angularFourierSchwartz q (ξ - η) * angularFourierSchwartz f η)
      volume := by
  simpa [ConvolutionExistsAt, mul_comm] using
    ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℂ ℂ)
      ((angularFourierSchwartz f).memLp 2 volume) ((angularFourierSchwartz q).memLp 2 volume) ξ

end KdV
