import KdVLean.FourierReality
import KdVLean.SchwartzTrace
import KdVLean.OperatorIdeals.KernelTrace

/-!
# The polarized Fourier formula for the actual degree-two trace

The two genuine Hilbert–Schmidt sandwich kernels give a legal product trace.
Their absolutely integrable pairing is evaluated with the source normalization
and the proved resolvent convolution integral.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped SchwartzMap ComplexConjugate

namespace KdV

/-- The Fourier kernel of a real profile is conjugate symmetric. -/
theorem sandwichFourierKernel_swap (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (z : ℝ × ℝ) :
    sandwichFourierKernel κ hκ q z.swap = conj (sandwichFourierKernel κ hκ q z) := by
  have hr := angularFourierSchwartz_real_neg q (z.1 - z.2)
  simp only [neg_sub] at hr
  simp [sandwichFourierKernel, hr, Complex.real_smul, mul_assoc, mul_comm, mul_left_comm]

/-- The polarized pairing is absolutely integrable, since both kernels are in L². -/
theorem integrable_sandwichFourierKernel_pair (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    Integrable (fun z => conj (sandwichFourierKernel κ hκ q z) *
      sandwichFourierKernel κ hκ h z) (volume.prod volume) := by
  simpa [sandwichFourierKernel_swap, mul_comm] using
    integrable_kernel_product (sandwichFourierKernel_memLp κ hκ h)
      (sandwichFourierKernel_memLp κ hκ q)

/-- The actual complex degree-two trace is the legal polarized Fourier-kernel pairing. -/
theorem ofReal_T_two_eq_kernel_pair (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    (T κ hκ q 2 h : ℂ) =
      ∫ z, conj (sandwichFourierKernel κ hκ q z) *
        sandwichFourierKernel κ hκ h z ∂volume.prod volume := by
  rw [ofReal_T, TTraceClass, tcPowMul, hsPowSucc_zero, trace_hsProduct_comm,
    A_schwartz, A_schwartz]
  simpa [sandwichSchwartzHS, HilbertSchmidt.product, sandwichFourierKernel_swap, mul_comm] using
    (HilbertSchmidt.trace_product_conjugate angularFourierL2.symm
      (hs_of_l2_kernel (sandwichFourierKernel_memLp κ hκ h))
      (hs_of_l2_kernel (sandwichFourierKernel_memLp κ hκ q))).trans
        (trace_kernel_product (sandwichFourierKernel_memLp κ hκ h)
          (sandwichFourierKernel_memLp κ hκ q))

/-- Expansion of the pairing keeps the Fourier normalization and both resolvent weights. -/
theorem sandwichFourierKernel_pair (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (z : ℝ × ℝ) :
    conj (sandwichFourierKernel κ hκ q z) * sandwichFourierKernel κ hκ h z =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (conj (angularFourierSchwartz (schwartzComplexify q) (z.1 - z.2)) *
          angularFourierSchwartz (schwartzComplexify h) (z.1 - z.2)) *
        (((z.1 ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ) * (((z.2 ^ 2 + κ ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp only [sandwichFourierKernel, Complex.real_smul, sqrtR0Symbol_apply, map_mul,
    Complex.conj_ofReal]
  ring_nf
  simp only [← Complex.ofReal_pow, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ Real.pi * 2),
    Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + κ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ κ ^ 2 + z.2 ^ 2)]
  simp [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv]

/-- The inner integral after the measure-preserving Fourier shear is explicit. -/
theorem integral_sandwichFourierKernel_pair_slice (κ : ℝ) (hκ : 0 < κ)
    (q h : 𝓢(ℝ, ℝ)) (ξ : ℝ) :
    (∫ η : ℝ, conj (sandwichFourierKernel κ hκ q (ξ + η, η)) *
      sandwichFourierKernel κ hκ h (ξ + η, η)) =
      (κ : ℂ)⁻¹ * (conj (angularFourierSchwartz (schwartzComplexify q) ξ) *
        angularFourierSchwartz (schwartzComplexify h) ξ) / ((ξ ^ 2 + 4 * κ ^ 2 : ℝ) : ℂ) := by
  simp only [sandwichFourierKernel_pair, add_sub_cancel_right]
  simp_rw [mul_assoc, ← Complex.ofReal_mul, integral_const_mul, integral_complex_ofReal]
  have hw : (∫ a : ℝ, ((ξ + a) ^ 2 + κ ^ 2)⁻¹ * (a ^ 2 + κ ^ 2)⁻¹) =
      2 * Real.pi / (κ * (ξ ^ 2 + 4 * κ ^ 2)) := by
    simpa [one_div, mul_inv, add_comm, mul_comm] using resolvent_weight_convolution hκ ξ
  rw [hw]
  push_cast
  field_simp

private def polarizedKernelShear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).trans
    ((MeasurableEquiv.shearSubRight ℝ).symm.trans MeasurableEquiv.prodComm)

/-- The Fourier shear preserves absolute integrability of the actual kernel pairing. -/
theorem integrable_sandwichFourierKernel_pair_shear (κ : ℝ) (hκ : 0 < κ)
    (q h : 𝓢(ℝ, ℝ)) :
    Integrable (fun z : ℝ × ℝ => conj (sandwichFourierKernel κ hκ q (z.1 + z.2, z.2)) *
      sandwichFourierKernel κ hκ h (z.1 + z.2, z.2)) (volume.prod volume) := by
  simpa [Function.comp_def] using
    (measurePreserving_add_prod (volume : Measure ℝ) volume).integrable_comp_of_integrable
      (integrable_sandwichFourierKernel_pair κ hκ q h)

/-- The one-dimensional polarized Fourier integrand is absolutely integrable. -/
theorem integrable_polarized_schwartz_resolvent (κ : ℝ) (hκ : 0 < κ)
    (q h : 𝓢(ℝ, ℝ)) :
    Integrable (fun ξ : ℝ =>
      conj (angularFourierSchwartz (schwartzComplexify q) ξ) *
        angularFourierSchwartz (schwartzComplexify h) ξ / ((ξ ^ 2 + 4 * κ ^ 2 : ℝ) : ℂ)) := by
  have hi := (integrable_sandwichFourierKernel_pair_shear κ hκ q h).integral_prod_left
  simpa [integral_sandwichFourierKernel_pair_slice, ← mul_div_assoc, ← mul_assoc, hκ.ne'] using
    hi.const_mul (κ : ℂ)

/-- The full complex polarized source formula for the actual degree-two trace. -/
theorem ofReal_T_two_fourier (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    (T κ hκ q 2 h : ℂ) = (κ : ℂ)⁻¹ *
      ∫ ξ : ℝ, conj (angularFourierSchwartz (schwartzComplexify q) ξ) *
        angularFourierSchwartz (schwartzComplexify h) ξ / ((ξ ^ 2 + 4 * κ ^ 2 : ℝ) : ℂ) := by
  rw [ofReal_T_two_eq_kernel_pair,
    ← (measurePreserving_add_prod (volume : Measure ℝ) volume).integral_comp
      polarizedKernelShear.measurableEmbedding
        (fun z => conj (sandwichFourierKernel κ hκ q z) * sandwichFourierKernel κ hκ h z)]
  rw [integral_prod _ (integrable_sandwichFourierKernel_pair_shear κ hκ q h)]
  simp_rw [integral_sandwichFourierKernel_pair_slice, mul_div_assoc, integral_const_mul]

end KdV
