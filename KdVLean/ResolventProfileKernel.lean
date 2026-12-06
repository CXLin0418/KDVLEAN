import KdVLean.SchwartzTrace
import KdVLean.OperatorIdeals.KernelTrace
import Mathlib.MeasureTheory.Group.Prod

/-!
# Spatial kernels for the profile-weighted resolvent

The source operator R0 q has the explicit kernel G0(x,y) q(y). Its actual
square-integrability and bounded-operator action supply the factors for the
legal cycle traces. Profiles are real Schwartz functions and operators act
on complex L² of the real line.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped SchwartzMap ComplexConjugate

namespace KdV

/-- The source spatial kernel of `R0 q`, with q at the input coordinate. -/
def resolventProfileKernel (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (z : ℝ × ℝ) : ℂ :=
  (freeKernel κ (z.1 - z.2) : ℂ) * (q z.2 : ℂ)

/-- The explicit kernel is continuous, including across the resolvent cusp. -/
theorem continuous_resolventProfileKernel (κ : ℝ) (q : 𝓢(ℝ, ℝ)) :
    Continuous (resolventProfileKernel κ q) := by
  exact (Complex.continuous_ofReal.comp
    ((continuous_freeKernel κ).comp (continuous_fst.sub continuous_snd))).mul
    (Complex.continuous_ofReal.comp (q.continuous.comp continuous_snd))

/-- The squared norm separates after the source's difference-coordinate substitution. -/
theorem norm_resolventProfileKernel_sq (κ : ℝ) (q : 𝓢(ℝ, ℝ)) (z : ℝ × ℝ) :
    ‖resolventProfileKernel κ q z‖ ^ 2 = freeKernel κ (z.1 - z.2) ^ 2 * q z.2 ^ 2 := by
  simp [resolventProfileKernel, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The profile-weighted spatial kernel is square-integrable on the actual product measure. -/
theorem resolventProfileKernel_memLp (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    MemLp (resolventProfileKernel κ q) 2 (volume.prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm
    (continuous_resolventProfileKernel κ q).aestronglyMeasurable).mpr
  simpa [norm_resolventProfileKernel_sq, Function.comp_def] using
    (measurePreserving_sub_prod (volume : Measure ℝ) volume).integrable_comp_of_integrable
      ((memLp_freeKernel κ hκ).integrable_sq.mul_prod (q.memLp 2 volume).integrable_sq)

/-- The concrete integral operator is exactly the existing Fourier resolvent composed with q. -/
theorem kernelOperator_resolventProfileKernel (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    kernelOperator (resolventProfileKernel_memLp κ hκ q) =
      (R0 κ hκ).comp (schwartzL2Multiplier (schwartzComplexify q)) := by
  ext f : 1
  apply Lp.ext
  filter_upwards [kernelLp_coeFn (resolventProfileKernel_memLp κ hκ q) f,
    R0_kernel κ hκ (schwartzL2Multiplier (schwartzComplexify q) f)] with x hK hR
  rw [kernelOperator_apply, ContinuousLinearMap.comp_apply, hK, hR, kernelApply]
  apply integral_congr_ae
  filter_upwards [schwartzL2Multiplier_coeFn (schwartzComplexify q) f] with y hy
  simp [resolventProfileKernel, hy, mul_assoc]

/-- The actual Hilbert–Schmidt realization of `R0 q` from its spatial L² kernel. -/
def resolventProfileHS (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  hs_of_l2_kernel (resolventProfileKernel_memLp κ hκ q)

/-- The spatial HS realization has the intended faithful operator inclusion. -/
@[simp]
theorem inclusion_resolventProfileHS (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (resolventProfileHS κ hκ q) =
      R0 κ hκ * schwartzL2Multiplier (schwartzComplexify q) := by
  rw [resolventProfileHS, inclusion_hs_of_l2_kernel, kernelOperator_resolventProfileKernel,
    ContinuousLinearMap.mul_def]

/-- Every source mixed trace equals the power/product trace of the actual spatial kernels. -/
theorem ofReal_T_eq_kernel_power_trace (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) (n : ℕ) :
    (T κ hκ q (n + 2) h : ℂ) =
      TraceClass.trace ℂ (Lp ℂ 2 (volume : Measure ℝ))
        (tcPowMul (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
          (resolventProfileHS κ hκ q) (resolventProfileHS κ hκ h) n) := by
  apply ofReal_T_eq_resolvent_trace_of_inclusion
  rw [inclusion_tcPowMul]
  change (HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ))
    (resolventProfileHS κ hκ q)) ^ (n + 1) *
    (HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (resolventProfileHS κ hκ h)) = _
  rw [inclusion_resolventProfileHS, inclusion_resolventProfileHS]

/-- The degree-two trace uses the legal paired-kernel formula. -/
theorem ofReal_T_two_eq_paired_kernel (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    (T κ hκ q 2 h : ℂ) =
      ∫ z : ℝ × ℝ, resolventProfileKernel κ q z * resolventProfileKernel κ h z.swap
        ∂volume.prod volume := by
  rw [ofReal_T_eq_kernel_power_trace κ hκ q h 0]
  simpa [tcPowMul, resolventProfileHS, hs_of_l2_kernel] using
    trace_hsProduct_kernelColumns (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
      (resolventProfileKernel_memLp κ hκ q) (resolventProfileKernel_memLp κ hκ h)

/-- Absolute integrability of the source degree-two cycle, in its stated coordinate order. -/
theorem integrable_two_cycle_kernel (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    Integrable (fun z : ℝ × ℝ =>
      freeKernel κ (z.1 - z.2) * freeKernel κ (z.2 - z.1) * q z.1 * h z.2)
      (volume.prod volume) := by
  simpa [resolventProfileKernel, ← Complex.ofReal_mul, mul_assoc, mul_comm, mul_left_comm] using
    (integrable_kernel_product (resolventProfileKernel_memLp κ hκ h)
      (resolventProfileKernel_memLp κ hκ q)).re

/-- The source's degree-two cycle formula, obtained by a measure-preserving coordinate swap. -/
theorem T_two_eq_cycle_integral (κ : ℝ) (hκ : 0 < κ) (q h : 𝓢(ℝ, ℝ)) :
    T κ hκ q 2 h =
      ∫ z : ℝ × ℝ,
        freeKernel κ (z.1 - z.2) * freeKernel κ (z.2 - z.1) * q z.1 * h z.2
        ∂volume.prod volume := by
  apply Complex.ofReal_injective
  rw [ofReal_T_two_eq_paired_kernel, ← integral_prod_swap
    (fun z : ℝ × ℝ => resolventProfileKernel κ q z * resolventProfileKernel κ h z.swap)]
  simp [resolventProfileKernel, ← Complex.ofReal_mul, integral_complex_ofReal,
    mul_assoc, mul_comm, mul_left_comm]

end KdV
