import KdVLean.ResolventSchwartz
import KdVLean.FourierProduct
import KdVLean.ResolventIntegral
import KdVLean.OperatorIdeals.KernelIsometry
import KdVLean.OperatorIdeals.UnitaryConjugation
import Mathlib.MeasureTheory.Group.Prod

/-!
# The Fourier kernel of the actual Schwartz sandwich

The kernel uses the source angular Fourier transform and the already proved
positive-κ symbols. Its identification and Hilbert–Schmidt norm are concrete
obligations, not fields of an assumed operator interface.
-/

noncomputable section

open MeasureTheory Filter KdV.OperatorIdeals
open scoped SchwartzMap

namespace KdV

/-- The source Fourier-side kernel, expressed using the explicit square-root symbols. -/
def sandwichFourierKernel (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (z : ℝ × ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi))⁻¹ •
    (sqrtR0Symbol κ hκ z.1 * angularFourierSchwartz (schwartzComplexify q) (z.1 - z.2) *
      sqrtR0Symbol κ hκ z.2)

/-- The kernel is exactly the displayed source formula. -/
theorem sandwichFourierKernel_apply (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) (ξ η : ℝ) :
    sandwichFourierKernel κ hκ q (ξ, η) = (Real.sqrt (2 * Real.pi))⁻¹ •
      (angularFourierSchwartz (schwartzComplexify q) (ξ - η) /
        ((Real.sqrt (ξ ^ 2 + κ ^ 2) : ℂ) * (Real.sqrt (η ^ 2 + κ ^ 2) : ℂ))) := by
  simp [sandwichFourierKernel, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The explicit Fourier kernel is continuous. -/
theorem continuous_sandwichFourierKernel (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    Continuous (sandwichFourierKernel κ hκ q) := by
  unfold sandwichFourierKernel
  fun_prop

/-- The squared kernel norm, with the normalization and resolvent weights explicit. -/
theorem norm_sandwichFourierKernel_sq (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ))
    (z : ℝ × ℝ) :
    ‖sandwichFourierKernel κ hκ q z‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ‖angularFourierSchwartz (schwartzComplexify q) (z.1 - z.2)‖ ^ 2 *
        (z.1 ^ 2 + κ ^ 2)⁻¹ * (z.2 ^ 2 + κ ^ 2)⁻¹ := by
  simp only [sandwichFourierKernel, norm_smul, norm_mul, mul_pow, sqrtR0Symbol_apply,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_inv, inv_pow]
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi),
    Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + κ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ z.2 ^ 2 + κ ^ 2)]
  ring

/-- Square-integrability follows from the Schwartz Fourier bound and integrable weights. -/
theorem integrable_norm_sandwichFourierKernel_sq (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) :
    Integrable (fun z => ‖sandwichFourierKernel κ hκ q z‖ ^ 2) (volume.prod volume) := by
  refine (((integrable_resolvent_weight hκ).mul_prod
    (integrable_resolvent_weight hκ)).const_mul
      ((2 * Real.pi)⁻¹ *
        ‖(angularFourierSchwartz (schwartzComplexify q)).toBoundedContinuousFunction‖ ^ 2)).mono_nonneg
        ((continuous_sandwichFourierKernel κ hκ q).norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => sq_nonneg _) ?_
  filter_upwards [] with z
  rw [norm_sandwichFourierKernel_sq, ← mul_assoc]
  gcongr
  exact (angularFourierSchwartz (schwartzComplexify q)).toBoundedContinuousFunction.norm_coe_le_norm _

/-- The source Fourier kernel belongs to the actual product-measure L² space. -/
theorem sandwichFourierKernel_memLp (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    MemLp (sandwichFourierKernel κ hκ q) 2 (volume.prod volume) := by
  exact (memLp_two_iff_integrable_sq_norm
    (continuous_sandwichFourierKernel κ hκ q).aestronglyMeasurable).mpr
      (integrable_norm_sandwichFourierKernel_sq κ hκ q)

private def kernelShear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

/-- The exact integral of the squared Fourier kernel, using the proved R02 integral. -/
theorem integral_norm_sandwichFourierKernel_sq (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) :
    (∫ z, ‖sandwichFourierKernel κ hκ q z‖ ^ 2 ∂volume.prod volume) =
      κ⁻¹ * ∫ ξ, ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
        (ξ ^ 2 + 4 * κ ^ 2) := by
  rw [← (measurePreserving_add_prod (volume : Measure ℝ) volume).integral_comp
    kernelShear.measurableEmbedding (fun z => ‖sandwichFourierKernel κ hκ q z‖ ^ 2)]
  rw [integral_prod (fun z : ℝ × ℝ => ‖sandwichFourierKernel κ hκ q (z.1 + z.2, z.2)‖ ^ 2)
    (by
      simpa [Function.comp_def] using
        (measurePreserving_add_prod (volume : Measure ℝ) volume).integrable_comp_of_integrable
          (integrable_norm_sandwichFourierKernel_sq κ hκ q))]
  simp only [norm_sandwichFourierKernel_sq, add_sub_cancel_right]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp_rw [mul_assoc, integral_const_mul]
  have hw : (∫ a : ℝ, ((ξ + a) ^ 2 + κ ^ 2)⁻¹ * (a ^ 2 + κ ^ 2)⁻¹) =
      2 * Real.pi / (κ * (ξ ^ 2 + 4 * κ ^ 2)) := by
    simpa [one_div, mul_inv, add_comm, mul_comm] using resolvent_weight_convolution hκ ξ
  rw [hw]
  field_simp

/-- The kernel acts by an absolutely integrable integral on every Schwartz Fourier input. -/
theorem integrable_sandwichFourierKernel_mul (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    Integrable (fun η => sandwichFourierKernel κ hκ q (ξ, η) *
      angularFourierSchwartz f η) := by
  simpa [sandwichFourierKernel, sqrtR0Schwartz_fourier_apply, div_eq_mul_inv,
    -angularFourierSchwartz_sqrtR0Schwartz, Pi.smul_def,
    smul_mul_assoc, mul_assoc, mul_comm, mul_left_comm] using
      ((integrable_angularFourier_product (schwartzComplexify q)
        (sqrtR0Schwartz κ hκ f) ξ).const_mul
          (sqrtR0Symbol κ hκ ξ)).smul ((Real.sqrt (2 * Real.pi))⁻¹)

/-- On Schwartz inputs, the actual sandwich has the source Fourier integral kernel. -/
theorem sandwichSchwartz_fourier_kernel (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    angularFourierSchwartz (sqrtR0Schwartz κ hκ
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (schwartzComplexify q)
        (sqrtR0Schwartz κ hκ f))) ξ =
      ∫ η, sandwichFourierKernel κ hκ q (ξ, η) * angularFourierSchwartz f η := by
  rw [sqrtR0Schwartz_fourier_apply, angularFourierSchwartz_mul, ← integral_smul, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp [sandwichFourierKernel, sqrtR0Schwartz_fourier_apply,
    -angularFourierSchwartz_sqrtR0Schwartz, div_eq_mul_inv,
    mul_assoc, mul_comm, mul_left_comm]

/-- The Schwartz integral identity descends to equality of actual L² classes. -/
theorem sandwichSchwartz_fourier_toLp (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    angularFourierL2 (sandwichSchwartz κ hκ q (f.toLp 2 (volume : Measure ℝ))) =
      kernelOperator (sandwichFourierKernel_memLp κ hκ q)
        (angularFourierL2 (f.toLp 2 (volume : Measure ℝ))) := by
  rw [sandwichSchwartz_toLp, angularFourierL2_toLp, angularFourierL2_toLp]
  apply Lp.ext
  filter_upwards [(angularFourierSchwartz (sqrtR0Schwartz κ hκ
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (schwartzComplexify q)
      (sqrtR0Schwartz κ hκ f)))).coeFn_toLp 2 volume,
    kernelLp_coeFn (sandwichFourierKernel_memLp κ hκ q)
      ((angularFourierSchwartz f).toLp 2 volume)] with ξ hS hK
  rw [hS, kernelOperator_apply, hK,
    kernelApply_congr_input _ ((angularFourierSchwartz f).coeFn_toLp 2 volume)]
  exact sandwichSchwartz_fourier_kernel κ hκ q f ξ

/-- Schwartz density identifies the Fourier conjugate on the whole L² space. -/
theorem sandwichSchwartz_fourier (κ : ℝ) (hκ : 0 < κ)
    (q : 𝓢(ℝ, ℝ)) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierL2 (sandwichSchwartz κ hκ q f) =
      kernelOperator (sandwichFourierKernel_memLp κ hκ q) (angularFourierL2 f) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top).induction_on f ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact fun a => sandwichSchwartz_fourier_toLp κ hκ q a

/-- The concrete Hilbert–Schmidt sandwich, transported back by the angular Fourier unitary. -/
def sandwichSchwartzHS (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    HilbertSchmidt ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertSchmidt.conjugate angularFourierL2.symm
    (hs_of_l2_kernel (sandwichFourierKernel_memLp κ hκ q))

/-- The faithful inclusion is the genuine bounded-operator product S q S. -/
@[simp]
theorem inclusion_sandwichSchwartzHS (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    HilbertSchmidt.inclusion ℂ (Lp ℂ 2 (volume : Measure ℝ)) (sandwichSchwartzHS κ hκ q) =
      sandwichSchwartz κ hκ q := by
  ext f : 1
  apply angularFourierL2.injective
  simpa [sandwichSchwartzHS] using (sandwichSchwartz_fourier κ hκ q f).symm

/-- R03: the actual Schwartz sandwich is Hilbert–Schmidt. -/
theorem sandwich_schwartz_hs (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    IsHilbertSchmidt (chosenHilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ)))
      (sandwichSchwartz κ hκ q) := by
  rw [← inclusion_sandwichSchwartzHS]
  exact isHilbertSchmidt_toOperator _ _

/-- R03: the source-normalized exact squared HS norm of the actual Schwartz sandwich. -/
theorem sandwich_schwartz_hsNorm_sq (κ : ℝ) (hκ : 0 < κ) (q : 𝓢(ℝ, ℝ)) :
    ‖sandwichSchwartzHS κ hκ q‖ ^ 2 =
      κ⁻¹ * ∫ ξ, ‖angularFourierSchwartz (schwartzComplexify q) ξ‖ ^ 2 /
        (ξ ^ 2 + 4 * κ ^ 2) := by
  simpa [sandwichSchwartzHS, hsNorm_sq_kernel] using
    integral_norm_sandwichFourierKernel_sq κ hκ q

end KdV
