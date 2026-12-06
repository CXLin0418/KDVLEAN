import KdVLean.OperatorIdeals.KernelIsometry

/-!
# Adjoint kernels

The adjoint of the actual integral operator is obtained by swapping the kernel
variables and conjugating. The scalar double pairing is absolutely integrable
before applying Fubini. No diagonal value of an L² kernel is used.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProduct

namespace KdV.OperatorIdeals

variable {ι α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- The tensor product of two square-integrable scalar functions is square-integrable. -/
theorem memLp_tensor {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun z : α × α => f z.1 * g z.2) 2 (μ.prod μ) := by
  apply (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr
  simpa [norm_mul, mul_pow] using hf.norm.integrable_sq.mul_prod hg.norm.integrable_sq

/-- The double integral defining the scalar operator pairing is absolutely integrable. -/
theorem integrable_kernel_pairing {K : α × α → ℂ} {f g : α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => K z * f z.2 * conj (g z.1)) (μ.prod μ) := by
  simpa [Pi.mul_def, mul_assoc, mul_left_comm, mul_comm] using
    hK.integrable_mul (memLp_tensor hg.star hf)

/-- The actual bounded operator has the scalar double-integral pairing of its kernel. -/
theorem inner_kernelOperator {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (f g : Lp ℂ 2 μ) :
    inner ℂ g (kernelOperator hK f) =
      ∫ z, K z * f z.2 * conj (g z.1) ∂μ.prod μ := by
  rw [L2.inner_def, integral_prod _ (integrable_kernel_pairing hK (Lp.memLp f) (Lp.memLp g))]
  apply integral_congr_ae
  filter_upwards [kernelLp_coeFn hK f] with x hx
  simp [kernelOperator_apply, hx, kernelApply, integral_mul_const]

/-- The adjoint kernel has its two variables swapped and its scalar conjugated. -/
def adjointKernel (K : α × α → ℂ) (z : α × α) : ℂ := conj (K z.swap)

/-- Swapping variables and conjugating preserves square integrability. -/
theorem memLp_adjointKernel {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    MemLp (adjointKernel K) 2 (μ.prod μ) := by
  exact (hK.comp_measurePreserving Measure.measurePreserving_swap).star

/-- The operator of the conjugated swapped kernel is the actual bounded adjoint. -/
theorem kernelOperator_adjoint {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    kernelOperator (memLp_adjointKernel hK) = (kernelOperator hK)† := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun f g => ?_)
  rw [← inner_conj_symm (kernelOperator (memLp_adjointKernel hK) f) g,
    inner_kernelOperator, inner_kernelOperator, ← integral_conj]
  simpa [adjointKernel, map_mul, mul_assoc, mul_left_comm, mul_comm] using
    (integral_prod_swap (μ := μ) (ν := μ) (fun z => K z * g z.2 * conj (f z.1)))

variable [IsSeparable μ]

/-- The concrete HS adjoint is represented by the conjugated swapped kernel. -/
theorem adjointColumns_kernelColumns (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    adjointColumns b (kernelColumns b hK) = kernelColumns b (memLp_adjointKernel hK) := by
  apply toOperator_injective b
  simpa using (kernelOperator_adjoint hK).symm

end KdV.OperatorIdeals
