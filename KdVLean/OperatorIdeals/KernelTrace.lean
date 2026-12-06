import KdVLean.OperatorIdeals.KernelAdjoint
import KdVLean.OperatorIdeals.TraceCyclicity

/-!
# The paired-kernel product trace

Two L² kernels give an actual trace-class operator product. Its trace is their
absolutely integrable paired-kernel integral, with the second kernel's variables
swapped. This is not a trace formula for the diagonal of an arbitrary L² kernel.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace KdV.OperatorIdeals

variable {ι α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- The paired-kernel integrand of a two-HS product is absolutely integrable. -/
theorem integrable_kernel_product {K L : α × α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    Integrable (fun z => K z * L z.swap) (μ.prod μ) := by
  exact hK.integrable_mul (hL.comp_measurePreserving Measure.measurePreserving_swap)

variable [IsSeparable μ]

/-- The actual trace-class product of two kernel operators has the paired-kernel trace. -/
theorem trace_hsProduct_kernelColumns (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {K L : α × α → ℂ} (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    TraceClass.trace ℂ (Lp ℂ 2 μ) (hsProduct b (kernelColumns b hK) (kernelColumns b hL)) =
      ∫ z, K z * L z.swap ∂μ.prod μ := by
  rw [trace_hsProduct, ← lp.inner_eq_tsum, adjointColumns_kernelColumns, inner_kernelColumns]
  simp [adjointKernel, mul_comm]

end KdV.OperatorIdeals

namespace KdV

open OperatorIdeals

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] [IsSeparable μ]

/-- The product of the concrete HS kernel operators has the absolutely integrable kernel trace. -/
theorem trace_kernel_product {K L : α × α → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) (hL : MemLp L 2 (μ.prod μ)) :
    TraceClass.trace ℂ (Lp ℂ 2 μ)
      (HilbertSchmidt.product ℂ (Lp ℂ 2 μ) (hs_of_l2_kernel hK) (hs_of_l2_kernel hL)) =
      ∫ z, K z * L z.swap ∂μ.prod μ := by
  exact trace_hsProduct_kernelColumns (chosenHilbertBasis ℂ (Lp ℂ 2 μ)) hK hL

end KdV
