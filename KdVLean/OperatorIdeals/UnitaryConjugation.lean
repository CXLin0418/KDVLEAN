import KdVLean.OperatorIdeals.HilbertSchmidtSpace
import KdVLean.OperatorIdeals.TraceCyclicity

/-!
# Unitary conjugation of Hilbert–Schmidt operators

The operation is constructed from the existing bounded ideal actions. Its
faithful bounded inclusion is actual unitary conjugation; the HS norm and the
trace of a product are preserved without a nontrivial-space hypothesis.
-/

noncomputable section

namespace KdV.OperatorIdeals.HilbertSchmidt

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Actual conjugation by a unitary operator, acting continuously on the HS space. -/
def conjugate (U : H ≃ₗᵢ[𝕜] H) : HilbertSchmidt 𝕜 H →L[𝕜] HilbertSchmidt 𝕜 H :=
  (OperatorIdeals.leftMultiply U.toLinearIsometry.toContinuousLinearMap).comp
    (OperatorIdeals.rightMultiply (chosenHilbertBasis 𝕜 H)
      U.symm.toLinearIsometry.toContinuousLinearMap)

/-- The faithful inclusion realizes actual bounded unitary conjugation. -/
@[simp]
theorem inclusion_conjugate (U : H ≃ₗᵢ[𝕜] H) (v : HilbertSchmidt 𝕜 H) :
    inclusion 𝕜 H (conjugate U v) = U.toLinearIsometry.toContinuousLinearMap.comp
      ((inclusion 𝕜 H v).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
  simp [conjugate, inclusion, ContinuousLinearMap.comp_apply]

/-- Unitary conjugation does not increase the actual Hilbert–Schmidt norm. -/
theorem norm_conjugate_le (U : H ≃ₗᵢ[𝕜] H) (v : HilbertSchmidt 𝕜 H) :
    ‖conjugate U v‖ ≤ ‖v‖ := by
  refine (norm_leftMultiply_apply_le U.toLinearIsometry.toContinuousLinearMap
    (OperatorIdeals.rightMultiply (chosenHilbertBasis 𝕜 H)
      U.symm.toLinearIsometry.toContinuousLinearMap v)).trans ?_
  refine (mul_le_mul_of_nonneg_right U.toLinearIsometry.norm_toContinuousLinearMap_le
    (norm_nonneg _)).trans ?_
  simpa using (norm_rightMultiply_apply_le (chosenHilbertBasis 𝕜 H)
    U.symm.toLinearIsometry.toContinuousLinearMap v).trans
    (mul_le_mul_of_nonneg_left U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      (norm_nonneg v))

/-- Conjugation by the inverse unitary undoes the original conjugation. -/
@[simp]
theorem conjugate_symm_conjugate (U : H ≃ₗᵢ[𝕜] H) (v : HilbertSchmidt 𝕜 H) :
    conjugate U.symm (conjugate U v) = v := by
  apply inclusion_injective 𝕜 H
  ext x
  simp

/-- Unitary conjugation preserves the HS norm exactly. -/
@[simp]
theorem norm_conjugate (U : H ≃ₗᵢ[𝕜] H) (v : HilbertSchmidt 𝕜 H) :
    ‖conjugate U v‖ = ‖v‖ := by
  refine le_antisymm (norm_conjugate_le U v) ?_
  simpa using norm_conjugate_le U.symm (conjugate U v)

/-- Multiplying conjugated HS operators gives the actual TC conjugate of their product. -/
theorem product_conjugate (U : H ≃ₗᵢ[𝕜] H) (v w : HilbertSchmidt 𝕜 H) :
    product 𝕜 H (conjugate U v) (conjugate U w) =
      TraceClass.leftMultiply U.toLinearIsometry.toContinuousLinearMap
        (TraceClass.rightMultiply U.symm.toLinearIsometry.toContinuousLinearMap
          (product 𝕜 H v w)) := by
  apply TraceClass.inclusion_injective 𝕜 H
  ext x
  simp

end KdV.OperatorIdeals.HilbertSchmidt

namespace KdV.OperatorIdeals.TraceClass

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Legal bounded/trace-class cyclicity preserves trace under unitary conjugation. -/
theorem trace_unitary_conjugate (U : H ≃ₗᵢ[𝕜] H) (t : TraceClass 𝕜 H) :
    trace 𝕜 H (leftMultiply U.toLinearIsometry.toContinuousLinearMap
      (rightMultiply U.symm.toLinearIsometry.toContinuousLinearMap t)) = trace 𝕜 H t := by
  rw [← trace_rightMultiply_eq_left]
  congr 1
  apply inclusion_injective 𝕜 H
  ext x
  simp

end KdV.OperatorIdeals.TraceClass

namespace KdV.OperatorIdeals.HilbertSchmidt

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Conjugating both HS factors by the same unitary preserves the product trace. -/
theorem trace_product_conjugate (U : H ≃ₗᵢ[𝕜] H) (v w : HilbertSchmidt 𝕜 H) :
    TraceClass.trace 𝕜 H (product 𝕜 H (conjugate U v) (conjugate U w)) =
      TraceClass.trace 𝕜 H (product 𝕜 H v w) := by
  rw [product_conjugate, TraceClass.trace_unitary_conjugate]

end KdV.OperatorIdeals.HilbertSchmidt
