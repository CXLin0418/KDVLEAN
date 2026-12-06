import KdVLean.OperatorIdeals.HilbertSchmidt
import KdVLean.OperatorIdeals.HilbertSchmidtAdjoint
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Bounded multiplication on Hilbert–Schmidt columns

The operations are constructed on the concrete column space. Their bounded-operator
interpretations must agree with composition; this compatibility is proved below.
-/

noncomputable section

open scoped InnerProduct

namespace KdV.OperatorIdeals

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]

section NormedColumns

variable [NormedSpace 𝕜 H]

/-- A bounded map acts on every column by left multiplication. -/
def leftMultiply (A : H →L[𝕜] H) :
    HilbertSchmidtColumns ι H →L[𝕜] HilbertSchmidtColumns ι H :=
  lp.mapCLM 2 (fun _ => A) (norm_nonneg A) (fun _ => le_rfl)

@[simp]
theorem leftMultiply_apply (A : H →L[𝕜] H) (v : HilbertSchmidtColumns ι H) (i : ι) :
    leftMultiply A v i = A (v i) := rfl

/-- The induced action on the HS column space has norm at most the bounded-operator norm. -/
theorem norm_leftMultiply_le (A : H →L[𝕜] H) :
    ‖leftMultiply (ι := ι) A‖ ≤ ‖A‖ := by
  exact lp.norm_mapCLM_le 2 (fun _ : ι => A) (norm_nonneg A) (fun _ => le_rfl)

/-- The left ideal estimate uses the HS norm for the column argument. -/
theorem norm_leftMultiply_apply_le (A : H →L[𝕜] H) (v : HilbertSchmidtColumns ι H) :
    ‖leftMultiply A v‖ ≤ ‖A‖ * ‖v‖ := by
  exact (leftMultiply A).le_of_opNorm_le (norm_leftMultiply_le A) v

end NormedColumns

section HilbertColumns

variable [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Realization of the column action is pointwise bounded-operator composition. -/
theorem toOperator_leftMultiply_apply (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H)
    (v : HilbertSchmidtColumns ι H) (x : H) :
    toOperator b (leftMultiply A v) x = A (toOperator b v x) := by
  simpa [columnSum] using (A.hasSum (summable_smul_columns (b.repr x) v).hasSum).tsum_eq

/-- The left action agrees with composition as an equality of bounded operators. -/
@[simp]
theorem toOperator_leftMultiply (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H)
    (v : HilbertSchmidtColumns ι H) :
    toOperator b (leftMultiply A v) = A.comp (toOperator b v) := by
  exact ContinuousLinearMap.ext (toOperator_leftMultiply_apply b A v)

/-- Right multiplication is constructed from the concrete adjoint and bounded left action. -/
def rightMultiply (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H) :
    HilbertSchmidtColumns ι H →L[𝕜] HilbertSchmidtColumns ι H :=
  let J := (adjointColumnsEquiv b).toContinuousLinearEquiv.toContinuousLinearMap
  J.comp ((leftMultiply (A†)).comp J)

@[simp]
theorem rightMultiply_apply (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H)
    (v : HilbertSchmidtColumns ι H) :
    rightMultiply b A v = adjointColumns b (leftMultiply (A†) (adjointColumns b v)) := rfl

/-- The right ideal estimate keeps the HS and bounded-operator norms distinct. -/
theorem norm_rightMultiply_apply_le (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H)
    (v : HilbertSchmidtColumns ι H) : ‖rightMultiply b A v‖ ≤ ‖v‖ * ‖A‖ := by
  simpa [mul_comm] using norm_leftMultiply_apply_le (A†) (adjointColumns b v)

/-- The continuous right action has operator norm at most that of its bounded factor. -/
theorem norm_rightMultiply_le (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H) :
    ‖rightMultiply b A‖ ≤ ‖A‖ := by
  exact (rightMultiply b A).opNorm_le_bound (norm_nonneg A)
    (fun v => (norm_rightMultiply_apply_le b A v).trans_eq (mul_comm ‖v‖ ‖A‖))

/-- The constructed right action realizes right composition by the given bounded operator. -/
@[simp]
theorem toOperator_rightMultiply (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H)
    (v : HilbertSchmidtColumns ι H) :
    toOperator b (rightMultiply b A v) = (toOperator b v).comp A := by
  simp

end HilbertColumns

end KdV.OperatorIdeals
