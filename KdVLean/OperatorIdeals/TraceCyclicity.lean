import KdVLean.OperatorIdeals.HilbertSchmidtProduct
import KdVLean.OperatorIdeals.TraceClassIdeal
import KdVLean.OperatorIdeals.TraceClassAdjoint

/-!
# Legal trace cyclicity

The trace-class/bounded and Hilbert–Schmidt/Hilbert–Schmidt identities follow
from actual norm-convergent rank-one expansions. No trace of an individual
Hilbert–Schmidt factor is required.
-/

noncomputable section

open scoped InnerProduct

namespace KdV.OperatorIdeals

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

variable (𝕜)

/-- The trace of a convergent rank-one column series is its scalar pairing series. -/
theorem hasSum_trace_rankOneSeries (v w : HilbertSchmidtColumns ι H) :
    HasSum (fun i => inner 𝕜 (w i) (v i))
      (TraceClass.trace 𝕜 H (rankOneSeries 𝕜 v w)) := by
  simpa [rankOneSeries] using
    (TraceClass.trace 𝕜 H).hasSum (summable_rankOne_columns 𝕜 v w).hasSum

/-- The scalar trace of the rank-one series equals the sum of the pairings. -/
theorem trace_rankOneSeries (v w : HilbertSchmidtColumns ι H) :
    TraceClass.trace 𝕜 H (rankOneSeries 𝕜 v w) = ∑' i, inner 𝕜 (w i) (v i) := by
  exact (hasSum_trace_rankOneSeries 𝕜 v w).tsum_eq.symm

variable {𝕜}

/-- The trace of a two-Hilbert–Schmidt product has its convergent column formula. -/
theorem trace_hsProduct (b : HilbertBasis ι 𝕜 H) (v w : HilbertSchmidtColumns ι H) :
    TraceClass.trace 𝕜 H (hsProduct b v w) =
      ∑' i, inner 𝕜 (adjointColumns b w i) (v i) := by
  exact trace_rankOneSeries 𝕜 v (adjointColumns b w)

/-- The trace is cyclic for two actual Hilbert–Schmidt factors. -/
theorem trace_hsProduct_comm (b : HilbertBasis ι 𝕜 H) (v w : HilbertSchmidtColumns ι H) :
    TraceClass.trace 𝕜 H (hsProduct b v w) = TraceClass.trace 𝕜 H (hsProduct b w v) := by
  rw [trace_hsProduct, TraceClass.trace_eq_tsum_diagonal b]
  apply tsum_congr
  intro i
  rw [← toOperator_basis b (adjointColumns b w) i, toOperator_adjointColumns,
    ContinuousLinearMap.adjoint_inner_left, inclusion_hsProduct,
    ContinuousLinearMap.comp_apply, toOperator_basis]

/-- The trace of `C* C` is the squared Hilbert–Schmidt norm. -/
theorem trace_hsProduct_adjoint_self (b : HilbertBasis ι 𝕜 H)
    (v : HilbertSchmidtColumns ι H) :
    TraceClass.trace 𝕜 H (hsProduct b (adjointColumns b v) v) = (‖v‖ ^ 2 : ℝ) := by
  rw [trace_hsProduct]
  simpa [inner_self_eq_norm_sq_to_K] using
    ((RCLike.hasSum_ofReal 𝕜).mpr (hasSum_norm_sq_columns (adjointColumns b v))).tsum_eq

namespace TraceCoefficients

/-- Trace commutes with the actual convergent expansion for two bounded outer factors. -/
theorem hasSum_trace_idealSum (A B : H →L[𝕜] H) (c : TraceCoefficients 𝕜 H) :
    HasSum (fun a => c a * inner 𝕜 ((B†) a.1.2) (A a.1.1))
      (TraceClass.trace 𝕜 H (idealSum A B c)) := by
  simpa [idealAtom] using (TraceClass.trace 𝕜 H).hasSum (summable_idealAtoms A B c).hasSum

/-- The trace of an ideal expansion is the sum of its rank-one pairings. -/
theorem trace_idealSum (A B : H →L[𝕜] H) (c : TraceCoefficients 𝕜 H) :
    TraceClass.trace 𝕜 H (idealSum A B c) =
      ∑' a, c a * inner 𝕜 ((B†) a.1.2) (A a.1.1) := by
  exact (hasSum_trace_idealSum A B c).tsum_eq.symm

end TraceCoefficients

namespace TraceClass

/-- The trace is cyclic for one trace-class operator and one bounded operator. -/
theorem trace_rightMultiply_eq_left (A : H →L[𝕜] H) (t : TraceClass 𝕜 H) :
    trace 𝕜 H (rightMultiply A t) = trace 𝕜 H (leftMultiply A t) := by
  refine Submodule.Quotient.induction_on _ t ?_
  intro c
  change trace 𝕜 H (TraceCoefficients.idealSum (ContinuousLinearMap.id 𝕜 H) A c) =
    trace 𝕜 H (TraceCoefficients.idealSum A (ContinuousLinearMap.id 𝕜 H) c)
  rw [TraceCoefficients.trace_idealSum, TraceCoefficients.trace_idealSum]
  simp [ContinuousLinearMap.adjoint_inner_left]

end TraceClass

end KdV.OperatorIdeals
