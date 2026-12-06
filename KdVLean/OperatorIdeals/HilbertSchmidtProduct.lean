import KdVLean.OperatorIdeals.TraceClassRankOne

/-!
# Products of Hilbert–Schmidt operators in trace class

The product is constructed by summing actual trace-class rank-one operators.
Cauchy–Schwarz proves trace-norm summability; basis reconstruction identifies
the realized series with bounded-operator composition.
-/

noncomputable section

open scoped InnerProduct

namespace KdV.OperatorIdeals

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]

/-- Products of the column norms of two square-summable families are summable. -/
theorem summable_norm_mul_hsColumns (v w : HilbertSchmidtColumns ι H) :
    Summable (fun i => ‖v i‖ * ‖w i‖) := by
  simpa using summable_norm_mul_columns (lp.toNorm v) w

/-- The column norm-product sum satisfies the Hilbert–Schmidt Cauchy–Schwarz bound. -/
theorem tsum_norm_mul_hsColumns_le (v w : HilbertSchmidtColumns ι H) :
    (∑' i, ‖v i‖ * ‖w i‖) ≤ ‖v‖ * ‖w‖ := by
  simpa [lp.norm_toNorm] using tsum_norm_mul_columns_le (lp.toNorm v) w

variable (𝕜) [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The trace norms of the rank-one column products form a summable family. -/
theorem summable_norm_rankOne_columns (v w : HilbertSchmidtColumns ι H) :
    Summable (fun i => ‖TraceClass.rankOne 𝕜 (v i) (w i)‖) := by
  simpa using summable_norm_mul_hsColumns v w

/-- Rank-one column products are summable in the complete trace-class space. -/
theorem summable_rankOne_columns (v w : HilbertSchmidtColumns ι H) :
    Summable (fun i => TraceClass.rankOne 𝕜 (v i) (w i)) := by
  exact (summable_norm_rankOne_columns 𝕜 v w).of_norm

/-- The trace-norm convergent sum of rank-one column products. -/
def rankOneSeries (v w : HilbertSchmidtColumns ι H) : TraceClass 𝕜 H :=
  ∑' i, TraceClass.rankOne 𝕜 (v i) (w i)

/-- The rank-one series has the Hilbert–Schmidt product norm bound. -/
theorem norm_rankOneSeries_le (v w : HilbertSchmidtColumns ι H) :
    ‖rankOneSeries 𝕜 v w‖ ≤ ‖v‖ * ‖w‖ := by
  refine (norm_tsum_le_tsum_norm (summable_norm_rankOne_columns 𝕜 v w)).trans ?_
  simpa using tsum_norm_mul_hsColumns_le v w

/-- Evaluation of the realized trace-class sum commutes with its convergent series. -/
theorem hasSum_rankOneSeries_apply (v w : HilbertSchmidtColumns ι H) (x : H) :
    HasSum (fun i => inner 𝕜 (w i) x • v i)
      (TraceClass.inclusion 𝕜 H (rankOneSeries 𝕜 v w) x) := by
  simpa [rankOneSeries] using
    (((ContinuousLinearMap.apply 𝕜 H x).comp (TraceClass.inclusion 𝕜 H)).hasSum
      (summable_rankOne_columns 𝕜 v w).hasSum)

variable {𝕜}

/-- Basis reconstruction gives the same series for a product with an adjoint. -/
theorem hasSum_toOperator_comp_adjoint (b : HilbertBasis ι 𝕜 H)
    (v w : HilbertSchmidtColumns ι H) (x : H) :
    HasSum (fun i => inner 𝕜 (w i) x • v i)
      (toOperator b v (((toOperator b w)†) x)) := by
  refine ((toOperator b v).hasSum (b.hasSum_repr (((toOperator b w)†) x))).congr_fun ?_
  intro i
  rw [map_smul, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    toOperator_basis, toOperator_basis]

/-- The trace-class rank-one series realizes the product of the first operator
with the adjoint of the second. -/
theorem inclusion_rankOneSeries (b : HilbertBasis ι 𝕜 H)
    (v w : HilbertSchmidtColumns ι H) :
    TraceClass.inclusion 𝕜 H (rankOneSeries 𝕜 v w) =
      (toOperator b v).comp ((toOperator b w)†) := by
  exact ContinuousLinearMap.ext (fun x => (hasSum_rankOneSeries_apply 𝕜 v w x).unique
    (hasSum_toOperator_comp_adjoint b v w x))

/-- The concrete trace-class product of two Hilbert–Schmidt operators. -/
def hsProduct (b : HilbertBasis ι 𝕜 H) (v w : HilbertSchmidtColumns ι H) :
    TraceClass 𝕜 H :=
  rankOneSeries 𝕜 v (adjointColumns b w)

/-- The nuclear norm of the product is bounded by the two Hilbert–Schmidt norms. -/
theorem norm_hsProduct_le (b : HilbertBasis ι 𝕜 H)
    (v w : HilbertSchmidtColumns ι H) :
    ‖hsProduct b v w‖ ≤ ‖v‖ * ‖w‖ := by
  simpa [hsProduct] using norm_rankOneSeries_le 𝕜 v (adjointColumns b w)

/-- The product's faithful realization is bounded-operator composition. -/
@[simp] theorem inclusion_hsProduct (b : HilbertBasis ι 𝕜 H)
    (v w : HilbertSchmidtColumns ι H) :
    TraceClass.inclusion 𝕜 H (hsProduct b v w) =
      (toOperator b v).comp (toOperator b w) := by
  simpa [hsProduct] using inclusion_rankOneSeries b v (adjointColumns b w)

/-- Hilbert–Schmidt multiplication is additive in its first argument. -/
theorem hsProduct_add_left (b : HilbertBasis ι 𝕜 H)
    (v₁ v₂ w : HilbertSchmidtColumns ι H) :
    hsProduct b (v₁ + v₂) w = hsProduct b v₁ w + hsProduct b v₂ w := by
  apply TraceClass.inclusion_injective 𝕜 H
  simp [toOperator_add, ContinuousLinearMap.add_comp]

/-- Hilbert–Schmidt multiplication is linear over the scalar field in its first argument. -/
theorem hsProduct_smul_left (b : HilbertBasis ι 𝕜 H) (c : 𝕜)
    (v w : HilbertSchmidtColumns ι H) :
    hsProduct b (c • v) w = c • hsProduct b v w := by
  apply TraceClass.inclusion_injective 𝕜 H
  simp [toOperator_smul]

/-- Hilbert–Schmidt multiplication is additive in its second argument. -/
theorem hsProduct_add_right (b : HilbertBasis ι 𝕜 H)
    (v w₁ w₂ : HilbertSchmidtColumns ι H) :
    hsProduct b v (w₁ + w₂) = hsProduct b v w₁ + hsProduct b v w₂ := by
  apply TraceClass.inclusion_injective 𝕜 H
  simp [toOperator_add, ContinuousLinearMap.comp_add]

/-- Hilbert–Schmidt multiplication is linear over the scalar field in its second argument. -/
theorem hsProduct_smul_right (b : HilbertBasis ι 𝕜 H) (c : 𝕜)
    (v w : HilbertSchmidtColumns ι H) :
    hsProduct b v (c • w) = c • hsProduct b v w := by
  apply TraceClass.inclusion_injective 𝕜 H
  simp [toOperator_smul]

/-- The proved trace-class product, bundled as a bilinear map. -/
def hsProductLinear (b : HilbertBasis ι 𝕜 H) :
    HilbertSchmidtColumns ι H →ₗ[𝕜] HilbertSchmidtColumns ι H →ₗ[𝕜] TraceClass 𝕜 H :=
  LinearMap.mk₂ 𝕜 (hsProduct b) (hsProduct_add_left b) (hsProduct_smul_left b)
    (hsProduct_add_right b) (hsProduct_smul_right b)

/-- Hilbert–Schmidt multiplication is a continuous bilinear map into trace class. -/
def hsProductCLM (b : HilbertBasis ι 𝕜 H) :
    HilbertSchmidtColumns ι H →L[𝕜] HilbertSchmidtColumns ι H →L[𝕜] TraceClass 𝕜 H :=
  (hsProductLinear b).mkContinuous₂ 1 (by
    simpa [hsProductLinear] using norm_hsProduct_le b)

@[simp] theorem hsProductCLM_apply (b : HilbertBasis ι 𝕜 H)
    (v w : HilbertSchmidtColumns ι H) : hsProductCLM b v w = hsProduct b v w := rfl

namespace HilbertSchmidt

variable (𝕜 H)

/-- Composition of the concrete, basis-independent Hilbert–Schmidt space into trace class. -/
def product : HilbertSchmidt 𝕜 H →L[𝕜] HilbertSchmidt 𝕜 H →L[𝕜] TraceClass 𝕜 H :=
  hsProductCLM (chosenHilbertBasis 𝕜 H)

/-- The concrete Hilbert–Schmidt product has the source trace-norm estimate. -/
theorem norm_product_apply_le (v w : HilbertSchmidt 𝕜 H) :
    ‖product 𝕜 H v w‖ ≤ ‖v‖ * ‖w‖ := by
  exact norm_hsProduct_le (chosenHilbertBasis 𝕜 H) v w

/-- The product commutes with the faithful inclusions into bounded operators. -/
@[simp] theorem inclusion_product (v w : HilbertSchmidt 𝕜 H) :
    TraceClass.inclusion 𝕜 H (product 𝕜 H v w) =
      (inclusion 𝕜 H v).comp (inclusion 𝕜 H w) := by
  exact inclusion_hsProduct (chosenHilbertBasis 𝕜 H) v w

end HilbertSchmidt

end KdV.OperatorIdeals
