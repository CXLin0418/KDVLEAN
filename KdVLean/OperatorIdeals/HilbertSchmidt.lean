import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.NormNum

/-!
# Square-summable columns for Hilbert–Schmidt operators

The column space over a complete Hilbert space is complete. Its bounded-operator interpretation
uses a Hilbert basis and the Cauchy–Schwarz estimate for the column expansion.
The operator inclusion and ideal laws are proved separately; they are not fields
assumed by this representation.
-/

noncomputable section

open scoped Classical

namespace KdV.OperatorIdeals

/-- Square-summable columns indexed by the domain's Hilbert basis. -/
abbrev HilbertSchmidtColumns (ι H : Type*) [NormedAddCommGroup H] :=
  lp (fun _ : ι => H) 2

private theorem holderConjugate_two :
    (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal := by
  norm_num [Real.holderConjugate_iff]

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]

/-- The column norm is exactly the square sum of the vector norms. -/
theorem norm_columns_sq (v : HilbertSchmidtColumns ι H) :
    ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v

/-- Cauchy–Schwarz makes the coefficient-column norm products summable. -/
theorem summable_norm_mul_columns (c : lp (fun _ : ι => 𝕜) 2)
    (v : HilbertSchmidtColumns ι H) :
    Summable (fun i => ‖c i‖ * ‖v i‖) := by
  simpa using lp.summable_mul holderConjugate_two (lp.toNorm c) (lp.toNorm v)

/-- The norm-product sum is bounded by the product of the two square-sum norms. -/
theorem tsum_norm_mul_columns_le (c : lp (fun _ : ι => 𝕜) 2)
    (v : HilbertSchmidtColumns ι H) :
    (∑' i, ‖c i‖ * ‖v i‖) ≤ ‖c‖ * ‖v‖ := by
  simpa [lp.norm_toNorm] using
    lp.tsum_mul_le_mul_norm' holderConjugate_two (lp.toNorm c) (lp.toNorm v)

/-- The actual vector-valued column series converges in a complete normed space. -/
theorem summable_smul_columns [NormedSpace 𝕜 H] [CompleteSpace H]
    (c : lp (fun _ : ι => 𝕜) 2) (v : HilbertSchmidtColumns ι H) :
    Summable (fun i => c i • v i) := by
  exact Summable.of_norm_bounded (summable_norm_mul_columns c v)
    (fun i => (norm_smul (c i) (v i)).le)

section NormedColumns

variable [NormedSpace 𝕜 H]

/-- Apply square-summable coefficients to a square-summable column family. -/
def columnSum (v : HilbertSchmidtColumns ι H) (c : lp (fun _ : ι => 𝕜) 2) : H :=
  ∑' i, c i • v i

/-- The column expansion has operator bound given by the square-sum norm. -/
theorem norm_columnSum_le (v : HilbertSchmidtColumns ι H)
    (c : lp (fun _ : ι => 𝕜) 2) : ‖columnSum v c‖ ≤ ‖c‖ * ‖v‖ := by
  exact (tsum_of_norm_bounded (summable_norm_mul_columns c v).hasSum
    (fun i => (norm_smul (c i) (v i)).le)).trans (tsum_norm_mul_columns_le c v)

variable [CompleteSpace H]

/-- Column expansion is additive in the column family. -/
theorem columnSum_add_columns (v w : HilbertSchmidtColumns ι H)
    (c : lp (fun _ : ι => 𝕜) 2) :
    columnSum (v + w) c = columnSum v c + columnSum w c := by
  simpa [columnSum, smul_add] using
    (summable_smul_columns c v).tsum_add (summable_smul_columns c w)

/-- Column expansion commutes with scalar multiplication of its column family. -/
theorem columnSum_smul_columns (a : 𝕜) (v : HilbertSchmidtColumns ι H)
    (c : lp (fun _ : ι => 𝕜) 2) :
    columnSum (a • v) c = a • columnSum v c := by
  exact (tsum_congr (fun i => smul_comm (c i) a (v i))).trans
    ((summable_smul_columns c v).tsum_const_smul a)

/-- Column expansion is additive in its coefficient vector. -/
theorem columnSum_add (v : HilbertSchmidtColumns ι H)
    (c d : lp (fun _ : ι => 𝕜) 2) :
    columnSum v (c + d) = columnSum v c + columnSum v d := by
  simpa [columnSum, add_smul] using
    (summable_smul_columns c v).tsum_add (summable_smul_columns d v)

/-- Column expansion commutes with scalar multiplication of coefficients. -/
theorem columnSum_smul (v : HilbertSchmidtColumns ι H)
    (a : 𝕜) (c : lp (fun _ : ι => 𝕜) 2) :
    columnSum v (a • c) = a • columnSum v c := by
  simpa [columnSum, smul_smul, smul_eq_mul] using
    (summable_smul_columns c v).tsum_const_smul a

private def columnsLinearMap (v : HilbertSchmidtColumns ι H) :
    lp (fun _ : ι => 𝕜) 2 →ₗ[𝕜] H where
  toFun := columnSum v
  map_add' := columnSum_add v
  map_smul' := columnSum_smul v

/-- The bounded operator from coefficient space realized by its square-summable columns. -/
def columnsToCLM (v : HilbertSchmidtColumns ι H) :
    lp (fun _ : ι => 𝕜) 2 →L[𝕜] H :=
  (columnsLinearMap v).mkContinuous ‖v‖
    (fun c => (norm_columnSum_le v c).trans_eq (mul_comm ‖c‖ ‖v‖))

@[simp]
theorem columnsToCLM_apply (v : HilbertSchmidtColumns ι H)
    (c : lp (fun _ : ι => 𝕜) 2) : columnsToCLM v c = columnSum v c := rfl

/-- The operator norm is dominated by the Hilbert–Schmidt column norm. -/
theorem norm_columnsToCLM_le (v : HilbertSchmidtColumns ι H) :
    ‖columnsToCLM (𝕜 := 𝕜) v‖ ≤ ‖v‖ := by
  exact (columnsToCLM (𝕜 := 𝕜) v).opNorm_le_bound (norm_nonneg v)
    (fun c => (norm_columnSum_le v c).trans_eq (mul_comm ‖c‖ ‖v‖))

/-- Applying the operator to a coordinate unit vector recovers its column. -/
@[simp]
theorem columnsToCLM_single (v : HilbertSchmidtColumns ι H) (i : ι) :
    columnsToCLM v (lp.single 2 i (1 : 𝕜)) = v i := by
  simp [columnSum, Pi.single_apply, ite_smul]

/-- Distinct square-summable column families define distinct bounded maps. -/
theorem columnsToCLM_injective :
    Function.Injective (columnsToCLM (ι := ι) (𝕜 := 𝕜) (H := H)) := by
  exact fun v w h => lp.ext (funext fun i =>
    (columnsToCLM_single (𝕜 := 𝕜) v i).symm.trans
      ((congrArg (fun A : lp (fun _ : ι => 𝕜) 2 →L[𝕜] H =>
        A (lp.single 2 i (1 : 𝕜))) h).trans (columnsToCLM_single (𝕜 := 𝕜) w i)))

end NormedColumns

section HilbertColumns

variable [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A square-summable column family defines an operator on the original Hilbert space. -/
def toOperator (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) : H →L[𝕜] H :=
  (columnsToCLM (𝕜 := 𝕜) v).comp
    (b.repr.toContinuousLinearEquiv : H →L[𝕜] lp (fun _ : ι => 𝕜) 2)

@[simp]
theorem toOperator_apply (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) (x : H) :
    toOperator b v x = columnSum v (b.repr x) := rfl

/-- The pointwise operator estimate uses the actual Hilbert-space norm. -/
theorem norm_toOperator_apply_le (b : HilbertBasis ι 𝕜 H)
    (v : HilbertSchmidtColumns ι H) (x : H) :
    ‖toOperator b v x‖ ≤ ‖v‖ * ‖x‖ := by
  simpa [mul_comm] using norm_columnSum_le v (b.repr x)

/-- The operator norm is at most the square-summable column norm. -/
theorem norm_toOperator_le (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) :
    ‖toOperator b v‖ ≤ ‖v‖ := by
  exact (toOperator b v).opNorm_le_bound (norm_nonneg v) (norm_toOperator_apply_le b v)

/-- The realized operator sends each Hilbert-basis vector to its prescribed column. -/
@[simp]
theorem toOperator_basis (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) (i : ι) :
    toOperator b v (b i) = v i := by
  exact (congrArg (columnsToCLM (𝕜 := 𝕜) v) (b.repr_self i)).trans
    (columnsToCLM_single v i)

/-- The inclusion into bounded operators on the Hilbert space is faithful. -/
theorem toOperator_injective (b : HilbertBasis ι 𝕜 H) : Function.Injective (toOperator b) := by
  exact fun v w h => lp.ext (funext fun i =>
    (toOperator_basis b v i).symm.trans
      ((congrArg (fun A : H →L[𝕜] H => A (b i)) h).trans (toOperator_basis b w i)))

/-- The basis-column square-summability criterion for a bounded operator. -/
def IsHilbertSchmidt (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H) : Prop :=
  Memℓp (fun i => A (b i)) 2

/-- Extract the concrete square-summable columns of a Hilbert–Schmidt operator. -/
def ofOperator (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H)
    (hA : IsHilbertSchmidt b A) : HilbertSchmidtColumns ι H :=
  ⟨fun i => A (b i), hA⟩

/-- A bounded operator is recovered pointwise from its square-summable basis columns. -/
theorem toOperator_ofOperator_apply (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H)
    (hA : IsHilbertSchmidt b A) (x : H) :
    toOperator b (ofOperator b A hA) x = A x := by
  simpa [columnSum, ofOperator] using (A.hasSum (b.hasSum_repr x)).tsum_eq

/-- Operator reconstruction is equality of continuous linear maps. -/
@[simp]
theorem toOperator_ofOperator (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H)
    (hA : IsHilbertSchmidt b A) : toOperator b (ofOperator b A hA) = A := by
  exact ContinuousLinearMap.ext (toOperator_ofOperator_apply b A hA)

/-- Every column realization has square-summable Hilbert-basis columns. -/
@[simp]
theorem isHilbertSchmidt_toOperator (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) :
    IsHilbertSchmidt b (toOperator b v) := by
  exact Eq.mpr (congrArg (fun f : ι → H => Memℓp f 2)
    (funext (toOperator_basis b v))) (lp.memℓp v)

private def toOperatorLinearMap (b : HilbertBasis ι 𝕜 H) :
    HilbertSchmidtColumns ι H →ₗ[𝕜] (H →L[𝕜] H) where
  toFun := toOperator b
  map_add' v w := ContinuousLinearMap.ext (fun x => columnSum_add_columns v w (b.repr x))
  map_smul' a v := ContinuousLinearMap.ext (fun x => columnSum_smul_columns a v (b.repr x))

/-- The faithful continuous-linear inclusion of the complete Hilbert–Schmidt column space. -/
def operatorInclusion (b : HilbertBasis ι 𝕜 H) :
    HilbertSchmidtColumns ι H →L[𝕜] (H →L[𝕜] H) :=
  (toOperatorLinearMap b).mkContinuous 1
    (fun v => (norm_toOperator_le b v).trans_eq (one_mul ‖v‖).symm)

@[simp]
theorem operatorInclusion_apply (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) :
    operatorInclusion b v = toOperator b v := rfl

/-- The bundled operator inclusion loses no column data. -/
theorem operatorInclusion_injective (b : HilbertBasis ι 𝕜 H) :
    Function.Injective (operatorInclusion b) :=
  toOperator_injective b

end HilbertColumns

end KdV.OperatorIdeals
