import KdVLean.OperatorIdeals.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoints and basis independence for Hilbert–Schmidt columns

Parseval and summability of the squared matrix coefficients justify changing the order
of the basis sums. The adjoint is the actual adjoint of the realized bounded operator.
-/

noncomputable section

open scoped InnerProduct

namespace KdV.OperatorIdeals

variable {ι ι' 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]

/-- The squared column norms sum to the squared HS norm. -/
theorem hasSum_norm_sq_columns (v : HilbertSchmidtColumns ι H) :
    HasSum (fun i => ‖v i‖ ^ 2) (‖v‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) v

variable [InnerProductSpace 𝕜 H]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Parseval in the real, nonnegative form needed for the double sums. -/
theorem hasSum_norm_sq_inner (b : HilbertBasis ι 𝕜 H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [b.repr_apply_apply] using hasSum_norm_sq_columns (b.repr x)

/-- The full matrix square sum is summable, before any interchange of its indices. -/
theorem summable_norm_sq_matrix (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis ι' 𝕜 H)
    (A : H →L[𝕜] H) (hA : IsHilbertSchmidt b A) :
    Summable (fun ij : ι × ι' => ‖⟪c ij.2, A (b ij.1)⟫‖ ^ 2) := by
  exact (summable_prod_of_nonneg
    (fun ij : ι × ι' => sq_nonneg ‖⟪c ij.2, A (b ij.1)⟫‖)).2
    ⟨fun i => (hasSum_norm_sq_inner c (A (b i))).summable,
      (hasSum_norm_sq_columns (ofOperator b A hA)).summable.congr
        (fun i => (hasSum_norm_sq_inner c (A (b i))).tsum_eq.symm)⟩

variable [CompleteSpace H]

/-- Each matrix row has square sum equal to the squared norm of an adjoint image. -/
theorem hasSum_norm_sq_adjoint_row (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] H) (y : H) :
    HasSum (fun i => ‖⟪y, A (b i)⟫‖ ^ 2) (‖(A†) y‖ ^ 2) := by
  exact (hasSum_norm_sq_inner b ((A†) y)).congr_fun (fun i =>
    congrArg (fun r : ℝ => r ^ 2)
      ((congrArg norm (A.adjoint_inner_left (b i) y).symm).trans
        (norm_inner_symm (𝕜 := 𝕜) ((A†) y) (b i))))

/-- The adjoint's columns are square summable, even in a different Hilbert basis. -/
theorem summable_norm_sq_adjoint (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis ι' 𝕜 H)
    (A : H →L[𝕜] H) (hA : IsHilbertSchmidt b A) :
    Summable (fun j => ‖(A†) (c j)‖ ^ 2) := by
  exact (summable_norm_sq_matrix b c A hA).prod_symm.prod.congr
    (fun j => (hasSum_norm_sq_adjoint_row b A (c j)).tsum_eq)

/-- The actual bounded adjoint satisfies the HS column criterion in any Hilbert basis. -/
theorem isHilbertSchmidt_adjoint (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis ι' 𝕜 H)
    (A : H →L[𝕜] H) (hA : IsHilbertSchmidt b A) : IsHilbertSchmidt c (A†) := by
  simpa [IsHilbertSchmidt, Memℓp] using summable_norm_sq_adjoint b c A hA

/-- Interchanging the justified matrix square sum preserves its total under adjunction. -/
theorem tsum_norm_sq_adjoint (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis ι' 𝕜 H)
    (A : H →L[𝕜] H) (hA : IsHilbertSchmidt b A) :
    (∑' j, ‖(A†) (c j)‖ ^ 2) = ∑' i, ‖A (b i)‖ ^ 2 := by
  exact (tsum_congr (fun j => (hasSum_norm_sq_adjoint_row b A (c j)).tsum_eq.symm)).trans
    ((summable_norm_sq_matrix b c A hA).tsum_comm.trans
      (tsum_congr (fun i => (hasSum_norm_sq_inner c (A (b i))).tsum_eq)))

/-- The HS norm of the adjoint equals the original HS norm, with arbitrary bases. -/
theorem norm_ofOperator_adjoint (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis ι' 𝕜 H)
    (A : H →L[𝕜] H) (hA : IsHilbertSchmidt b A) :
    ‖ofOperator c (A†) (isHilbertSchmidt_adjoint b c A hA)‖ = ‖ofOperator b A hA‖ := by
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_columns_sq _).trans ((tsum_norm_sq_adjoint b c A hA).trans
      (norm_columns_sq (ofOperator b A hA)).symm))

/-- Square summability of operator columns is independent of the chosen Hilbert basis. -/
theorem isHilbertSchmidt_change_basis (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis ι' 𝕜 H)
    (A : H →L[𝕜] H) (hA : IsHilbertSchmidt b A) : IsHilbertSchmidt c A := by
  simpa using isHilbertSchmidt_adjoint b c (A†) (isHilbertSchmidt_adjoint b b A hA)

/-- The column norm of a fixed operator is independent of its Hilbert basis. -/
theorem norm_ofOperator_change_basis (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis ι' 𝕜 H)
    (A : H →L[𝕜] H) (hA : IsHilbertSchmidt b A) (hC : IsHilbertSchmidt c A) :
    ‖ofOperator c A hC‖ = ‖ofOperator b A hA‖ := by
  simpa using
    (norm_ofOperator_adjoint b c (A†) (isHilbertSchmidt_adjoint b b A hA)).trans
      (norm_ofOperator_adjoint b b A hA)

/-- Extracting the basis columns of their realized operator recovers the original family. -/
@[simp]
theorem ofOperator_toOperator (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) :
    ofOperator b (toOperator b v) (isHilbertSchmidt_toOperator b v) = v := by
  exact lp.ext (funext (toOperator_basis b v))

/-- Operator realization preserves addition of columns. -/
@[simp]
theorem toOperator_add (b : HilbertBasis ι 𝕜 H) (v w : HilbertSchmidtColumns ι H) :
    toOperator b (v + w) = toOperator b v + toOperator b w :=
  (operatorInclusion b).map_add v w

/-- Operator realization preserves scalar multiplication of columns. -/
@[simp]
theorem toOperator_smul (b : HilbertBasis ι 𝕜 H) (a : 𝕜) (v : HilbertSchmidtColumns ι H) :
    toOperator b (a • v) = a • toOperator b v :=
  (operatorInclusion b).map_smul a v

/-- The HS columns of the actual bounded adjoint of the realized operator. -/
def adjointColumns (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) :
    HilbertSchmidtColumns ι H :=
  ofOperator b ((toOperator b v)†)
    (isHilbertSchmidt_adjoint b b (toOperator b v) (isHilbertSchmidt_toOperator b v))

/-- The concrete HS adjoint realizes the usual adjoint of bounded operators. -/
@[simp]
theorem toOperator_adjointColumns (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) :
    toOperator b (adjointColumns b v) = (toOperator b v)† := by
  exact toOperator_ofOperator b _ _

/-- The concrete HS adjoint preserves the HS norm. -/
@[simp]
theorem norm_adjointColumns (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) :
    ‖adjointColumns b v‖ = ‖v‖ := by
  simpa [adjointColumns] using
    norm_ofOperator_adjoint b b (toOperator b v) (isHilbertSchmidt_toOperator b v)

/-- Applying the concrete HS adjoint twice recovers the original columns. -/
@[simp]
theorem adjointColumns_adjointColumns (b : HilbertBasis ι 𝕜 H)
    (v : HilbertSchmidtColumns ι H) : adjointColumns b (adjointColumns b v) = v := by
  exact (toOperator_injective b)
    ((toOperator_adjointColumns b (adjointColumns b v)).trans
      ((congrArg ContinuousLinearMap.adjoint (toOperator_adjointColumns b v)).trans
        (ContinuousLinearMap.adjoint_adjoint (toOperator b v))))

/-- The concrete HS adjoint is additive. -/
@[simp]
theorem adjointColumns_add (b : HilbertBasis ι 𝕜 H) (v w : HilbertSchmidtColumns ι H) :
    adjointColumns b (v + w) = adjointColumns b v + adjointColumns b w := by
  apply toOperator_injective b
  simp

/-- The concrete HS adjoint conjugates the scalar. -/
@[simp]
theorem adjointColumns_smul (b : HilbertBasis ι 𝕜 H) (a : 𝕜) (v : HilbertSchmidtColumns ι H) :
    adjointColumns b (a • v) = star a • adjointColumns b v := by
  apply toOperator_injective b
  simp [LinearIsometryEquiv.map_smulₛₗ]

/-- The concrete HS adjoint, bundled with its proved conjugate linearity and isometry. -/
def adjointColumnsEquiv (b : HilbertBasis ι 𝕜 H) :
    HilbertSchmidtColumns ι H ≃ₗᵢ⋆[𝕜] HilbertSchmidtColumns ι H where
  toFun := adjointColumns b
  invFun := adjointColumns b
  left_inv := adjointColumns_adjointColumns b
  right_inv := adjointColumns_adjointColumns b
  map_add' := adjointColumns_add b
  map_smul' := adjointColumns_smul b
  norm_map' := norm_adjointColumns b

@[simp]
theorem adjointColumnsEquiv_apply (b : HilbertBasis ι 𝕜 H) (v : HilbertSchmidtColumns ι H) :
    adjointColumnsEquiv b v = adjointColumns b v := rfl

end KdV.OperatorIdeals
