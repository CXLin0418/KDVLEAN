import KdVLean.OperatorIdeals.TracePolynomial

/-! Telescoping in the concrete trace-class norm with two Hilbert–Schmidt factors. -/
noncomputable section
open KdV.OperatorIdeals
namespace KdV.Stage4
variable {ι 𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [CompleteSpace V]

theorem norm_tcPow_sub_le (b : HilbertBasis ι 𝕜 V) (X Y : HilbertSchmidtColumns ι V)
    (hXY : ‖X‖ ≤ ‖Y‖) (n : ℕ) :
    ‖tcPow b X n - tcPow b Y n‖ ≤ (n+2:ℕ) * ‖Y‖^(n+1) * ‖X-Y‖ := by
  have opSub : toOperator b (X-Y) = toOperator b X - toOperator b Y :=
    (operatorInclusion b).map_sub X Y
  induction n with
  | zero =>
    have he : tcPow b X 0 - tcPow b Y 0 =
        hsProduct b X (X-Y) + hsProduct b (X-Y) Y := by
      apply TraceClass.inclusion_injective 𝕜 V
      simp only [map_sub, map_add, inclusion_tcPow, inclusion_hsProduct,
        ← ContinuousLinearMap.mul_def, opSub, Nat.zero_add, pow_two]
      noncomm_ring
    rw [he]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖X‖*‖X-Y‖ + ‖X-Y‖*‖Y‖ := add_le_add (norm_hsProduct_le ..) (norm_hsProduct_le ..)
      _ ≤ ‖Y‖*‖X-Y‖ + ‖X-Y‖*‖Y‖ := by gcongr
      _ = _ := by push_cast; ring
  | succ n ih =>
    have he : tcPow b X (n+1) - tcPow b Y (n+1) =
        TraceClass.leftMultiply (toOperator b X) (tcPow b X n - tcPow b Y n) +
        TraceClass.leftMultiply (toOperator b (X-Y)) (tcPow b Y n) := by
      apply TraceClass.inclusion_injective 𝕜 V
      simp only [map_sub, map_add, inclusion_tcPow, TraceClass.inclusion_leftMultiply,
        ← ContinuousLinearMap.mul_def, opSub]
      rw [show n+1+2 = (n+2)+1 by omega, pow_succ' (toOperator b X) (n+2), pow_succ' (toOperator b Y) (n+2)]
      noncomm_ring
    have hpow : ‖tcPow b Y n‖ ≤ ‖Y‖^(n+2) := calc
      _ ≤ ‖Y‖^2 * ‖toOperator b Y‖^n := norm_tcPow_le b Y n
      _ ≤ ‖Y‖^2 * ‖Y‖^n := by gcongr; exact norm_toOperator_le b Y
      _ = _ := by rw [← pow_add]; congr 1; omega
    rw [he]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (TraceClass.norm_leftMultiply_apply_le ..)
        (TraceClass.norm_leftMultiply_apply_le ..)
      _ ≤ ‖Y‖*((n+2:ℕ)*‖Y‖^(n+1)*‖X-Y‖) + ‖X-Y‖*‖Y‖^(n+2) :=
        add_le_add (mul_le_mul ((norm_toOperator_le b X).trans hXY) ih (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (norm_toOperator_le b (X-Y)) hpow (norm_nonneg _) (norm_nonneg _))
      _ = _ := by push_cast; ring
end KdV.Stage4
