import KdVLean.OperatorIdeals.TraceCyclicity

/-!
# Trace-class powers and mixed traces

The source degree is `ℓ = n + 2`. A bounded zeroth power acts on an actual
Hilbert–Schmidt factor; no Hilbert–Schmidt identity or trace of the identity
is introduced.
-/

noncomputable section

namespace KdV.OperatorIdeals

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A positive operator power, realized in the concrete Hilbert–Schmidt space. -/
def hsPowSucc (b : HilbertBasis ι 𝕜 H) (C : HilbertSchmidtColumns ι H) (n : ℕ) :
    HilbertSchmidtColumns ι H :=
  leftMultiply ((toOperator b C) ^ n) C

/-- The HS positive power agrees with the corresponding bounded-operator power. -/
@[simp]
theorem toOperator_hsPowSucc (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (n : ℕ) :
    toOperator b (hsPowSucc b C n) = (toOperator b C) ^ (n + 1) := by
  simp [hsPowSucc, pow_succ, ContinuousLinearMap.mul_def]

omit [CompleteSpace H] in
/-- Bounded powers obey the norm estimate even when the Hilbert space is trivial. -/
theorem norm_bounded_pow_le (A : H →L[𝕜] H) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  cases n with
  | zero => simpa [ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := H))
  | succ n => exact norm_pow_le' A (Nat.succ_pos n)

/-- A positive power has the expected Hilbert–Schmidt norm bound. -/
theorem norm_hsPowSucc_le (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (n : ℕ) :
    ‖hsPowSucc b C n‖ ≤ ‖C‖ * ‖toOperator b C‖ ^ n := by
  refine (norm_leftMultiply_apply_le ((toOperator b C) ^ n) C).trans ?_
  simpa [mul_comm] using
    mul_le_mul_of_nonneg_right (norm_bounded_pow_le (toOperator b C) n) (norm_nonneg C)

/-- The mixed product `C^(n+1) D`, with its concrete trace-class witness. -/
def tcPowMul (b : HilbertBasis ι 𝕜 H) (C D : HilbertSchmidtColumns ι H) (n : ℕ) :
    TraceClass 𝕜 H :=
  hsProduct b (hsPowSucc b C n) D

/-- The trace-class mixed product realizes the actual ordered bounded product. -/
@[simp]
theorem inclusion_tcPowMul (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n : ℕ) :
    TraceClass.inclusion 𝕜 H (tcPowMul b C D n) =
      (toOperator b C) ^ (n + 1) * toOperator b D := by
  simp [tcPowMul, ContinuousLinearMap.mul_def]

/-- The mixed product satisfies the source trace-norm bound. -/
theorem norm_tcPowMul_le (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n : ℕ) :
    ‖tcPowMul b C D n‖ ≤ ‖C‖ * ‖D‖ * ‖toOperator b C‖ ^ n := by
  refine (norm_hsProduct_le b (hsPowSucc b C n) D).trans ?_
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right (norm_hsPowSucc_le b C n) (norm_nonneg D)

/-- The mixed trace estimate keeps the HS and bounded-operator norms distinct. -/
theorem norm_trace_tcPowMul_le (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (n : ℕ) :
    ‖TraceClass.trace 𝕜 H (tcPowMul b C D n)‖ ≤
      ‖C‖ * ‖D‖ * ‖toOperator b C‖ ^ n := by
  exact (TraceClass.norm_trace_apply_le 𝕜 H _).trans (norm_tcPowMul_le b C D n)

/-- The power `C^(n+2)` as an actual trace-class element. -/
def tcPow (b : HilbertBasis ι 𝕜 H) (C : HilbertSchmidtColumns ι H) (n : ℕ) :
    TraceClass 𝕜 H :=
  tcPowMul b C C n

/-- The trace-class power realizes the source's bounded-operator power. -/
@[simp]
theorem inclusion_tcPow (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (n : ℕ) :
    TraceClass.inclusion 𝕜 H (tcPow b C n) = (toOperator b C) ^ (n + 2) := by
  simp [tcPow, pow_succ]

/-- The trace-class norm bound for powers of degree at least two. -/
theorem norm_tcPow_le (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (n : ℕ) :
    ‖tcPow b C n‖ ≤ ‖C‖ ^ 2 * ‖toOperator b C‖ ^ n := by
  simpa [tcPow, pow_two] using norm_tcPowMul_le b C C n

/-- The scalar trace bound for powers, in the source normalization. -/
theorem norm_trace_tcPow_le (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (n : ℕ) :
    ‖TraceClass.trace 𝕜 H (tcPow b C n)‖ ≤ ‖C‖ ^ 2 * ‖toOperator b C‖ ^ n := by
  exact (TraceClass.norm_trace_apply_le 𝕜 H _).trans (norm_tcPow_le b C n)

/-- The actual TC adjoint reverses the two HS factors and takes their adjoints. -/
@[simp]
theorem adjoint_hsProduct (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) :
    TraceClass.adjoint 𝕜 H (hsProduct b C D) =
      hsProduct b (adjointColumns b D) (adjointColumns b C) := by
  apply TraceClass.inclusion_injective 𝕜 H
  simp [ContinuousLinearMap.adjoint_comp]

/-- Bounded self-adjointness determines equality with the concrete HS adjoint. -/
theorem adjointColumns_eq_self (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (hC : IsSelfAdjoint (toOperator b C)) :
    adjointColumns b C = C := by
  apply toOperator_injective b
  simpa [ContinuousLinearMap.star_eq_adjoint] using hC.star_eq

/-- The trace of two self-adjoint HS factors is fixed by scalar conjugation. -/
theorem star_trace_hsProduct (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (hC : IsSelfAdjoint (toOperator b C))
    (hD : IsSelfAdjoint (toOperator b D)) :
    star (TraceClass.trace 𝕜 H (hsProduct b C D)) =
      TraceClass.trace 𝕜 H (hsProduct b C D) := by
  rw [← TraceClass.trace_adjoint, adjoint_hsProduct, adjointColumns_eq_self b D hD,
    adjointColumns_eq_self b C hC, trace_hsProduct_comm]

/-- Positive powers of a self-adjoint HS operator remain self-adjoint. -/
theorem isSelfAdjoint_hsPowSucc (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (hC : IsSelfAdjoint (toOperator b C)) (n : ℕ) :
    IsSelfAdjoint (toOperator b (hsPowSucc b C n)) := by
  simpa using hC.pow (n + 1)

/-- The mixed trace is real under exactly the source self-adjointness hypotheses. -/
theorem trace_tcPowMul_im_eq_zero (b : HilbertBasis ι 𝕜 H)
    (C D : HilbertSchmidtColumns ι H) (hC : IsSelfAdjoint (toOperator b C))
    (hD : IsSelfAdjoint (toOperator b D)) (n : ℕ) :
    RCLike.im (TraceClass.trace 𝕜 H (tcPowMul b C D n)) = 0 := by
  exact RCLike.conj_eq_iff_im.mp
    (star_trace_hsProduct b (hsPowSucc b C n) D (isSelfAdjoint_hsPowSucc b C hC n) hD)

/-- Traces of powers of a self-adjoint HS operator are real. -/
theorem trace_tcPow_im_eq_zero (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (hC : IsSelfAdjoint (toOperator b C)) (n : ℕ) :
    RCLike.im (TraceClass.trace 𝕜 H (tcPow b C n)) = 0 := by
  exact trace_tcPowMul_im_eq_zero b C C hC hC n

/-- The positive-power representation has the correct degree-one endpoint. -/
@[simp]
theorem hsPowSucc_zero (b : HilbertBasis ι 𝕜 H) (C : HilbertSchmidtColumns ι H) :
    hsPowSucc b C 0 = C := by
  apply toOperator_injective b
  simp

/-- At degree two the self-adjoint power trace is exactly the squared HS norm. -/
theorem trace_tcPow_zero (b : HilbertBasis ι 𝕜 H)
    (C : HilbertSchmidtColumns ι H) (hC : IsSelfAdjoint (toOperator b C)) :
    TraceClass.trace 𝕜 H (tcPow b C 0) = (‖C‖ ^ 2 : ℝ) := by
  simpa [tcPow, tcPowMul, adjointColumns_eq_self b C hC] using
    trace_hsProduct_adjoint_self b C

end KdV.OperatorIdeals
